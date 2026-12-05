"""Atomic Redis 6.2 / Valkey Lua 5.1 protocol.

Keys are namespaced as cache:floor:<key>, cache:value:<key>, and a single
cache:tracked set. Tokens are two canonical decimal fields, never Lua numbers.
"""
COMMON = r'''
local function norm(s)
  if not s or not string.match(s, '^%d+$') then return nil end
  s = string.gsub(s, '^0+', '')
  if s == '' then return '0' end
  return s
end
local function cmp_uint(a,b)
  a=norm(a); b=norm(b)
  if not a or not b then return redis.error_reply('invalid unsigned integer') end
  if #a < #b then return -1 elseif #a > #b then return 1 end
  if a < b then return -1 elseif a > b then return 1 else return 0 end
end
local function check(t,s,g)
  if redis.call('EXISTS','cache:meta') == 0 then return 'REJECT_WIPE_MISSING_META' end
  if redis.call('HGET','cache:meta','status') ~= 'READY' then return 'REJECT_NOT_READY' end
  if redis.call('HGET','cache:meta','timeline') ~= t or redis.call('HGET','cache:meta','seq') ~= s or redis.call('HGET','cache:meta','gen') ~= g then return 'REJECT_EPOCH' end
  return nil
end
local function floorcheck(k)
  local f='cache:floor:'..k
  if redis.call('SISMEMBER','cache:tracked',k) == 1 and redis.call('EXISTS',f) == 0 then return nil, 'REJECT_FLOOR_METADATA_LOST' end
  return redis.call('GET',f), nil
end
'''
GET_FENCED = COMMON + r'''
local err=check(ARGV[1],ARGV[2],ARGV[3]); if err then return {err} end
local f,e=floorcheck(ARGV[4]); if e then return {e} end
local v='cache:value:'..ARGV[4]
if redis.call('HGET',v,'timeline') ~= ARGV[1] or redis.call('HGET',v,'seq') ~= ARGV[2] or redis.call('HGET',v,'gen') ~= ARGV[3] then return {'MISS'} end
local ver=redis.call('HGET',v,'ver')
if not ver then return {'MISS'} end
if f and cmp_uint(ver,f) < 0 then return {'MISS'} end
return {'HIT',redis.call('HGET',v,'val'),ver}
'''
ADVANCE_FLOOR = COMMON + r'''
local err=check(ARGV[1],ARGV[2],ARGV[3]); if err then return {err} end
local k=ARGV[4]; local f,e=floorcheck(k); if e then return {e} end
local incoming=norm(ARGV[5]); if not incoming then return redis.error_reply('invalid unsigned integer') end
if not f or cmp_uint(incoming,f)>0 then redis.call('SET','cache:floor:'..k,incoming); f=incoming end
redis.call('SADD','cache:tracked',k)
local v='cache:value:'..k; local old=redis.call('HGET',v,'ver')
if old and cmp_uint(old,f)<0 then redis.call('DEL',v) end
return {'ADVANCED',f}
'''
CONDITIONAL_FILL = COMMON + r'''
local err=check(ARGV[1],ARGV[2],ARGV[3]); if err then return {err} end
local k=ARGV[4]; local f,e=floorcheck(k); if e then return {e} end
local incoming=norm(ARGV[5]); if not incoming then return redis.error_reply('invalid unsigned integer') end
if f and cmp_uint(incoming,f)<0 then return {'REJECT_BELOW_FLOOR'} end
local v='cache:value:'..k
local old=redis.call('HGET',v,'ver')
if old and redis.call('HGET',v,'timeline') == ARGV[1] and redis.call('HGET',v,'seq') == ARGV[2] and redis.call('HGET',v,'gen') == ARGV[3] and cmp_uint(incoming,old)<=0 then return {'REJECT_NOT_NEWER'} end
if not f then redis.call('SET','cache:floor:'..k,incoming); redis.call('SADD','cache:tracked',k) end
redis.call('HSET',v,'timeline',ARGV[1],'seq',ARGV[2],'gen',ARGV[3],'ver',incoming,'val',ARGV[6])
return {'INSTALLED'}
'''
FENCE_PROMOTION = COMMON + r'''
local err=check(ARGV[1],ARGV[2],ARGV[3]); if err then return {err} end
redis.call('HSET','cache:meta','status','REBUILDING'); return {'FENCED'}
'''
# Call only after fencing and committing the authority bump, with an exclusive
# coordinator lock held from fence through READY. ARGV: t, seq, gen, key, ver...
REOPEN_EPOCH = COMMON + r'''
local t=norm(ARGV[1]); local s=norm(ARGV[2])
if not t or not s or t ~= ARGV[1] or s ~= ARGV[2] or ARGV[3] == '' or (#ARGV-3)%2 ~= 0 then return redis.error_reply('invalid epoch') end
local status=redis.call('HGET','cache:meta','status')
if status and status ~= 'REBUILDING' then return {'REJECT_NOT_FENCED'} end
local ot=redis.call('HGET','cache:meta','timeline'); local os=redis.call('HGET','cache:meta','seq')
if ot and (cmp_uint(t,ot)<0 or (cmp_uint(t,ot)==0 and cmp_uint(s,os)<=0)) then return {'REJECT_NON_MONOTONIC'} end
if redis.call('HGET','cache:meta','gen') == ARGV[3] then return {'REJECT_REUSED_GENERATION'} end
local seen={}
for i=4,#ARGV,2 do
  if seen[ARGV[i]] or not norm(ARGV[i+1]) then return redis.error_reply('invalid or duplicate floor') end
  seen[ARGV[i]]=true
end
local keys=redis.call('SMEMBERS','cache:tracked')
for _,k in ipairs(keys) do redis.call('DEL','cache:floor:'..k) end
redis.call('DEL','cache:tracked')
for i=4,#ARGV,2 do redis.call('SET','cache:floor:'..ARGV[i],norm(ARGV[i+1])); redis.call('SADD','cache:tracked',ARGV[i]) end
redis.call('HSET','cache:meta','timeline',t,'seq',s,'gen',ARGV[3],'status','READY')
return {'REOPENED'}
'''
