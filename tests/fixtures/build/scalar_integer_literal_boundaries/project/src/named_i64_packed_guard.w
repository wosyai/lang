%%start
bool(i64,i64) before=fn(begin,count){begin+1<count};
if(!before(4294967297,4294967299)||before(4294967297,4294967298)||!before(-9,-7)){core.system_panic();};
%%end
