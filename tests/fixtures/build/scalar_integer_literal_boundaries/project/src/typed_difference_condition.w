%%start
bool(u64,u64) one_step=fn(lo,hi){hi-lo==1};
if(!one_step(4294967296,4294967297)||one_step(0,4294967297)){core.system_panic();};
%%end
