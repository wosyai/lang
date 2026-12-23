%%start
bool(u32,u64) one_step=fn(lo,hi){hi-lo==1};
if(!one_step(0,1)){core.system_panic();};
%%end
