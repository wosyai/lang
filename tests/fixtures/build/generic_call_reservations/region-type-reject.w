%%start
u8 not_region = 0;
*?u8 invalid = unsafe { core.alloc(1, 1, not_region) };
%%end
