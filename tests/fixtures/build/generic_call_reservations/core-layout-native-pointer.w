%%start
u64 pointer_size = core.size_of<*u8>();
u64 pointer_align = core.align_of<*?u8>();
if (pointer_size != 8 || pointer_align != 8) { core.system_panic(); };
%%end
