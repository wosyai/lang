# Types

## Scalar types

`unit, bool, i8, i16, i32, i64, i128, u8, u16, u32, u64, u128, f32, f64, char`. Integers are fixed-width with checked literal ranges. Floats must be finite. Text is not a scalar: use `std.utf8`.

## Structs and enums

```wosy
struct Iovec {
  *?u8 data;
  u32 length;
}
struct Record {
  u8 value;
  u8[2] bytes;
}
enum ReadLineStatus {
  line;
  eof;
  io_error;
  invalid_utf8;
  limit_exceeded;
}
```

A struct value names every field. An enum value names its variant: `std.ReadLineStatus::eof`. Enum variants carry no payload.

## Arrays

`u8[4]` is a fixed array of length 4. `u8[2][3]` nests fixed arrays. `u8[n]` with a length expression inside a function allocates runtime storage:

```wosy
u8[4] bytes = [1, 2, 3, 4];
u8 item = bytes[0];
bytes[1] = 6;
```

An array literal has a fixed length equal to its element count. It can initialize a matching fixed-length array, or initialize `T[]`, which keeps the actual length of the value. Index expressions are typed as `u64`. The base of an indexed place must be an array.

## Pointers and references

- `*?T` is a raw pointer.
- `*T` is a shared checked reference.
- `*!T` is a mutable checked reference.

```wosy
*?u8 raw = &?place;
*u8 shared = &place;
*!u8 mutable = &!place;
u8 first = *shared;
*mutable = 13;
```

`&?place` takes a raw address and requires `unsafe`. `null` is a valid pointer only where a pointer type is expected. A nullable value is tested against `null` and unwrapped with `*`:

```wosy
*std.utf8 text = null;
if (text != null) {
  content = (*text).data;
};
```

### Foreign buffers

`extern` signatures reject array values and checked references. Use `*?u8` for
a byte address or `*?StructName` for a pointer to a resolved struct. For a
numeric buffer, pass the raw address and the element count:

```wosy
host = extern wasm "preview" {
  unsafe unit(*?u8, i32) submit;
};
f32[3] samples = [1.0, 2.0, 3.0];
unsafe {
  host.submit(core.pointer_cast<*?u8>(&?samples[0]), 3);
};
```

Agree with the host on the element type, count units, and buffer lifetime.

## Callables

A callable type names outputs followed by parameters:

```wosy
unit(i32) print_it;
i32(i32) add_one;
(u64, bool)(utf8) print;
(i32, i32)(i32, i32) pair;
```

`unit` is valid only as a function result. A call must supply every parameter. A call in a value context produces its ordered outputs. Bind them when needed, or discard them by using the call as an expression statement:

```wosy
u64 reported, bool complete = std.print("hello\n");
text, status = std.read_line(64);
std.print("hello\n");
```

Names use `PascalCase` for structs and enums, `snake_case` for functions, bindings, and parameters, and `SCREAMING_SNAKE_CASE` for constants. Constants reject assignment. Every local binding must be read at least once.
