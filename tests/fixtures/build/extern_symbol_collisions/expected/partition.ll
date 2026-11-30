; ModuleID = 'src/main.w'
source_filename = "src/main.w"

declare i32 @wosy_extern__65787465726e5f73796d626f6c5f636f6c6c6973696f6e73__7372632f6d61696e2e77__6c656674__656e76__70696e67() #0
declare i32 @wosy_extern__65787465726e5f73796d626f6c5f636f6c6c6973696f6e73__7372632f6d61696e2e77__7269676874__656e76__70696e67() #1

attributes #0 = { "wasm-import-module"="env" "wasm-import-name"="ping" }
attributes #1 = { "wasm-import-module"="env" "wasm-import-name"="ping" }

@first = internal global i32 0
@second = internal global i32 0

define i32 @ping() {
entry:
  ret i32 7
}



define i32 @main() {
entry:
  %call = call i32 @wosy_extern__65787465726e5f73796d626f6c5f636f6c6c6973696f6e73__7372632f6d61696e2e77__6c656674__656e76__70696e67()
  store i32 %call, ptr @first, align 4
  %call1 = call i32 @wosy_extern__65787465726e5f73796d626f6c5f636f6c6c6973696f6e73__7372632f6d61696e2e77__7269676874__656e76__70696e67()
  store i32 %call1, ptr @second, align 4
  ret i32 0
}