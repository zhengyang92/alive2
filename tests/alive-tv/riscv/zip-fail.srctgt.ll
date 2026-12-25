; zip and unzip are inverses of each other, not the same permutation

define i32 @src(i32 %x) {
  %r = call i32 @llvm.riscv.zip.i32(i32 %x)
  ret i32 %r
}

define i32 @tgt(i32 %x) {
  %r = call i32 @llvm.riscv.unzip.i32(i32 %x)
  ret i32 %r
}

declare i32 @llvm.riscv.zip.i32(i32)
declare i32 @llvm.riscv.unzip.i32(i32)

; ERROR: Value mismatch
