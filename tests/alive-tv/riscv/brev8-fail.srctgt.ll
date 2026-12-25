; brev8 keeps the order of the bytes, unlike a full bit reversal

define i32 @src(i32 %x) {
  %r = call i32 @llvm.riscv.brev8.i32(i32 %x)
  ret i32 %r
}

define i32 @tgt(i32 %x) {
  %r = call i32 @llvm.bitreverse.i32(i32 %x)
  ret i32 %r
}

declare i32 @llvm.riscv.brev8.i32(i32)
declare i32 @llvm.bitreverse.i32(i32)

; ERROR: Value mismatch
