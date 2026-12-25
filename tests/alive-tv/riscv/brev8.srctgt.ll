; brev8 reverses the bits of each byte and leaves the bytes where they are

define i32 @src(i32 %x) {
  %r = call i32 @llvm.riscv.brev8.i32(i32 %x)
  ret i32 %r
}

define i32 @tgt(i32 %x) {
  %v = bitcast i32 %x to <4 x i8>
  %rev = call <4 x i8> @llvm.bitreverse.v4i8(<4 x i8> %v)
  %r = bitcast <4 x i8> %rev to i32
  ret i32 %r
}

define i64 @src1() {
  %r = call i64 @llvm.riscv.brev8.i64(i64 81985529216486895)
  ret i64 %r
}

define i64 @tgt1() {
  ret i64 -9168023830246607881
}

; reversing every byte and then the bytes is a full bit reversal
define i64 @src2(i64 %x) {
  %b = call i64 @llvm.riscv.brev8.i64(i64 %x)
  %r = call i64 @llvm.bswap.i64(i64 %b)
  ret i64 %r
}

define i64 @tgt2(i64 %x) {
  %r = call i64 @llvm.bitreverse.i64(i64 %x)
  ret i64 %r
}

define i64 @src3(i64 %x) {
  %r = call i64 @llvm.riscv.brev8.i64(i64 poison)
  ret i64 %r
}

define i64 @tgt3(i64 %x) {
  ret i64 %x
}

declare i32 @llvm.riscv.brev8.i32(i32)
declare i64 @llvm.riscv.brev8.i64(i64)
declare <4 x i8> @llvm.bitreverse.v4i8(<4 x i8>)
declare i64 @llvm.bitreverse.i64(i64)
declare i64 @llvm.bswap.i64(i64)
