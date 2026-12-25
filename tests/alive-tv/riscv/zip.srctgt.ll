; zip interleaves the bits of the two halves: bit i of the lower half goes to
; bit 2i and bit i of the upper half to bit 2i+1. unzip is its inverse.

define i32 @src() {
  %r = call i32 @llvm.riscv.zip.i32(i32 65535)
  ret i32 %r
}

define i32 @tgt() {
  ret i32 1431655765
}

define i32 @src1() {
  %r = call i32 @llvm.riscv.unzip.i32(i32 1431655765)
  ret i32 %r
}

define i32 @tgt1() {
  ret i32 65535
}

define i32 @src2() {
  %r = call i32 @llvm.riscv.zip.i32(i32 305419896)
  ret i32 %r
}

define i32 @tgt2() {
  ret i32 320610144
}

define i32 @src3(i32 %x) {
  %z = call i32 @llvm.riscv.zip.i32(i32 %x)
  %r = call i32 @llvm.riscv.unzip.i32(i32 %z)
  ret i32 %r
}

define i32 @tgt3(i32 %x) {
  ret i32 %x
}

define i32 @src4(i32 %x) {
  %u = call i32 @llvm.riscv.unzip.i32(i32 %x)
  %r = call i32 @llvm.riscv.zip.i32(i32 %u)
  ret i32 %r
}

define i32 @tgt4(i32 %x) {
  ret i32 %x
}

; the lower half of the result of unzip holds the even bits
define i16 @src5(i32 %x) {
  %u = call i32 @llvm.riscv.unzip.i32(i32 %x)
  %r = trunc i32 %u to i16
  ret i16 %r
}

define i16 @tgt5(i32 %x) {
  %v = bitcast i32 %x to <32 x i1>
  %even = shufflevector <32 x i1> %v, <32 x i1> poison, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>
  %r = bitcast <16 x i1> %even to i16
  ret i16 %r
}

define i32 @src6(i32 %x) {
  %r = call i32 @llvm.riscv.zip.i32(i32 poison)
  ret i32 %r
}

define i32 @tgt6(i32 %x) {
  ret i32 %x
}

declare i32 @llvm.riscv.zip.i32(i32)
declare i32 @llvm.riscv.unzip.i32(i32)
