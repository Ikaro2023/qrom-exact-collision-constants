/-
P1LVCerts0.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Adaptive Las Vegas rows `b = 0..19`.
-/
import QROMExactConstants.P1WitnessLVF
import QROMExactConstants.P1WitnessLVG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1LVCerts0
open QROMExactConstants.P1WitnessLVF QROMExactConstants.P1WitnessLVG QROMExactConstants.P1KernelChecker

theorem lv_row_ok_0 : checkLVRow lvF_r0 lvF_r1 lvG_r0 lvG_r1 = true := by decide
theorem lv_nodes_ok_0 : checkLVNodes lvF_r0 lvG_r0 = true := by decide
theorem lvF_len_0 : lvF_r0.length = 161 := rfl
theorem lvG_len_0 : lvG_r0.length = 161 := rfl
theorem lv_row_ok_1 : checkLVRow lvF_r1 lvF_r2 lvG_r1 lvG_r2 = true := by decide
theorem lv_nodes_ok_1 : checkLVNodes lvF_r1 lvG_r1 = true := by decide
theorem lvF_len_1 : lvF_r1.length = 159 := rfl
theorem lvG_len_1 : lvG_r1.length = 159 := rfl
theorem lv_row_ok_2 : checkLVRow lvF_r2 lvF_r3 lvG_r2 lvG_r3 = true := by decide
theorem lv_nodes_ok_2 : checkLVNodes lvF_r2 lvG_r2 = true := by decide
theorem lvF_len_2 : lvF_r2.length = 157 := rfl
theorem lvG_len_2 : lvG_r2.length = 157 := rfl
theorem lv_row_ok_3 : checkLVRow lvF_r3 lvF_r4 lvG_r3 lvG_r4 = true := by decide
theorem lv_nodes_ok_3 : checkLVNodes lvF_r3 lvG_r3 = true := by decide
theorem lvF_len_3 : lvF_r3.length = 155 := rfl
theorem lvG_len_3 : lvG_r3.length = 155 := rfl
theorem lv_row_ok_4 : checkLVRow lvF_r4 lvF_r5 lvG_r4 lvG_r5 = true := by decide
theorem lv_nodes_ok_4 : checkLVNodes lvF_r4 lvG_r4 = true := by decide
theorem lvF_len_4 : lvF_r4.length = 153 := rfl
theorem lvG_len_4 : lvG_r4.length = 153 := rfl
theorem lv_row_ok_5 : checkLVRow lvF_r5 lvF_r6 lvG_r5 lvG_r6 = true := by decide
theorem lv_nodes_ok_5 : checkLVNodes lvF_r5 lvG_r5 = true := by decide
theorem lvF_len_5 : lvF_r5.length = 151 := rfl
theorem lvG_len_5 : lvG_r5.length = 151 := rfl
theorem lv_row_ok_6 : checkLVRow lvF_r6 lvF_r7 lvG_r6 lvG_r7 = true := by decide
theorem lv_nodes_ok_6 : checkLVNodes lvF_r6 lvG_r6 = true := by decide
theorem lvF_len_6 : lvF_r6.length = 149 := rfl
theorem lvG_len_6 : lvG_r6.length = 149 := rfl
theorem lv_row_ok_7 : checkLVRow lvF_r7 lvF_r8 lvG_r7 lvG_r8 = true := by decide
theorem lv_nodes_ok_7 : checkLVNodes lvF_r7 lvG_r7 = true := by decide
theorem lvF_len_7 : lvF_r7.length = 147 := rfl
theorem lvG_len_7 : lvG_r7.length = 147 := rfl
theorem lv_row_ok_8 : checkLVRow lvF_r8 lvF_r9 lvG_r8 lvG_r9 = true := by decide
theorem lv_nodes_ok_8 : checkLVNodes lvF_r8 lvG_r8 = true := by decide
theorem lvF_len_8 : lvF_r8.length = 145 := rfl
theorem lvG_len_8 : lvG_r8.length = 145 := rfl
theorem lv_row_ok_9 : checkLVRow lvF_r9 lvF_r10 lvG_r9 lvG_r10 = true := by decide
theorem lv_nodes_ok_9 : checkLVNodes lvF_r9 lvG_r9 = true := by decide
theorem lvF_len_9 : lvF_r9.length = 143 := rfl
theorem lvG_len_9 : lvG_r9.length = 143 := rfl
theorem lv_row_ok_10 : checkLVRow lvF_r10 lvF_r11 lvG_r10 lvG_r11 = true := by decide
theorem lv_nodes_ok_10 : checkLVNodes lvF_r10 lvG_r10 = true := by decide
theorem lvF_len_10 : lvF_r10.length = 141 := rfl
theorem lvG_len_10 : lvG_r10.length = 141 := rfl
theorem lv_row_ok_11 : checkLVRow lvF_r11 lvF_r12 lvG_r11 lvG_r12 = true := by decide
theorem lv_nodes_ok_11 : checkLVNodes lvF_r11 lvG_r11 = true := by decide
theorem lvF_len_11 : lvF_r11.length = 139 := rfl
theorem lvG_len_11 : lvG_r11.length = 139 := rfl
theorem lv_row_ok_12 : checkLVRow lvF_r12 lvF_r13 lvG_r12 lvG_r13 = true := by decide
theorem lv_nodes_ok_12 : checkLVNodes lvF_r12 lvG_r12 = true := by decide
theorem lvF_len_12 : lvF_r12.length = 137 := rfl
theorem lvG_len_12 : lvG_r12.length = 137 := rfl
theorem lv_row_ok_13 : checkLVRow lvF_r13 lvF_r14 lvG_r13 lvG_r14 = true := by decide
theorem lv_nodes_ok_13 : checkLVNodes lvF_r13 lvG_r13 = true := by decide
theorem lvF_len_13 : lvF_r13.length = 135 := rfl
theorem lvG_len_13 : lvG_r13.length = 135 := rfl
theorem lv_row_ok_14 : checkLVRow lvF_r14 lvF_r15 lvG_r14 lvG_r15 = true := by decide
theorem lv_nodes_ok_14 : checkLVNodes lvF_r14 lvG_r14 = true := by decide
theorem lvF_len_14 : lvF_r14.length = 133 := rfl
theorem lvG_len_14 : lvG_r14.length = 133 := rfl
theorem lv_row_ok_15 : checkLVRow lvF_r15 lvF_r16 lvG_r15 lvG_r16 = true := by decide
theorem lv_nodes_ok_15 : checkLVNodes lvF_r15 lvG_r15 = true := by decide
theorem lvF_len_15 : lvF_r15.length = 131 := rfl
theorem lvG_len_15 : lvG_r15.length = 131 := rfl
theorem lv_row_ok_16 : checkLVRow lvF_r16 lvF_r17 lvG_r16 lvG_r17 = true := by decide
theorem lv_nodes_ok_16 : checkLVNodes lvF_r16 lvG_r16 = true := by decide
theorem lvF_len_16 : lvF_r16.length = 129 := rfl
theorem lvG_len_16 : lvG_r16.length = 129 := rfl
theorem lv_row_ok_17 : checkLVRow lvF_r17 lvF_r18 lvG_r17 lvG_r18 = true := by decide
theorem lv_nodes_ok_17 : checkLVNodes lvF_r17 lvG_r17 = true := by decide
theorem lvF_len_17 : lvF_r17.length = 127 := rfl
theorem lvG_len_17 : lvG_r17.length = 127 := rfl
theorem lv_row_ok_18 : checkLVRow lvF_r18 lvF_r19 lvG_r18 lvG_r19 = true := by decide
theorem lv_nodes_ok_18 : checkLVNodes lvF_r18 lvG_r18 = true := by decide
theorem lvF_len_18 : lvF_r18.length = 125 := rfl
theorem lvG_len_18 : lvG_r18.length = 125 := rfl
theorem lv_row_ok_19 : checkLVRow lvF_r19 lvF_r20 lvG_r19 lvG_r20 = true := by decide
theorem lv_nodes_ok_19 : checkLVNodes lvF_r19 lvG_r19 = true := by decide
theorem lvF_len_19 : lvF_r19.length = 123 := rfl
theorem lvG_len_19 : lvG_r19.length = 123 := rfl

end QROMExactConstants.P1LVCerts0
