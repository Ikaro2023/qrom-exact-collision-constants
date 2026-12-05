/-
P1FixedCerts0.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Fixed-Time rows `b = 0..19`.
-/
import QROMExactConstants.P1WitnessFixedF
import QROMExactConstants.P1WitnessFixedG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1FixedCerts0
open QROMExactConstants.P1WitnessFixedF QROMExactConstants.P1WitnessFixedG QROMExactConstants.P1KernelChecker

theorem fixed_row_ok_0 : checkFixedRow fixedF_r0 fixedF_r1 fixedG_r0 fixedG_r1 = true := by decide
theorem fixed_nodes_ok_0 : checkFixedNodes fixedF_r0 fixedG_r0 = true := by decide
theorem fixedF_len_0 : fixedF_r0.length = 161 := rfl
theorem fixedG_len_0 : fixedG_r0.length = 161 := rfl
theorem fixed_row_ok_1 : checkFixedRow fixedF_r1 fixedF_r2 fixedG_r1 fixedG_r2 = true := by decide
theorem fixed_nodes_ok_1 : checkFixedNodes fixedF_r1 fixedG_r1 = true := by decide
theorem fixedF_len_1 : fixedF_r1.length = 159 := rfl
theorem fixedG_len_1 : fixedG_r1.length = 159 := rfl
theorem fixed_row_ok_2 : checkFixedRow fixedF_r2 fixedF_r3 fixedG_r2 fixedG_r3 = true := by decide
theorem fixed_nodes_ok_2 : checkFixedNodes fixedF_r2 fixedG_r2 = true := by decide
theorem fixedF_len_2 : fixedF_r2.length = 157 := rfl
theorem fixedG_len_2 : fixedG_r2.length = 157 := rfl
theorem fixed_row_ok_3 : checkFixedRow fixedF_r3 fixedF_r4 fixedG_r3 fixedG_r4 = true := by decide
theorem fixed_nodes_ok_3 : checkFixedNodes fixedF_r3 fixedG_r3 = true := by decide
theorem fixedF_len_3 : fixedF_r3.length = 155 := rfl
theorem fixedG_len_3 : fixedG_r3.length = 155 := rfl
theorem fixed_row_ok_4 : checkFixedRow fixedF_r4 fixedF_r5 fixedG_r4 fixedG_r5 = true := by decide
theorem fixed_nodes_ok_4 : checkFixedNodes fixedF_r4 fixedG_r4 = true := by decide
theorem fixedF_len_4 : fixedF_r4.length = 153 := rfl
theorem fixedG_len_4 : fixedG_r4.length = 153 := rfl
theorem fixed_row_ok_5 : checkFixedRow fixedF_r5 fixedF_r6 fixedG_r5 fixedG_r6 = true := by decide
theorem fixed_nodes_ok_5 : checkFixedNodes fixedF_r5 fixedG_r5 = true := by decide
theorem fixedF_len_5 : fixedF_r5.length = 151 := rfl
theorem fixedG_len_5 : fixedG_r5.length = 151 := rfl
theorem fixed_row_ok_6 : checkFixedRow fixedF_r6 fixedF_r7 fixedG_r6 fixedG_r7 = true := by decide
theorem fixed_nodes_ok_6 : checkFixedNodes fixedF_r6 fixedG_r6 = true := by decide
theorem fixedF_len_6 : fixedF_r6.length = 149 := rfl
theorem fixedG_len_6 : fixedG_r6.length = 149 := rfl
theorem fixed_row_ok_7 : checkFixedRow fixedF_r7 fixedF_r8 fixedG_r7 fixedG_r8 = true := by decide
theorem fixed_nodes_ok_7 : checkFixedNodes fixedF_r7 fixedG_r7 = true := by decide
theorem fixedF_len_7 : fixedF_r7.length = 147 := rfl
theorem fixedG_len_7 : fixedG_r7.length = 147 := rfl
theorem fixed_row_ok_8 : checkFixedRow fixedF_r8 fixedF_r9 fixedG_r8 fixedG_r9 = true := by decide
theorem fixed_nodes_ok_8 : checkFixedNodes fixedF_r8 fixedG_r8 = true := by decide
theorem fixedF_len_8 : fixedF_r8.length = 145 := rfl
theorem fixedG_len_8 : fixedG_r8.length = 145 := rfl
theorem fixed_row_ok_9 : checkFixedRow fixedF_r9 fixedF_r10 fixedG_r9 fixedG_r10 = true := by decide
theorem fixed_nodes_ok_9 : checkFixedNodes fixedF_r9 fixedG_r9 = true := by decide
theorem fixedF_len_9 : fixedF_r9.length = 143 := rfl
theorem fixedG_len_9 : fixedG_r9.length = 143 := rfl
theorem fixed_row_ok_10 : checkFixedRow fixedF_r10 fixedF_r11 fixedG_r10 fixedG_r11 = true := by decide
theorem fixed_nodes_ok_10 : checkFixedNodes fixedF_r10 fixedG_r10 = true := by decide
theorem fixedF_len_10 : fixedF_r10.length = 141 := rfl
theorem fixedG_len_10 : fixedG_r10.length = 141 := rfl
theorem fixed_row_ok_11 : checkFixedRow fixedF_r11 fixedF_r12 fixedG_r11 fixedG_r12 = true := by decide
theorem fixed_nodes_ok_11 : checkFixedNodes fixedF_r11 fixedG_r11 = true := by decide
theorem fixedF_len_11 : fixedF_r11.length = 139 := rfl
theorem fixedG_len_11 : fixedG_r11.length = 139 := rfl
theorem fixed_row_ok_12 : checkFixedRow fixedF_r12 fixedF_r13 fixedG_r12 fixedG_r13 = true := by decide
theorem fixed_nodes_ok_12 : checkFixedNodes fixedF_r12 fixedG_r12 = true := by decide
theorem fixedF_len_12 : fixedF_r12.length = 137 := rfl
theorem fixedG_len_12 : fixedG_r12.length = 137 := rfl
theorem fixed_row_ok_13 : checkFixedRow fixedF_r13 fixedF_r14 fixedG_r13 fixedG_r14 = true := by decide
theorem fixed_nodes_ok_13 : checkFixedNodes fixedF_r13 fixedG_r13 = true := by decide
theorem fixedF_len_13 : fixedF_r13.length = 135 := rfl
theorem fixedG_len_13 : fixedG_r13.length = 135 := rfl
theorem fixed_row_ok_14 : checkFixedRow fixedF_r14 fixedF_r15 fixedG_r14 fixedG_r15 = true := by decide
theorem fixed_nodes_ok_14 : checkFixedNodes fixedF_r14 fixedG_r14 = true := by decide
theorem fixedF_len_14 : fixedF_r14.length = 133 := rfl
theorem fixedG_len_14 : fixedG_r14.length = 133 := rfl
theorem fixed_row_ok_15 : checkFixedRow fixedF_r15 fixedF_r16 fixedG_r15 fixedG_r16 = true := by decide
theorem fixed_nodes_ok_15 : checkFixedNodes fixedF_r15 fixedG_r15 = true := by decide
theorem fixedF_len_15 : fixedF_r15.length = 131 := rfl
theorem fixedG_len_15 : fixedG_r15.length = 131 := rfl
theorem fixed_row_ok_16 : checkFixedRow fixedF_r16 fixedF_r17 fixedG_r16 fixedG_r17 = true := by decide
theorem fixed_nodes_ok_16 : checkFixedNodes fixedF_r16 fixedG_r16 = true := by decide
theorem fixedF_len_16 : fixedF_r16.length = 129 := rfl
theorem fixedG_len_16 : fixedG_r16.length = 129 := rfl
theorem fixed_row_ok_17 : checkFixedRow fixedF_r17 fixedF_r18 fixedG_r17 fixedG_r18 = true := by decide
theorem fixed_nodes_ok_17 : checkFixedNodes fixedF_r17 fixedG_r17 = true := by decide
theorem fixedF_len_17 : fixedF_r17.length = 127 := rfl
theorem fixedG_len_17 : fixedG_r17.length = 127 := rfl
theorem fixed_row_ok_18 : checkFixedRow fixedF_r18 fixedF_r19 fixedG_r18 fixedG_r19 = true := by decide
theorem fixed_nodes_ok_18 : checkFixedNodes fixedF_r18 fixedG_r18 = true := by decide
theorem fixedF_len_18 : fixedF_r18.length = 125 := rfl
theorem fixedG_len_18 : fixedG_r18.length = 125 := rfl
theorem fixed_row_ok_19 : checkFixedRow fixedF_r19 fixedF_r20 fixedG_r19 fixedG_r20 = true := by decide
theorem fixed_nodes_ok_19 : checkFixedNodes fixedF_r19 fixedG_r19 = true := by decide
theorem fixedF_len_19 : fixedF_r19.length = 123 := rfl
theorem fixedG_len_19 : fixedG_r19.length = 123 := rfl

end QROMExactConstants.P1FixedCerts0
