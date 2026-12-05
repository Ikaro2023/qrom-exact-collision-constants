/-
P1FixedCerts1.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Fixed-Time rows `b = 20..39`.
-/
import QROMExactConstants.P1WitnessFixedF
import QROMExactConstants.P1WitnessFixedG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1FixedCerts1
open QROMExactConstants.P1WitnessFixedF QROMExactConstants.P1WitnessFixedG QROMExactConstants.P1KernelChecker

theorem fixed_row_ok_20 : checkFixedRow fixedF_r20 fixedF_r21 fixedG_r20 fixedG_r21 = true := by decide
theorem fixed_nodes_ok_20 : checkFixedNodes fixedF_r20 fixedG_r20 = true := by decide
theorem fixedF_len_20 : fixedF_r20.length = 121 := rfl
theorem fixedG_len_20 : fixedG_r20.length = 121 := rfl
theorem fixed_row_ok_21 : checkFixedRow fixedF_r21 fixedF_r22 fixedG_r21 fixedG_r22 = true := by decide
theorem fixed_nodes_ok_21 : checkFixedNodes fixedF_r21 fixedG_r21 = true := by decide
theorem fixedF_len_21 : fixedF_r21.length = 119 := rfl
theorem fixedG_len_21 : fixedG_r21.length = 119 := rfl
theorem fixed_row_ok_22 : checkFixedRow fixedF_r22 fixedF_r23 fixedG_r22 fixedG_r23 = true := by decide
theorem fixed_nodes_ok_22 : checkFixedNodes fixedF_r22 fixedG_r22 = true := by decide
theorem fixedF_len_22 : fixedF_r22.length = 117 := rfl
theorem fixedG_len_22 : fixedG_r22.length = 117 := rfl
theorem fixed_row_ok_23 : checkFixedRow fixedF_r23 fixedF_r24 fixedG_r23 fixedG_r24 = true := by decide
theorem fixed_nodes_ok_23 : checkFixedNodes fixedF_r23 fixedG_r23 = true := by decide
theorem fixedF_len_23 : fixedF_r23.length = 115 := rfl
theorem fixedG_len_23 : fixedG_r23.length = 115 := rfl
theorem fixed_row_ok_24 : checkFixedRow fixedF_r24 fixedF_r25 fixedG_r24 fixedG_r25 = true := by decide
theorem fixed_nodes_ok_24 : checkFixedNodes fixedF_r24 fixedG_r24 = true := by decide
theorem fixedF_len_24 : fixedF_r24.length = 113 := rfl
theorem fixedG_len_24 : fixedG_r24.length = 113 := rfl
theorem fixed_row_ok_25 : checkFixedRow fixedF_r25 fixedF_r26 fixedG_r25 fixedG_r26 = true := by decide
theorem fixed_nodes_ok_25 : checkFixedNodes fixedF_r25 fixedG_r25 = true := by decide
theorem fixedF_len_25 : fixedF_r25.length = 111 := rfl
theorem fixedG_len_25 : fixedG_r25.length = 111 := rfl
theorem fixed_row_ok_26 : checkFixedRow fixedF_r26 fixedF_r27 fixedG_r26 fixedG_r27 = true := by decide
theorem fixed_nodes_ok_26 : checkFixedNodes fixedF_r26 fixedG_r26 = true := by decide
theorem fixedF_len_26 : fixedF_r26.length = 109 := rfl
theorem fixedG_len_26 : fixedG_r26.length = 109 := rfl
theorem fixed_row_ok_27 : checkFixedRow fixedF_r27 fixedF_r28 fixedG_r27 fixedG_r28 = true := by decide
theorem fixed_nodes_ok_27 : checkFixedNodes fixedF_r27 fixedG_r27 = true := by decide
theorem fixedF_len_27 : fixedF_r27.length = 107 := rfl
theorem fixedG_len_27 : fixedG_r27.length = 107 := rfl
theorem fixed_row_ok_28 : checkFixedRow fixedF_r28 fixedF_r29 fixedG_r28 fixedG_r29 = true := by decide
theorem fixed_nodes_ok_28 : checkFixedNodes fixedF_r28 fixedG_r28 = true := by decide
theorem fixedF_len_28 : fixedF_r28.length = 105 := rfl
theorem fixedG_len_28 : fixedG_r28.length = 105 := rfl
theorem fixed_row_ok_29 : checkFixedRow fixedF_r29 fixedF_r30 fixedG_r29 fixedG_r30 = true := by decide
theorem fixed_nodes_ok_29 : checkFixedNodes fixedF_r29 fixedG_r29 = true := by decide
theorem fixedF_len_29 : fixedF_r29.length = 103 := rfl
theorem fixedG_len_29 : fixedG_r29.length = 103 := rfl
theorem fixed_row_ok_30 : checkFixedRow fixedF_r30 fixedF_r31 fixedG_r30 fixedG_r31 = true := by decide
theorem fixed_nodes_ok_30 : checkFixedNodes fixedF_r30 fixedG_r30 = true := by decide
theorem fixedF_len_30 : fixedF_r30.length = 101 := rfl
theorem fixedG_len_30 : fixedG_r30.length = 101 := rfl
theorem fixed_row_ok_31 : checkFixedRow fixedF_r31 fixedF_r32 fixedG_r31 fixedG_r32 = true := by decide
theorem fixed_nodes_ok_31 : checkFixedNodes fixedF_r31 fixedG_r31 = true := by decide
theorem fixedF_len_31 : fixedF_r31.length = 99 := rfl
theorem fixedG_len_31 : fixedG_r31.length = 99 := rfl
theorem fixed_row_ok_32 : checkFixedRow fixedF_r32 fixedF_r33 fixedG_r32 fixedG_r33 = true := by decide
theorem fixed_nodes_ok_32 : checkFixedNodes fixedF_r32 fixedG_r32 = true := by decide
theorem fixedF_len_32 : fixedF_r32.length = 97 := rfl
theorem fixedG_len_32 : fixedG_r32.length = 97 := rfl
theorem fixed_row_ok_33 : checkFixedRow fixedF_r33 fixedF_r34 fixedG_r33 fixedG_r34 = true := by decide
theorem fixed_nodes_ok_33 : checkFixedNodes fixedF_r33 fixedG_r33 = true := by decide
theorem fixedF_len_33 : fixedF_r33.length = 95 := rfl
theorem fixedG_len_33 : fixedG_r33.length = 95 := rfl
theorem fixed_row_ok_34 : checkFixedRow fixedF_r34 fixedF_r35 fixedG_r34 fixedG_r35 = true := by decide
theorem fixed_nodes_ok_34 : checkFixedNodes fixedF_r34 fixedG_r34 = true := by decide
theorem fixedF_len_34 : fixedF_r34.length = 93 := rfl
theorem fixedG_len_34 : fixedG_r34.length = 93 := rfl
theorem fixed_row_ok_35 : checkFixedRow fixedF_r35 fixedF_r36 fixedG_r35 fixedG_r36 = true := by decide
theorem fixed_nodes_ok_35 : checkFixedNodes fixedF_r35 fixedG_r35 = true := by decide
theorem fixedF_len_35 : fixedF_r35.length = 91 := rfl
theorem fixedG_len_35 : fixedG_r35.length = 91 := rfl
theorem fixed_row_ok_36 : checkFixedRow fixedF_r36 fixedF_r37 fixedG_r36 fixedG_r37 = true := by decide
theorem fixed_nodes_ok_36 : checkFixedNodes fixedF_r36 fixedG_r36 = true := by decide
theorem fixedF_len_36 : fixedF_r36.length = 89 := rfl
theorem fixedG_len_36 : fixedG_r36.length = 89 := rfl
theorem fixed_row_ok_37 : checkFixedRow fixedF_r37 fixedF_r38 fixedG_r37 fixedG_r38 = true := by decide
theorem fixed_nodes_ok_37 : checkFixedNodes fixedF_r37 fixedG_r37 = true := by decide
theorem fixedF_len_37 : fixedF_r37.length = 87 := rfl
theorem fixedG_len_37 : fixedG_r37.length = 87 := rfl
theorem fixed_row_ok_38 : checkFixedRow fixedF_r38 fixedF_r39 fixedG_r38 fixedG_r39 = true := by decide
theorem fixed_nodes_ok_38 : checkFixedNodes fixedF_r38 fixedG_r38 = true := by decide
theorem fixedF_len_38 : fixedF_r38.length = 85 := rfl
theorem fixedG_len_38 : fixedG_r38.length = 85 := rfl
theorem fixed_row_ok_39 : checkFixedRow fixedF_r39 fixedF_r40 fixedG_r39 fixedG_r40 = true := by decide
theorem fixed_nodes_ok_39 : checkFixedNodes fixedF_r39 fixedG_r39 = true := by decide
theorem fixedF_len_39 : fixedF_r39.length = 83 := rfl
theorem fixedG_len_39 : fixedG_r39.length = 83 := rfl

end QROMExactConstants.P1FixedCerts1
