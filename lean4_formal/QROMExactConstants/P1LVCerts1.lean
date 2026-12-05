/-
P1LVCerts1.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Adaptive Las Vegas rows `b = 20..39`.
-/
import QROMExactConstants.P1WitnessLVF
import QROMExactConstants.P1WitnessLVG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1LVCerts1
open QROMExactConstants.P1WitnessLVF QROMExactConstants.P1WitnessLVG QROMExactConstants.P1KernelChecker

theorem lv_row_ok_20 : checkLVRow lvF_r20 lvF_r21 lvG_r20 lvG_r21 = true := by decide
theorem lv_nodes_ok_20 : checkLVNodes lvF_r20 lvG_r20 = true := by decide
theorem lvF_len_20 : lvF_r20.length = 121 := rfl
theorem lvG_len_20 : lvG_r20.length = 121 := rfl
theorem lv_row_ok_21 : checkLVRow lvF_r21 lvF_r22 lvG_r21 lvG_r22 = true := by decide
theorem lv_nodes_ok_21 : checkLVNodes lvF_r21 lvG_r21 = true := by decide
theorem lvF_len_21 : lvF_r21.length = 119 := rfl
theorem lvG_len_21 : lvG_r21.length = 119 := rfl
theorem lv_row_ok_22 : checkLVRow lvF_r22 lvF_r23 lvG_r22 lvG_r23 = true := by decide
theorem lv_nodes_ok_22 : checkLVNodes lvF_r22 lvG_r22 = true := by decide
theorem lvF_len_22 : lvF_r22.length = 117 := rfl
theorem lvG_len_22 : lvG_r22.length = 117 := rfl
theorem lv_row_ok_23 : checkLVRow lvF_r23 lvF_r24 lvG_r23 lvG_r24 = true := by decide
theorem lv_nodes_ok_23 : checkLVNodes lvF_r23 lvG_r23 = true := by decide
theorem lvF_len_23 : lvF_r23.length = 115 := rfl
theorem lvG_len_23 : lvG_r23.length = 115 := rfl
theorem lv_row_ok_24 : checkLVRow lvF_r24 lvF_r25 lvG_r24 lvG_r25 = true := by decide
theorem lv_nodes_ok_24 : checkLVNodes lvF_r24 lvG_r24 = true := by decide
theorem lvF_len_24 : lvF_r24.length = 113 := rfl
theorem lvG_len_24 : lvG_r24.length = 113 := rfl
theorem lv_row_ok_25 : checkLVRow lvF_r25 lvF_r26 lvG_r25 lvG_r26 = true := by decide
theorem lv_nodes_ok_25 : checkLVNodes lvF_r25 lvG_r25 = true := by decide
theorem lvF_len_25 : lvF_r25.length = 111 := rfl
theorem lvG_len_25 : lvG_r25.length = 111 := rfl
theorem lv_row_ok_26 : checkLVRow lvF_r26 lvF_r27 lvG_r26 lvG_r27 = true := by decide
theorem lv_nodes_ok_26 : checkLVNodes lvF_r26 lvG_r26 = true := by decide
theorem lvF_len_26 : lvF_r26.length = 109 := rfl
theorem lvG_len_26 : lvG_r26.length = 109 := rfl
theorem lv_row_ok_27 : checkLVRow lvF_r27 lvF_r28 lvG_r27 lvG_r28 = true := by decide
theorem lv_nodes_ok_27 : checkLVNodes lvF_r27 lvG_r27 = true := by decide
theorem lvF_len_27 : lvF_r27.length = 107 := rfl
theorem lvG_len_27 : lvG_r27.length = 107 := rfl
theorem lv_row_ok_28 : checkLVRow lvF_r28 lvF_r29 lvG_r28 lvG_r29 = true := by decide
theorem lv_nodes_ok_28 : checkLVNodes lvF_r28 lvG_r28 = true := by decide
theorem lvF_len_28 : lvF_r28.length = 105 := rfl
theorem lvG_len_28 : lvG_r28.length = 105 := rfl
theorem lv_row_ok_29 : checkLVRow lvF_r29 lvF_r30 lvG_r29 lvG_r30 = true := by decide
theorem lv_nodes_ok_29 : checkLVNodes lvF_r29 lvG_r29 = true := by decide
theorem lvF_len_29 : lvF_r29.length = 103 := rfl
theorem lvG_len_29 : lvG_r29.length = 103 := rfl
theorem lv_row_ok_30 : checkLVRow lvF_r30 lvF_r31 lvG_r30 lvG_r31 = true := by decide
theorem lv_nodes_ok_30 : checkLVNodes lvF_r30 lvG_r30 = true := by decide
theorem lvF_len_30 : lvF_r30.length = 101 := rfl
theorem lvG_len_30 : lvG_r30.length = 101 := rfl
theorem lv_row_ok_31 : checkLVRow lvF_r31 lvF_r32 lvG_r31 lvG_r32 = true := by decide
theorem lv_nodes_ok_31 : checkLVNodes lvF_r31 lvG_r31 = true := by decide
theorem lvF_len_31 : lvF_r31.length = 99 := rfl
theorem lvG_len_31 : lvG_r31.length = 99 := rfl
theorem lv_row_ok_32 : checkLVRow lvF_r32 lvF_r33 lvG_r32 lvG_r33 = true := by decide
theorem lv_nodes_ok_32 : checkLVNodes lvF_r32 lvG_r32 = true := by decide
theorem lvF_len_32 : lvF_r32.length = 97 := rfl
theorem lvG_len_32 : lvG_r32.length = 97 := rfl
theorem lv_row_ok_33 : checkLVRow lvF_r33 lvF_r34 lvG_r33 lvG_r34 = true := by decide
theorem lv_nodes_ok_33 : checkLVNodes lvF_r33 lvG_r33 = true := by decide
theorem lvF_len_33 : lvF_r33.length = 95 := rfl
theorem lvG_len_33 : lvG_r33.length = 95 := rfl
theorem lv_row_ok_34 : checkLVRow lvF_r34 lvF_r35 lvG_r34 lvG_r35 = true := by decide
theorem lv_nodes_ok_34 : checkLVNodes lvF_r34 lvG_r34 = true := by decide
theorem lvF_len_34 : lvF_r34.length = 93 := rfl
theorem lvG_len_34 : lvG_r34.length = 93 := rfl
theorem lv_row_ok_35 : checkLVRow lvF_r35 lvF_r36 lvG_r35 lvG_r36 = true := by decide
theorem lv_nodes_ok_35 : checkLVNodes lvF_r35 lvG_r35 = true := by decide
theorem lvF_len_35 : lvF_r35.length = 91 := rfl
theorem lvG_len_35 : lvG_r35.length = 91 := rfl
theorem lv_row_ok_36 : checkLVRow lvF_r36 lvF_r37 lvG_r36 lvG_r37 = true := by decide
theorem lv_nodes_ok_36 : checkLVNodes lvF_r36 lvG_r36 = true := by decide
theorem lvF_len_36 : lvF_r36.length = 89 := rfl
theorem lvG_len_36 : lvG_r36.length = 89 := rfl
theorem lv_row_ok_37 : checkLVRow lvF_r37 lvF_r38 lvG_r37 lvG_r38 = true := by decide
theorem lv_nodes_ok_37 : checkLVNodes lvF_r37 lvG_r37 = true := by decide
theorem lvF_len_37 : lvF_r37.length = 87 := rfl
theorem lvG_len_37 : lvG_r37.length = 87 := rfl
theorem lv_row_ok_38 : checkLVRow lvF_r38 lvF_r39 lvG_r38 lvG_r39 = true := by decide
theorem lv_nodes_ok_38 : checkLVNodes lvF_r38 lvG_r38 = true := by decide
theorem lvF_len_38 : lvF_r38.length = 85 := rfl
theorem lvG_len_38 : lvG_r38.length = 85 := rfl
theorem lv_row_ok_39 : checkLVRow lvF_r39 lvF_r40 lvG_r39 lvG_r40 = true := by decide
theorem lv_nodes_ok_39 : checkLVNodes lvF_r39 lvG_r39 = true := by decide
theorem lvF_len_39 : lvF_r39.length = 83 := rfl
theorem lvG_len_39 : lvG_r39.length = 83 := rfl

end QROMExactConstants.P1LVCerts1
