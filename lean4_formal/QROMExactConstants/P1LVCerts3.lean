/-
P1LVCerts3.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Adaptive Las Vegas rows `b = 60..79`.
-/
import QROMExactConstants.P1WitnessLVF
import QROMExactConstants.P1WitnessLVG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1LVCerts3
open QROMExactConstants.P1WitnessLVF QROMExactConstants.P1WitnessLVG QROMExactConstants.P1KernelChecker

theorem lv_row_ok_60 : checkLVRow lvF_r60 lvF_r61 lvG_r60 lvG_r61 = true := by decide
theorem lv_nodes_ok_60 : checkLVNodes lvF_r60 lvG_r60 = true := by decide
theorem lvF_len_60 : lvF_r60.length = 41 := rfl
theorem lvG_len_60 : lvG_r60.length = 41 := rfl
theorem lv_row_ok_61 : checkLVRow lvF_r61 lvF_r62 lvG_r61 lvG_r62 = true := by decide
theorem lv_nodes_ok_61 : checkLVNodes lvF_r61 lvG_r61 = true := by decide
theorem lvF_len_61 : lvF_r61.length = 39 := rfl
theorem lvG_len_61 : lvG_r61.length = 39 := rfl
theorem lv_row_ok_62 : checkLVRow lvF_r62 lvF_r63 lvG_r62 lvG_r63 = true := by decide
theorem lv_nodes_ok_62 : checkLVNodes lvF_r62 lvG_r62 = true := by decide
theorem lvF_len_62 : lvF_r62.length = 37 := rfl
theorem lvG_len_62 : lvG_r62.length = 37 := rfl
theorem lv_row_ok_63 : checkLVRow lvF_r63 lvF_r64 lvG_r63 lvG_r64 = true := by decide
theorem lv_nodes_ok_63 : checkLVNodes lvF_r63 lvG_r63 = true := by decide
theorem lvF_len_63 : lvF_r63.length = 35 := rfl
theorem lvG_len_63 : lvG_r63.length = 35 := rfl
theorem lv_row_ok_64 : checkLVRow lvF_r64 lvF_r65 lvG_r64 lvG_r65 = true := by decide
theorem lv_nodes_ok_64 : checkLVNodes lvF_r64 lvG_r64 = true := by decide
theorem lvF_len_64 : lvF_r64.length = 33 := rfl
theorem lvG_len_64 : lvG_r64.length = 33 := rfl
theorem lv_row_ok_65 : checkLVRow lvF_r65 lvF_r66 lvG_r65 lvG_r66 = true := by decide
theorem lv_nodes_ok_65 : checkLVNodes lvF_r65 lvG_r65 = true := by decide
theorem lvF_len_65 : lvF_r65.length = 31 := rfl
theorem lvG_len_65 : lvG_r65.length = 31 := rfl
theorem lv_row_ok_66 : checkLVRow lvF_r66 lvF_r67 lvG_r66 lvG_r67 = true := by decide
theorem lv_nodes_ok_66 : checkLVNodes lvF_r66 lvG_r66 = true := by decide
theorem lvF_len_66 : lvF_r66.length = 29 := rfl
theorem lvG_len_66 : lvG_r66.length = 29 := rfl
theorem lv_row_ok_67 : checkLVRow lvF_r67 lvF_r68 lvG_r67 lvG_r68 = true := by decide
theorem lv_nodes_ok_67 : checkLVNodes lvF_r67 lvG_r67 = true := by decide
theorem lvF_len_67 : lvF_r67.length = 27 := rfl
theorem lvG_len_67 : lvG_r67.length = 27 := rfl
theorem lv_row_ok_68 : checkLVRow lvF_r68 lvF_r69 lvG_r68 lvG_r69 = true := by decide
theorem lv_nodes_ok_68 : checkLVNodes lvF_r68 lvG_r68 = true := by decide
theorem lvF_len_68 : lvF_r68.length = 25 := rfl
theorem lvG_len_68 : lvG_r68.length = 25 := rfl
theorem lv_row_ok_69 : checkLVRow lvF_r69 lvF_r70 lvG_r69 lvG_r70 = true := by decide
theorem lv_nodes_ok_69 : checkLVNodes lvF_r69 lvG_r69 = true := by decide
theorem lvF_len_69 : lvF_r69.length = 23 := rfl
theorem lvG_len_69 : lvG_r69.length = 23 := rfl
theorem lv_row_ok_70 : checkLVRow lvF_r70 lvF_r71 lvG_r70 lvG_r71 = true := by decide
theorem lv_nodes_ok_70 : checkLVNodes lvF_r70 lvG_r70 = true := by decide
theorem lvF_len_70 : lvF_r70.length = 21 := rfl
theorem lvG_len_70 : lvG_r70.length = 21 := rfl
theorem lv_row_ok_71 : checkLVRow lvF_r71 lvF_r72 lvG_r71 lvG_r72 = true := by decide
theorem lv_nodes_ok_71 : checkLVNodes lvF_r71 lvG_r71 = true := by decide
theorem lvF_len_71 : lvF_r71.length = 19 := rfl
theorem lvG_len_71 : lvG_r71.length = 19 := rfl
theorem lv_row_ok_72 : checkLVRow lvF_r72 lvF_r73 lvG_r72 lvG_r73 = true := by decide
theorem lv_nodes_ok_72 : checkLVNodes lvF_r72 lvG_r72 = true := by decide
theorem lvF_len_72 : lvF_r72.length = 17 := rfl
theorem lvG_len_72 : lvG_r72.length = 17 := rfl
theorem lv_row_ok_73 : checkLVRow lvF_r73 lvF_r74 lvG_r73 lvG_r74 = true := by decide
theorem lv_nodes_ok_73 : checkLVNodes lvF_r73 lvG_r73 = true := by decide
theorem lvF_len_73 : lvF_r73.length = 15 := rfl
theorem lvG_len_73 : lvG_r73.length = 15 := rfl
theorem lv_row_ok_74 : checkLVRow lvF_r74 lvF_r75 lvG_r74 lvG_r75 = true := by decide
theorem lv_nodes_ok_74 : checkLVNodes lvF_r74 lvG_r74 = true := by decide
theorem lvF_len_74 : lvF_r74.length = 13 := rfl
theorem lvG_len_74 : lvG_r74.length = 13 := rfl
theorem lv_row_ok_75 : checkLVRow lvF_r75 lvF_r76 lvG_r75 lvG_r76 = true := by decide
theorem lv_nodes_ok_75 : checkLVNodes lvF_r75 lvG_r75 = true := by decide
theorem lvF_len_75 : lvF_r75.length = 11 := rfl
theorem lvG_len_75 : lvG_r75.length = 11 := rfl
theorem lv_row_ok_76 : checkLVRow lvF_r76 lvF_r77 lvG_r76 lvG_r77 = true := by decide
theorem lv_nodes_ok_76 : checkLVNodes lvF_r76 lvG_r76 = true := by decide
theorem lvF_len_76 : lvF_r76.length = 9 := rfl
theorem lvG_len_76 : lvG_r76.length = 9 := rfl
theorem lv_row_ok_77 : checkLVRow lvF_r77 lvF_r78 lvG_r77 lvG_r78 = true := by decide
theorem lv_nodes_ok_77 : checkLVNodes lvF_r77 lvG_r77 = true := by decide
theorem lvF_len_77 : lvF_r77.length = 7 := rfl
theorem lvG_len_77 : lvG_r77.length = 7 := rfl
theorem lv_row_ok_78 : checkLVRow lvF_r78 lvF_r79 lvG_r78 lvG_r79 = true := by decide
theorem lv_nodes_ok_78 : checkLVNodes lvF_r78 lvG_r78 = true := by decide
theorem lvF_len_78 : lvF_r78.length = 5 := rfl
theorem lvG_len_78 : lvG_r78.length = 5 := rfl
theorem lv_row_ok_79 : checkLVRow lvF_r79 lvF_r80 lvG_r79 lvG_r80 = true := by decide
theorem lv_nodes_ok_79 : checkLVNodes lvF_r79 lvG_r79 = true := by decide
theorem lvF_len_79 : lvF_r79.length = 3 := rfl
theorem lvG_len_79 : lvG_r79.length = 3 := rfl
theorem lv_nodes_ok_80 : checkLVNodes lvF_r80 lvG_r80 = true := by decide
theorem lvF_len_80 : lvF_r80.length = 1 := rfl
theorem lvG_len_80 : lvG_r80.length = 1 := rfl
theorem lvF_r0_head : lvF_r0[0]! = 15056747 := by
  have h1 : ∀ l : List Int, l[0]! = l.headD 0 := fun l => by cases l <;> simp [List.getElem!_eq_getElem?_getD]
  rw [h1]; decide

end QROMExactConstants.P1LVCerts3
