/-
P1FixedCerts3.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Fixed-Time rows `b = 60..79`.
-/
import QROMExactConstants.P1WitnessFixedF
import QROMExactConstants.P1WitnessFixedG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1FixedCerts3
open QROMExactConstants.P1WitnessFixedF QROMExactConstants.P1WitnessFixedG QROMExactConstants.P1KernelChecker

theorem fixed_row_ok_60 : checkFixedRow fixedF_r60 fixedF_r61 fixedG_r60 fixedG_r61 = true := by decide
theorem fixed_nodes_ok_60 : checkFixedNodes fixedF_r60 fixedG_r60 = true := by decide
theorem fixedF_len_60 : fixedF_r60.length = 41 := rfl
theorem fixedG_len_60 : fixedG_r60.length = 41 := rfl
theorem fixed_row_ok_61 : checkFixedRow fixedF_r61 fixedF_r62 fixedG_r61 fixedG_r62 = true := by decide
theorem fixed_nodes_ok_61 : checkFixedNodes fixedF_r61 fixedG_r61 = true := by decide
theorem fixedF_len_61 : fixedF_r61.length = 39 := rfl
theorem fixedG_len_61 : fixedG_r61.length = 39 := rfl
theorem fixed_row_ok_62 : checkFixedRow fixedF_r62 fixedF_r63 fixedG_r62 fixedG_r63 = true := by decide
theorem fixed_nodes_ok_62 : checkFixedNodes fixedF_r62 fixedG_r62 = true := by decide
theorem fixedF_len_62 : fixedF_r62.length = 37 := rfl
theorem fixedG_len_62 : fixedG_r62.length = 37 := rfl
theorem fixed_row_ok_63 : checkFixedRow fixedF_r63 fixedF_r64 fixedG_r63 fixedG_r64 = true := by decide
theorem fixed_nodes_ok_63 : checkFixedNodes fixedF_r63 fixedG_r63 = true := by decide
theorem fixedF_len_63 : fixedF_r63.length = 35 := rfl
theorem fixedG_len_63 : fixedG_r63.length = 35 := rfl
theorem fixed_row_ok_64 : checkFixedRow fixedF_r64 fixedF_r65 fixedG_r64 fixedG_r65 = true := by decide
theorem fixed_nodes_ok_64 : checkFixedNodes fixedF_r64 fixedG_r64 = true := by decide
theorem fixedF_len_64 : fixedF_r64.length = 33 := rfl
theorem fixedG_len_64 : fixedG_r64.length = 33 := rfl
theorem fixed_row_ok_65 : checkFixedRow fixedF_r65 fixedF_r66 fixedG_r65 fixedG_r66 = true := by decide
theorem fixed_nodes_ok_65 : checkFixedNodes fixedF_r65 fixedG_r65 = true := by decide
theorem fixedF_len_65 : fixedF_r65.length = 31 := rfl
theorem fixedG_len_65 : fixedG_r65.length = 31 := rfl
theorem fixed_row_ok_66 : checkFixedRow fixedF_r66 fixedF_r67 fixedG_r66 fixedG_r67 = true := by decide
theorem fixed_nodes_ok_66 : checkFixedNodes fixedF_r66 fixedG_r66 = true := by decide
theorem fixedF_len_66 : fixedF_r66.length = 29 := rfl
theorem fixedG_len_66 : fixedG_r66.length = 29 := rfl
theorem fixed_row_ok_67 : checkFixedRow fixedF_r67 fixedF_r68 fixedG_r67 fixedG_r68 = true := by decide
theorem fixed_nodes_ok_67 : checkFixedNodes fixedF_r67 fixedG_r67 = true := by decide
theorem fixedF_len_67 : fixedF_r67.length = 27 := rfl
theorem fixedG_len_67 : fixedG_r67.length = 27 := rfl
theorem fixed_row_ok_68 : checkFixedRow fixedF_r68 fixedF_r69 fixedG_r68 fixedG_r69 = true := by decide
theorem fixed_nodes_ok_68 : checkFixedNodes fixedF_r68 fixedG_r68 = true := by decide
theorem fixedF_len_68 : fixedF_r68.length = 25 := rfl
theorem fixedG_len_68 : fixedG_r68.length = 25 := rfl
theorem fixed_row_ok_69 : checkFixedRow fixedF_r69 fixedF_r70 fixedG_r69 fixedG_r70 = true := by decide
theorem fixed_nodes_ok_69 : checkFixedNodes fixedF_r69 fixedG_r69 = true := by decide
theorem fixedF_len_69 : fixedF_r69.length = 23 := rfl
theorem fixedG_len_69 : fixedG_r69.length = 23 := rfl
theorem fixed_row_ok_70 : checkFixedRow fixedF_r70 fixedF_r71 fixedG_r70 fixedG_r71 = true := by decide
theorem fixed_nodes_ok_70 : checkFixedNodes fixedF_r70 fixedG_r70 = true := by decide
theorem fixedF_len_70 : fixedF_r70.length = 21 := rfl
theorem fixedG_len_70 : fixedG_r70.length = 21 := rfl
theorem fixed_row_ok_71 : checkFixedRow fixedF_r71 fixedF_r72 fixedG_r71 fixedG_r72 = true := by decide
theorem fixed_nodes_ok_71 : checkFixedNodes fixedF_r71 fixedG_r71 = true := by decide
theorem fixedF_len_71 : fixedF_r71.length = 19 := rfl
theorem fixedG_len_71 : fixedG_r71.length = 19 := rfl
theorem fixed_row_ok_72 : checkFixedRow fixedF_r72 fixedF_r73 fixedG_r72 fixedG_r73 = true := by decide
theorem fixed_nodes_ok_72 : checkFixedNodes fixedF_r72 fixedG_r72 = true := by decide
theorem fixedF_len_72 : fixedF_r72.length = 17 := rfl
theorem fixedG_len_72 : fixedG_r72.length = 17 := rfl
theorem fixed_row_ok_73 : checkFixedRow fixedF_r73 fixedF_r74 fixedG_r73 fixedG_r74 = true := by decide
theorem fixed_nodes_ok_73 : checkFixedNodes fixedF_r73 fixedG_r73 = true := by decide
theorem fixedF_len_73 : fixedF_r73.length = 15 := rfl
theorem fixedG_len_73 : fixedG_r73.length = 15 := rfl
theorem fixed_row_ok_74 : checkFixedRow fixedF_r74 fixedF_r75 fixedG_r74 fixedG_r75 = true := by decide
theorem fixed_nodes_ok_74 : checkFixedNodes fixedF_r74 fixedG_r74 = true := by decide
theorem fixedF_len_74 : fixedF_r74.length = 13 := rfl
theorem fixedG_len_74 : fixedG_r74.length = 13 := rfl
theorem fixed_row_ok_75 : checkFixedRow fixedF_r75 fixedF_r76 fixedG_r75 fixedG_r76 = true := by decide
theorem fixed_nodes_ok_75 : checkFixedNodes fixedF_r75 fixedG_r75 = true := by decide
theorem fixedF_len_75 : fixedF_r75.length = 11 := rfl
theorem fixedG_len_75 : fixedG_r75.length = 11 := rfl
theorem fixed_row_ok_76 : checkFixedRow fixedF_r76 fixedF_r77 fixedG_r76 fixedG_r77 = true := by decide
theorem fixed_nodes_ok_76 : checkFixedNodes fixedF_r76 fixedG_r76 = true := by decide
theorem fixedF_len_76 : fixedF_r76.length = 9 := rfl
theorem fixedG_len_76 : fixedG_r76.length = 9 := rfl
theorem fixed_row_ok_77 : checkFixedRow fixedF_r77 fixedF_r78 fixedG_r77 fixedG_r78 = true := by decide
theorem fixed_nodes_ok_77 : checkFixedNodes fixedF_r77 fixedG_r77 = true := by decide
theorem fixedF_len_77 : fixedF_r77.length = 7 := rfl
theorem fixedG_len_77 : fixedG_r77.length = 7 := rfl
theorem fixed_row_ok_78 : checkFixedRow fixedF_r78 fixedF_r79 fixedG_r78 fixedG_r79 = true := by decide
theorem fixed_nodes_ok_78 : checkFixedNodes fixedF_r78 fixedG_r78 = true := by decide
theorem fixedF_len_78 : fixedF_r78.length = 5 := rfl
theorem fixedG_len_78 : fixedG_r78.length = 5 := rfl
theorem fixed_row_ok_79 : checkFixedRow fixedF_r79 fixedF_r80 fixedG_r79 fixedG_r80 = true := by decide
theorem fixed_nodes_ok_79 : checkFixedNodes fixedF_r79 fixedG_r79 = true := by decide
theorem fixedF_len_79 : fixedF_r79.length = 3 := rfl
theorem fixedG_len_79 : fixedG_r79.length = 3 := rfl
theorem fixed_nodes_ok_80 : checkFixedNodes fixedF_r80 fixedG_r80 = true := by decide
theorem fixedF_len_80 : fixedF_r80.length = 1 := rfl
theorem fixedG_len_80 : fixedG_r80.length = 1 := rfl
theorem fixedF_r0_head : fixedF_r0[0]! = 9994154 := by
  have h1 : ∀ l : List Int, l[0]! = l.headD 0 := fun l => by cases l <;> simp [List.getElem!_eq_getElem?_getD]
  rw [h1]; decide

end QROMExactConstants.P1FixedCerts3
