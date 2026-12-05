/-
P1FixedCerts2.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Fixed-Time rows `b = 40..59`.
-/
import QROMExactConstants.P1WitnessFixedF
import QROMExactConstants.P1WitnessFixedG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1FixedCerts2
open QROMExactConstants.P1WitnessFixedF QROMExactConstants.P1WitnessFixedG QROMExactConstants.P1KernelChecker

theorem fixed_row_ok_40 : checkFixedRow fixedF_r40 fixedF_r41 fixedG_r40 fixedG_r41 = true := by decide
theorem fixed_nodes_ok_40 : checkFixedNodes fixedF_r40 fixedG_r40 = true := by decide
theorem fixedF_len_40 : fixedF_r40.length = 81 := rfl
theorem fixedG_len_40 : fixedG_r40.length = 81 := rfl
theorem fixed_row_ok_41 : checkFixedRow fixedF_r41 fixedF_r42 fixedG_r41 fixedG_r42 = true := by decide
theorem fixed_nodes_ok_41 : checkFixedNodes fixedF_r41 fixedG_r41 = true := by decide
theorem fixedF_len_41 : fixedF_r41.length = 79 := rfl
theorem fixedG_len_41 : fixedG_r41.length = 79 := rfl
theorem fixed_row_ok_42 : checkFixedRow fixedF_r42 fixedF_r43 fixedG_r42 fixedG_r43 = true := by decide
theorem fixed_nodes_ok_42 : checkFixedNodes fixedF_r42 fixedG_r42 = true := by decide
theorem fixedF_len_42 : fixedF_r42.length = 77 := rfl
theorem fixedG_len_42 : fixedG_r42.length = 77 := rfl
theorem fixed_row_ok_43 : checkFixedRow fixedF_r43 fixedF_r44 fixedG_r43 fixedG_r44 = true := by decide
theorem fixed_nodes_ok_43 : checkFixedNodes fixedF_r43 fixedG_r43 = true := by decide
theorem fixedF_len_43 : fixedF_r43.length = 75 := rfl
theorem fixedG_len_43 : fixedG_r43.length = 75 := rfl
theorem fixed_row_ok_44 : checkFixedRow fixedF_r44 fixedF_r45 fixedG_r44 fixedG_r45 = true := by decide
theorem fixed_nodes_ok_44 : checkFixedNodes fixedF_r44 fixedG_r44 = true := by decide
theorem fixedF_len_44 : fixedF_r44.length = 73 := rfl
theorem fixedG_len_44 : fixedG_r44.length = 73 := rfl
theorem fixed_row_ok_45 : checkFixedRow fixedF_r45 fixedF_r46 fixedG_r45 fixedG_r46 = true := by decide
theorem fixed_nodes_ok_45 : checkFixedNodes fixedF_r45 fixedG_r45 = true := by decide
theorem fixedF_len_45 : fixedF_r45.length = 71 := rfl
theorem fixedG_len_45 : fixedG_r45.length = 71 := rfl
theorem fixed_row_ok_46 : checkFixedRow fixedF_r46 fixedF_r47 fixedG_r46 fixedG_r47 = true := by decide
theorem fixed_nodes_ok_46 : checkFixedNodes fixedF_r46 fixedG_r46 = true := by decide
theorem fixedF_len_46 : fixedF_r46.length = 69 := rfl
theorem fixedG_len_46 : fixedG_r46.length = 69 := rfl
theorem fixed_row_ok_47 : checkFixedRow fixedF_r47 fixedF_r48 fixedG_r47 fixedG_r48 = true := by decide
theorem fixed_nodes_ok_47 : checkFixedNodes fixedF_r47 fixedG_r47 = true := by decide
theorem fixedF_len_47 : fixedF_r47.length = 67 := rfl
theorem fixedG_len_47 : fixedG_r47.length = 67 := rfl
theorem fixed_row_ok_48 : checkFixedRow fixedF_r48 fixedF_r49 fixedG_r48 fixedG_r49 = true := by decide
theorem fixed_nodes_ok_48 : checkFixedNodes fixedF_r48 fixedG_r48 = true := by decide
theorem fixedF_len_48 : fixedF_r48.length = 65 := rfl
theorem fixedG_len_48 : fixedG_r48.length = 65 := rfl
theorem fixed_row_ok_49 : checkFixedRow fixedF_r49 fixedF_r50 fixedG_r49 fixedG_r50 = true := by decide
theorem fixed_nodes_ok_49 : checkFixedNodes fixedF_r49 fixedG_r49 = true := by decide
theorem fixedF_len_49 : fixedF_r49.length = 63 := rfl
theorem fixedG_len_49 : fixedG_r49.length = 63 := rfl
theorem fixed_row_ok_50 : checkFixedRow fixedF_r50 fixedF_r51 fixedG_r50 fixedG_r51 = true := by decide
theorem fixed_nodes_ok_50 : checkFixedNodes fixedF_r50 fixedG_r50 = true := by decide
theorem fixedF_len_50 : fixedF_r50.length = 61 := rfl
theorem fixedG_len_50 : fixedG_r50.length = 61 := rfl
theorem fixed_row_ok_51 : checkFixedRow fixedF_r51 fixedF_r52 fixedG_r51 fixedG_r52 = true := by decide
theorem fixed_nodes_ok_51 : checkFixedNodes fixedF_r51 fixedG_r51 = true := by decide
theorem fixedF_len_51 : fixedF_r51.length = 59 := rfl
theorem fixedG_len_51 : fixedG_r51.length = 59 := rfl
theorem fixed_row_ok_52 : checkFixedRow fixedF_r52 fixedF_r53 fixedG_r52 fixedG_r53 = true := by decide
theorem fixed_nodes_ok_52 : checkFixedNodes fixedF_r52 fixedG_r52 = true := by decide
theorem fixedF_len_52 : fixedF_r52.length = 57 := rfl
theorem fixedG_len_52 : fixedG_r52.length = 57 := rfl
theorem fixed_row_ok_53 : checkFixedRow fixedF_r53 fixedF_r54 fixedG_r53 fixedG_r54 = true := by decide
theorem fixed_nodes_ok_53 : checkFixedNodes fixedF_r53 fixedG_r53 = true := by decide
theorem fixedF_len_53 : fixedF_r53.length = 55 := rfl
theorem fixedG_len_53 : fixedG_r53.length = 55 := rfl
theorem fixed_row_ok_54 : checkFixedRow fixedF_r54 fixedF_r55 fixedG_r54 fixedG_r55 = true := by decide
theorem fixed_nodes_ok_54 : checkFixedNodes fixedF_r54 fixedG_r54 = true := by decide
theorem fixedF_len_54 : fixedF_r54.length = 53 := rfl
theorem fixedG_len_54 : fixedG_r54.length = 53 := rfl
theorem fixed_row_ok_55 : checkFixedRow fixedF_r55 fixedF_r56 fixedG_r55 fixedG_r56 = true := by decide
theorem fixed_nodes_ok_55 : checkFixedNodes fixedF_r55 fixedG_r55 = true := by decide
theorem fixedF_len_55 : fixedF_r55.length = 51 := rfl
theorem fixedG_len_55 : fixedG_r55.length = 51 := rfl
theorem fixed_row_ok_56 : checkFixedRow fixedF_r56 fixedF_r57 fixedG_r56 fixedG_r57 = true := by decide
theorem fixed_nodes_ok_56 : checkFixedNodes fixedF_r56 fixedG_r56 = true := by decide
theorem fixedF_len_56 : fixedF_r56.length = 49 := rfl
theorem fixedG_len_56 : fixedG_r56.length = 49 := rfl
theorem fixed_row_ok_57 : checkFixedRow fixedF_r57 fixedF_r58 fixedG_r57 fixedG_r58 = true := by decide
theorem fixed_nodes_ok_57 : checkFixedNodes fixedF_r57 fixedG_r57 = true := by decide
theorem fixedF_len_57 : fixedF_r57.length = 47 := rfl
theorem fixedG_len_57 : fixedG_r57.length = 47 := rfl
theorem fixed_row_ok_58 : checkFixedRow fixedF_r58 fixedF_r59 fixedG_r58 fixedG_r59 = true := by decide
theorem fixed_nodes_ok_58 : checkFixedNodes fixedF_r58 fixedG_r58 = true := by decide
theorem fixedF_len_58 : fixedF_r58.length = 45 := rfl
theorem fixedG_len_58 : fixedG_r58.length = 45 := rfl
theorem fixed_row_ok_59 : checkFixedRow fixedF_r59 fixedF_r60 fixedG_r59 fixedG_r60 = true := by decide
theorem fixed_nodes_ok_59 : checkFixedNodes fixedF_r59 fixedG_r59 = true := by decide
theorem fixedF_len_59 : fixedF_r59.length = 43 := rfl
theorem fixedG_len_59 : fixedG_r59.length = 43 := rfl

end QROMExactConstants.P1FixedCerts2
