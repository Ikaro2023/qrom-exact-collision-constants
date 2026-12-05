/-
P1LVCerts2.lean
Pure-kernel `decide` verification (zero `native_decide`, zero `Lean.ofReduceBool`,
zero Mathlib imports) for Adaptive Las Vegas rows `b = 40..59`.
-/
import QROMExactConstants.P1WitnessLVF
import QROMExactConstants.P1WitnessLVG
import QROMExactConstants.P1KernelChecker

namespace QROMExactConstants.P1LVCerts2
open QROMExactConstants.P1WitnessLVF QROMExactConstants.P1WitnessLVG QROMExactConstants.P1KernelChecker

theorem lv_row_ok_40 : checkLVRow lvF_r40 lvF_r41 lvG_r40 lvG_r41 = true := by decide
theorem lv_nodes_ok_40 : checkLVNodes lvF_r40 lvG_r40 = true := by decide
theorem lvF_len_40 : lvF_r40.length = 81 := rfl
theorem lvG_len_40 : lvG_r40.length = 81 := rfl
theorem lv_row_ok_41 : checkLVRow lvF_r41 lvF_r42 lvG_r41 lvG_r42 = true := by decide
theorem lv_nodes_ok_41 : checkLVNodes lvF_r41 lvG_r41 = true := by decide
theorem lvF_len_41 : lvF_r41.length = 79 := rfl
theorem lvG_len_41 : lvG_r41.length = 79 := rfl
theorem lv_row_ok_42 : checkLVRow lvF_r42 lvF_r43 lvG_r42 lvG_r43 = true := by decide
theorem lv_nodes_ok_42 : checkLVNodes lvF_r42 lvG_r42 = true := by decide
theorem lvF_len_42 : lvF_r42.length = 77 := rfl
theorem lvG_len_42 : lvG_r42.length = 77 := rfl
theorem lv_row_ok_43 : checkLVRow lvF_r43 lvF_r44 lvG_r43 lvG_r44 = true := by decide
theorem lv_nodes_ok_43 : checkLVNodes lvF_r43 lvG_r43 = true := by decide
theorem lvF_len_43 : lvF_r43.length = 75 := rfl
theorem lvG_len_43 : lvG_r43.length = 75 := rfl
theorem lv_row_ok_44 : checkLVRow lvF_r44 lvF_r45 lvG_r44 lvG_r45 = true := by decide
theorem lv_nodes_ok_44 : checkLVNodes lvF_r44 lvG_r44 = true := by decide
theorem lvF_len_44 : lvF_r44.length = 73 := rfl
theorem lvG_len_44 : lvG_r44.length = 73 := rfl
theorem lv_row_ok_45 : checkLVRow lvF_r45 lvF_r46 lvG_r45 lvG_r46 = true := by decide
theorem lv_nodes_ok_45 : checkLVNodes lvF_r45 lvG_r45 = true := by decide
theorem lvF_len_45 : lvF_r45.length = 71 := rfl
theorem lvG_len_45 : lvG_r45.length = 71 := rfl
theorem lv_row_ok_46 : checkLVRow lvF_r46 lvF_r47 lvG_r46 lvG_r47 = true := by decide
theorem lv_nodes_ok_46 : checkLVNodes lvF_r46 lvG_r46 = true := by decide
theorem lvF_len_46 : lvF_r46.length = 69 := rfl
theorem lvG_len_46 : lvG_r46.length = 69 := rfl
theorem lv_row_ok_47 : checkLVRow lvF_r47 lvF_r48 lvG_r47 lvG_r48 = true := by decide
theorem lv_nodes_ok_47 : checkLVNodes lvF_r47 lvG_r47 = true := by decide
theorem lvF_len_47 : lvF_r47.length = 67 := rfl
theorem lvG_len_47 : lvG_r47.length = 67 := rfl
theorem lv_row_ok_48 : checkLVRow lvF_r48 lvF_r49 lvG_r48 lvG_r49 = true := by decide
theorem lv_nodes_ok_48 : checkLVNodes lvF_r48 lvG_r48 = true := by decide
theorem lvF_len_48 : lvF_r48.length = 65 := rfl
theorem lvG_len_48 : lvG_r48.length = 65 := rfl
theorem lv_row_ok_49 : checkLVRow lvF_r49 lvF_r50 lvG_r49 lvG_r50 = true := by decide
theorem lv_nodes_ok_49 : checkLVNodes lvF_r49 lvG_r49 = true := by decide
theorem lvF_len_49 : lvF_r49.length = 63 := rfl
theorem lvG_len_49 : lvG_r49.length = 63 := rfl
theorem lv_row_ok_50 : checkLVRow lvF_r50 lvF_r51 lvG_r50 lvG_r51 = true := by decide
theorem lv_nodes_ok_50 : checkLVNodes lvF_r50 lvG_r50 = true := by decide
theorem lvF_len_50 : lvF_r50.length = 61 := rfl
theorem lvG_len_50 : lvG_r50.length = 61 := rfl
theorem lv_row_ok_51 : checkLVRow lvF_r51 lvF_r52 lvG_r51 lvG_r52 = true := by decide
theorem lv_nodes_ok_51 : checkLVNodes lvF_r51 lvG_r51 = true := by decide
theorem lvF_len_51 : lvF_r51.length = 59 := rfl
theorem lvG_len_51 : lvG_r51.length = 59 := rfl
theorem lv_row_ok_52 : checkLVRow lvF_r52 lvF_r53 lvG_r52 lvG_r53 = true := by decide
theorem lv_nodes_ok_52 : checkLVNodes lvF_r52 lvG_r52 = true := by decide
theorem lvF_len_52 : lvF_r52.length = 57 := rfl
theorem lvG_len_52 : lvG_r52.length = 57 := rfl
theorem lv_row_ok_53 : checkLVRow lvF_r53 lvF_r54 lvG_r53 lvG_r54 = true := by decide
theorem lv_nodes_ok_53 : checkLVNodes lvF_r53 lvG_r53 = true := by decide
theorem lvF_len_53 : lvF_r53.length = 55 := rfl
theorem lvG_len_53 : lvG_r53.length = 55 := rfl
theorem lv_row_ok_54 : checkLVRow lvF_r54 lvF_r55 lvG_r54 lvG_r55 = true := by decide
theorem lv_nodes_ok_54 : checkLVNodes lvF_r54 lvG_r54 = true := by decide
theorem lvF_len_54 : lvF_r54.length = 53 := rfl
theorem lvG_len_54 : lvG_r54.length = 53 := rfl
theorem lv_row_ok_55 : checkLVRow lvF_r55 lvF_r56 lvG_r55 lvG_r56 = true := by decide
theorem lv_nodes_ok_55 : checkLVNodes lvF_r55 lvG_r55 = true := by decide
theorem lvF_len_55 : lvF_r55.length = 51 := rfl
theorem lvG_len_55 : lvG_r55.length = 51 := rfl
theorem lv_row_ok_56 : checkLVRow lvF_r56 lvF_r57 lvG_r56 lvG_r57 = true := by decide
theorem lv_nodes_ok_56 : checkLVNodes lvF_r56 lvG_r56 = true := by decide
theorem lvF_len_56 : lvF_r56.length = 49 := rfl
theorem lvG_len_56 : lvG_r56.length = 49 := rfl
theorem lv_row_ok_57 : checkLVRow lvF_r57 lvF_r58 lvG_r57 lvG_r58 = true := by decide
theorem lv_nodes_ok_57 : checkLVNodes lvF_r57 lvG_r57 = true := by decide
theorem lvF_len_57 : lvF_r57.length = 47 := rfl
theorem lvG_len_57 : lvG_r57.length = 47 := rfl
theorem lv_row_ok_58 : checkLVRow lvF_r58 lvF_r59 lvG_r58 lvG_r59 = true := by decide
theorem lv_nodes_ok_58 : checkLVNodes lvF_r58 lvG_r58 = true := by decide
theorem lvF_len_58 : lvF_r58.length = 45 := rfl
theorem lvG_len_58 : lvG_r58.length = 45 := rfl
theorem lv_row_ok_59 : checkLVRow lvF_r59 lvF_r60 lvG_r59 lvG_r60 = true := by decide
theorem lv_nodes_ok_59 : checkLVNodes lvF_r59 lvG_r59 = true := by decide
theorem lvF_len_59 : lvF_r59.length = 43 := rfl
theorem lvG_len_59 : lvG_r59.length = 43 := rfl

end QROMExactConstants.P1LVCerts2
