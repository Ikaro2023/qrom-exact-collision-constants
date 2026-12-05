/-
P1WitnessData.lean
Pure-kernel quantized P1 witness arrays (`SCALE = 10^7`, `Ng = 80`, 6,561 vertices, 12,800 simplices)
and aggregated row-verification theorems proved exclusively by pure Lean 4 kernel `decide`
(zero `native_decide`, zero `Lean.ofReduceBool`, zero `sorry`).
-/
import QROMExactConstants.P1WitnessFixedF
import QROMExactConstants.P1WitnessFixedG
import QROMExactConstants.P1WitnessLVF
import QROMExactConstants.P1WitnessLVG
import QROMExactConstants.P1KernelChecker
import QROMExactConstants.P1FixedCerts0
import QROMExactConstants.P1FixedCerts1
import QROMExactConstants.P1FixedCerts2
import QROMExactConstants.P1FixedCerts3
import QROMExactConstants.P1LVCerts0
import QROMExactConstants.P1LVCerts1
import QROMExactConstants.P1LVCerts2
import QROMExactConstants.P1LVCerts3

namespace QROMExactConstants.P1WitnessData

open QROMExactConstants.P1WitnessFixedF
  QROMExactConstants.P1WitnessFixedG
  QROMExactConstants.P1WitnessLVF
  QROMExactConstants.P1WitnessLVG
  QROMExactConstants.P1KernelChecker
  QROMExactConstants.P1FixedCerts0
  QROMExactConstants.P1FixedCerts1
  QROMExactConstants.P1FixedCerts2
  QROMExactConstants.P1FixedCerts3
  QROMExactConstants.P1LVCerts0
  QROMExactConstants.P1LVCerts1
  QROMExactConstants.P1LVCerts2
  QROMExactConstants.P1LVCerts3

def fixedF_arr : Array Int := fixedF_rows.flatten.toArray
def fixedG_arr : Array Int := fixedG_rows.flatten.toArray
def lvF_arr : Array Int := lvF_rows.flatten.toArray
def lvG_arr : Array Int := lvG_rows.flatten.toArray

theorem fixedF_rows_len : fixedF_rows.length = 81 := rfl
theorem fixedG_rows_len : fixedG_rows.length = 81 := rfl
theorem lvF_rows_len : lvF_rows.length = 81 := rfl
theorem lvG_rows_len : lvG_rows.length = 81 := rfl

theorem fixedF_row_len : ∀ k, k < 81 → (fixedF_rows[k]!).length = 161 - 2 * k
  | 0, _ => fixedF_len_0
  | 1, _ => fixedF_len_1
  | 2, _ => fixedF_len_2
  | 3, _ => fixedF_len_3
  | 4, _ => fixedF_len_4
  | 5, _ => fixedF_len_5
  | 6, _ => fixedF_len_6
  | 7, _ => fixedF_len_7
  | 8, _ => fixedF_len_8
  | 9, _ => fixedF_len_9
  | 10, _ => fixedF_len_10
  | 11, _ => fixedF_len_11
  | 12, _ => fixedF_len_12
  | 13, _ => fixedF_len_13
  | 14, _ => fixedF_len_14
  | 15, _ => fixedF_len_15
  | 16, _ => fixedF_len_16
  | 17, _ => fixedF_len_17
  | 18, _ => fixedF_len_18
  | 19, _ => fixedF_len_19
  | 20, _ => fixedF_len_20
  | 21, _ => fixedF_len_21
  | 22, _ => fixedF_len_22
  | 23, _ => fixedF_len_23
  | 24, _ => fixedF_len_24
  | 25, _ => fixedF_len_25
  | 26, _ => fixedF_len_26
  | 27, _ => fixedF_len_27
  | 28, _ => fixedF_len_28
  | 29, _ => fixedF_len_29
  | 30, _ => fixedF_len_30
  | 31, _ => fixedF_len_31
  | 32, _ => fixedF_len_32
  | 33, _ => fixedF_len_33
  | 34, _ => fixedF_len_34
  | 35, _ => fixedF_len_35
  | 36, _ => fixedF_len_36
  | 37, _ => fixedF_len_37
  | 38, _ => fixedF_len_38
  | 39, _ => fixedF_len_39
  | 40, _ => fixedF_len_40
  | 41, _ => fixedF_len_41
  | 42, _ => fixedF_len_42
  | 43, _ => fixedF_len_43
  | 44, _ => fixedF_len_44
  | 45, _ => fixedF_len_45
  | 46, _ => fixedF_len_46
  | 47, _ => fixedF_len_47
  | 48, _ => fixedF_len_48
  | 49, _ => fixedF_len_49
  | 50, _ => fixedF_len_50
  | 51, _ => fixedF_len_51
  | 52, _ => fixedF_len_52
  | 53, _ => fixedF_len_53
  | 54, _ => fixedF_len_54
  | 55, _ => fixedF_len_55
  | 56, _ => fixedF_len_56
  | 57, _ => fixedF_len_57
  | 58, _ => fixedF_len_58
  | 59, _ => fixedF_len_59
  | 60, _ => fixedF_len_60
  | 61, _ => fixedF_len_61
  | 62, _ => fixedF_len_62
  | 63, _ => fixedF_len_63
  | 64, _ => fixedF_len_64
  | 65, _ => fixedF_len_65
  | 66, _ => fixedF_len_66
  | 67, _ => fixedF_len_67
  | 68, _ => fixedF_len_68
  | 69, _ => fixedF_len_69
  | 70, _ => fixedF_len_70
  | 71, _ => fixedF_len_71
  | 72, _ => fixedF_len_72
  | 73, _ => fixedF_len_73
  | 74, _ => fixedF_len_74
  | 75, _ => fixedF_len_75
  | 76, _ => fixedF_len_76
  | 77, _ => fixedF_len_77
  | 78, _ => fixedF_len_78
  | 79, _ => fixedF_len_79
  | 80, _ => fixedF_len_80
  | _ + 81, h => by omega

theorem fixedG_row_len : ∀ k, k < 81 → (fixedG_rows[k]!).length = 161 - 2 * k
  | 0, _ => fixedG_len_0
  | 1, _ => fixedG_len_1
  | 2, _ => fixedG_len_2
  | 3, _ => fixedG_len_3
  | 4, _ => fixedG_len_4
  | 5, _ => fixedG_len_5
  | 6, _ => fixedG_len_6
  | 7, _ => fixedG_len_7
  | 8, _ => fixedG_len_8
  | 9, _ => fixedG_len_9
  | 10, _ => fixedG_len_10
  | 11, _ => fixedG_len_11
  | 12, _ => fixedG_len_12
  | 13, _ => fixedG_len_13
  | 14, _ => fixedG_len_14
  | 15, _ => fixedG_len_15
  | 16, _ => fixedG_len_16
  | 17, _ => fixedG_len_17
  | 18, _ => fixedG_len_18
  | 19, _ => fixedG_len_19
  | 20, _ => fixedG_len_20
  | 21, _ => fixedG_len_21
  | 22, _ => fixedG_len_22
  | 23, _ => fixedG_len_23
  | 24, _ => fixedG_len_24
  | 25, _ => fixedG_len_25
  | 26, _ => fixedG_len_26
  | 27, _ => fixedG_len_27
  | 28, _ => fixedG_len_28
  | 29, _ => fixedG_len_29
  | 30, _ => fixedG_len_30
  | 31, _ => fixedG_len_31
  | 32, _ => fixedG_len_32
  | 33, _ => fixedG_len_33
  | 34, _ => fixedG_len_34
  | 35, _ => fixedG_len_35
  | 36, _ => fixedG_len_36
  | 37, _ => fixedG_len_37
  | 38, _ => fixedG_len_38
  | 39, _ => fixedG_len_39
  | 40, _ => fixedG_len_40
  | 41, _ => fixedG_len_41
  | 42, _ => fixedG_len_42
  | 43, _ => fixedG_len_43
  | 44, _ => fixedG_len_44
  | 45, _ => fixedG_len_45
  | 46, _ => fixedG_len_46
  | 47, _ => fixedG_len_47
  | 48, _ => fixedG_len_48
  | 49, _ => fixedG_len_49
  | 50, _ => fixedG_len_50
  | 51, _ => fixedG_len_51
  | 52, _ => fixedG_len_52
  | 53, _ => fixedG_len_53
  | 54, _ => fixedG_len_54
  | 55, _ => fixedG_len_55
  | 56, _ => fixedG_len_56
  | 57, _ => fixedG_len_57
  | 58, _ => fixedG_len_58
  | 59, _ => fixedG_len_59
  | 60, _ => fixedG_len_60
  | 61, _ => fixedG_len_61
  | 62, _ => fixedG_len_62
  | 63, _ => fixedG_len_63
  | 64, _ => fixedG_len_64
  | 65, _ => fixedG_len_65
  | 66, _ => fixedG_len_66
  | 67, _ => fixedG_len_67
  | 68, _ => fixedG_len_68
  | 69, _ => fixedG_len_69
  | 70, _ => fixedG_len_70
  | 71, _ => fixedG_len_71
  | 72, _ => fixedG_len_72
  | 73, _ => fixedG_len_73
  | 74, _ => fixedG_len_74
  | 75, _ => fixedG_len_75
  | 76, _ => fixedG_len_76
  | 77, _ => fixedG_len_77
  | 78, _ => fixedG_len_78
  | 79, _ => fixedG_len_79
  | 80, _ => fixedG_len_80
  | _ + 81, h => by omega

theorem lvF_row_len : ∀ k, k < 81 → (lvF_rows[k]!).length = 161 - 2 * k
  | 0, _ => lvF_len_0
  | 1, _ => lvF_len_1
  | 2, _ => lvF_len_2
  | 3, _ => lvF_len_3
  | 4, _ => lvF_len_4
  | 5, _ => lvF_len_5
  | 6, _ => lvF_len_6
  | 7, _ => lvF_len_7
  | 8, _ => lvF_len_8
  | 9, _ => lvF_len_9
  | 10, _ => lvF_len_10
  | 11, _ => lvF_len_11
  | 12, _ => lvF_len_12
  | 13, _ => lvF_len_13
  | 14, _ => lvF_len_14
  | 15, _ => lvF_len_15
  | 16, _ => lvF_len_16
  | 17, _ => lvF_len_17
  | 18, _ => lvF_len_18
  | 19, _ => lvF_len_19
  | 20, _ => lvF_len_20
  | 21, _ => lvF_len_21
  | 22, _ => lvF_len_22
  | 23, _ => lvF_len_23
  | 24, _ => lvF_len_24
  | 25, _ => lvF_len_25
  | 26, _ => lvF_len_26
  | 27, _ => lvF_len_27
  | 28, _ => lvF_len_28
  | 29, _ => lvF_len_29
  | 30, _ => lvF_len_30
  | 31, _ => lvF_len_31
  | 32, _ => lvF_len_32
  | 33, _ => lvF_len_33
  | 34, _ => lvF_len_34
  | 35, _ => lvF_len_35
  | 36, _ => lvF_len_36
  | 37, _ => lvF_len_37
  | 38, _ => lvF_len_38
  | 39, _ => lvF_len_39
  | 40, _ => lvF_len_40
  | 41, _ => lvF_len_41
  | 42, _ => lvF_len_42
  | 43, _ => lvF_len_43
  | 44, _ => lvF_len_44
  | 45, _ => lvF_len_45
  | 46, _ => lvF_len_46
  | 47, _ => lvF_len_47
  | 48, _ => lvF_len_48
  | 49, _ => lvF_len_49
  | 50, _ => lvF_len_50
  | 51, _ => lvF_len_51
  | 52, _ => lvF_len_52
  | 53, _ => lvF_len_53
  | 54, _ => lvF_len_54
  | 55, _ => lvF_len_55
  | 56, _ => lvF_len_56
  | 57, _ => lvF_len_57
  | 58, _ => lvF_len_58
  | 59, _ => lvF_len_59
  | 60, _ => lvF_len_60
  | 61, _ => lvF_len_61
  | 62, _ => lvF_len_62
  | 63, _ => lvF_len_63
  | 64, _ => lvF_len_64
  | 65, _ => lvF_len_65
  | 66, _ => lvF_len_66
  | 67, _ => lvF_len_67
  | 68, _ => lvF_len_68
  | 69, _ => lvF_len_69
  | 70, _ => lvF_len_70
  | 71, _ => lvF_len_71
  | 72, _ => lvF_len_72
  | 73, _ => lvF_len_73
  | 74, _ => lvF_len_74
  | 75, _ => lvF_len_75
  | 76, _ => lvF_len_76
  | 77, _ => lvF_len_77
  | 78, _ => lvF_len_78
  | 79, _ => lvF_len_79
  | 80, _ => lvF_len_80
  | _ + 81, h => by omega

theorem lvG_row_len : ∀ k, k < 81 → (lvG_rows[k]!).length = 161 - 2 * k
  | 0, _ => lvG_len_0
  | 1, _ => lvG_len_1
  | 2, _ => lvG_len_2
  | 3, _ => lvG_len_3
  | 4, _ => lvG_len_4
  | 5, _ => lvG_len_5
  | 6, _ => lvG_len_6
  | 7, _ => lvG_len_7
  | 8, _ => lvG_len_8
  | 9, _ => lvG_len_9
  | 10, _ => lvG_len_10
  | 11, _ => lvG_len_11
  | 12, _ => lvG_len_12
  | 13, _ => lvG_len_13
  | 14, _ => lvG_len_14
  | 15, _ => lvG_len_15
  | 16, _ => lvG_len_16
  | 17, _ => lvG_len_17
  | 18, _ => lvG_len_18
  | 19, _ => lvG_len_19
  | 20, _ => lvG_len_20
  | 21, _ => lvG_len_21
  | 22, _ => lvG_len_22
  | 23, _ => lvG_len_23
  | 24, _ => lvG_len_24
  | 25, _ => lvG_len_25
  | 26, _ => lvG_len_26
  | 27, _ => lvG_len_27
  | 28, _ => lvG_len_28
  | 29, _ => lvG_len_29
  | 30, _ => lvG_len_30
  | 31, _ => lvG_len_31
  | 32, _ => lvG_len_32
  | 33, _ => lvG_len_33
  | 34, _ => lvG_len_34
  | 35, _ => lvG_len_35
  | 36, _ => lvG_len_36
  | 37, _ => lvG_len_37
  | 38, _ => lvG_len_38
  | 39, _ => lvG_len_39
  | 40, _ => lvG_len_40
  | 41, _ => lvG_len_41
  | 42, _ => lvG_len_42
  | 43, _ => lvG_len_43
  | 44, _ => lvG_len_44
  | 45, _ => lvG_len_45
  | 46, _ => lvG_len_46
  | 47, _ => lvG_len_47
  | 48, _ => lvG_len_48
  | 49, _ => lvG_len_49
  | 50, _ => lvG_len_50
  | 51, _ => lvG_len_51
  | 52, _ => lvG_len_52
  | 53, _ => lvG_len_53
  | 54, _ => lvG_len_54
  | 55, _ => lvG_len_55
  | 56, _ => lvG_len_56
  | 57, _ => lvG_len_57
  | 58, _ => lvG_len_58
  | 59, _ => lvG_len_59
  | 60, _ => lvG_len_60
  | 61, _ => lvG_len_61
  | 62, _ => lvG_len_62
  | 63, _ => lvG_len_63
  | 64, _ => lvG_len_64
  | 65, _ => lvG_len_65
  | 66, _ => lvG_len_66
  | 67, _ => lvG_len_67
  | 68, _ => lvG_len_68
  | 69, _ => lvG_len_69
  | 70, _ => lvG_len_70
  | 71, _ => lvG_len_71
  | 72, _ => lvG_len_72
  | 73, _ => lvG_len_73
  | 74, _ => lvG_len_74
  | 75, _ => lvG_len_75
  | 76, _ => lvG_len_76
  | 77, _ => lvG_len_77
  | 78, _ => lvG_len_78
  | 79, _ => lvG_len_79
  | 80, _ => lvG_len_80
  | _ + 81, h => by omega

theorem fixedF_arr_size : fixedF_arr.size = 6561 :=
  flatten_toArray_size_6561 fixedF_rows fixedF_rows_len fixedF_row_len

theorem fixedG_arr_size : fixedG_arr.size = 6561 :=
  flatten_toArray_size_6561 fixedG_rows fixedG_rows_len fixedG_row_len

theorem lvF_arr_size : lvF_arr.size = 6561 :=
  flatten_toArray_size_6561 lvF_rows lvF_rows_len lvF_row_len

theorem lvG_arr_size : lvG_arr.size = 6561 :=
  flatten_toArray_size_6561 lvG_rows lvG_rows_len lvG_row_len

theorem fixedF_arr_node (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    fixedF_arr[b * (162 - b) + d]! = (fixedF_rows[b]!)[d]! := by
  rw [fixedF_arr]
  exact flatten_toArray_getElem!_node fixedF_rows fixedF_rows_len fixedF_row_len b d hb hd

theorem fixedG_arr_node (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    fixedG_arr[b * (162 - b) + d]! = (fixedG_rows[b]!)[d]! := by
  rw [fixedG_arr]
  exact flatten_toArray_getElem!_node fixedG_rows fixedG_rows_len fixedG_row_len b d hb hd

theorem lvF_arr_node (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    lvF_arr[b * (162 - b) + d]! = (lvF_rows[b]!)[d]! := by
  rw [lvF_arr]
  exact flatten_toArray_getElem!_node lvF_rows lvF_rows_len lvF_row_len b d hb hd

theorem lvG_arr_node (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    lvG_arr[b * (162 - b) + d]! = (lvG_rows[b]!)[d]! := by
  rw [lvG_arr]
  exact flatten_toArray_getElem!_node lvG_rows lvG_rows_len lvG_row_len b d hb hd

theorem fixedF_arr_zero : fixedF_arr[0]! = 9994154 := by
  have h := fixedF_arr_node 0 0 (by omega) (by omega)
  have h0 : (fixedF_rows[0]!) = fixedF_r0 := by simp [fixedF_rows, List.getElem!_eq_getElem?_getD]
  rw [Nat.zero_mul, Nat.zero_add, h0, fixedF_r0_head] at h
  exact h

theorem lvF_arr_zero : lvF_arr[0]! = 15056747 := by
  have h := lvF_arr_node 0 0 (by omega) (by omega)
  have h0 : (lvF_rows[0]!) = lvF_r0 := by simp [lvF_rows, List.getElem!_eq_getElem?_getD]
  rw [Nat.zero_mul, Nat.zero_add, h0, lvF_r0_head] at h
  exact h

attribute [irreducible] fixedF_arr fixedG_arr lvF_arr lvG_arr

theorem fixed_all_rows_ok : ∀ b, b < 80 →
    checkFixedRow (fixedF_rows[b]!) (fixedF_rows[b + 1]!) (fixedG_rows[b]!) (fixedG_rows[b + 1]!) = true
  | 0, _ => fixed_row_ok_0
  | 1, _ => fixed_row_ok_1
  | 2, _ => fixed_row_ok_2
  | 3, _ => fixed_row_ok_3
  | 4, _ => fixed_row_ok_4
  | 5, _ => fixed_row_ok_5
  | 6, _ => fixed_row_ok_6
  | 7, _ => fixed_row_ok_7
  | 8, _ => fixed_row_ok_8
  | 9, _ => fixed_row_ok_9
  | 10, _ => fixed_row_ok_10
  | 11, _ => fixed_row_ok_11
  | 12, _ => fixed_row_ok_12
  | 13, _ => fixed_row_ok_13
  | 14, _ => fixed_row_ok_14
  | 15, _ => fixed_row_ok_15
  | 16, _ => fixed_row_ok_16
  | 17, _ => fixed_row_ok_17
  | 18, _ => fixed_row_ok_18
  | 19, _ => fixed_row_ok_19
  | 20, _ => fixed_row_ok_20
  | 21, _ => fixed_row_ok_21
  | 22, _ => fixed_row_ok_22
  | 23, _ => fixed_row_ok_23
  | 24, _ => fixed_row_ok_24
  | 25, _ => fixed_row_ok_25
  | 26, _ => fixed_row_ok_26
  | 27, _ => fixed_row_ok_27
  | 28, _ => fixed_row_ok_28
  | 29, _ => fixed_row_ok_29
  | 30, _ => fixed_row_ok_30
  | 31, _ => fixed_row_ok_31
  | 32, _ => fixed_row_ok_32
  | 33, _ => fixed_row_ok_33
  | 34, _ => fixed_row_ok_34
  | 35, _ => fixed_row_ok_35
  | 36, _ => fixed_row_ok_36
  | 37, _ => fixed_row_ok_37
  | 38, _ => fixed_row_ok_38
  | 39, _ => fixed_row_ok_39
  | 40, _ => fixed_row_ok_40
  | 41, _ => fixed_row_ok_41
  | 42, _ => fixed_row_ok_42
  | 43, _ => fixed_row_ok_43
  | 44, _ => fixed_row_ok_44
  | 45, _ => fixed_row_ok_45
  | 46, _ => fixed_row_ok_46
  | 47, _ => fixed_row_ok_47
  | 48, _ => fixed_row_ok_48
  | 49, _ => fixed_row_ok_49
  | 50, _ => fixed_row_ok_50
  | 51, _ => fixed_row_ok_51
  | 52, _ => fixed_row_ok_52
  | 53, _ => fixed_row_ok_53
  | 54, _ => fixed_row_ok_54
  | 55, _ => fixed_row_ok_55
  | 56, _ => fixed_row_ok_56
  | 57, _ => fixed_row_ok_57
  | 58, _ => fixed_row_ok_58
  | 59, _ => fixed_row_ok_59
  | 60, _ => fixed_row_ok_60
  | 61, _ => fixed_row_ok_61
  | 62, _ => fixed_row_ok_62
  | 63, _ => fixed_row_ok_63
  | 64, _ => fixed_row_ok_64
  | 65, _ => fixed_row_ok_65
  | 66, _ => fixed_row_ok_66
  | 67, _ => fixed_row_ok_67
  | 68, _ => fixed_row_ok_68
  | 69, _ => fixed_row_ok_69
  | 70, _ => fixed_row_ok_70
  | 71, _ => fixed_row_ok_71
  | 72, _ => fixed_row_ok_72
  | 73, _ => fixed_row_ok_73
  | 74, _ => fixed_row_ok_74
  | 75, _ => fixed_row_ok_75
  | 76, _ => fixed_row_ok_76
  | 77, _ => fixed_row_ok_77
  | 78, _ => fixed_row_ok_78
  | 79, _ => fixed_row_ok_79
  | _ + 80, h => by omega

theorem fixed_all_nodes_ok : ∀ b, b < 81 →
    checkFixedNodes (fixedF_rows[b]!) (fixedG_rows[b]!) = true
  | 0, _ => fixed_nodes_ok_0
  | 1, _ => fixed_nodes_ok_1
  | 2, _ => fixed_nodes_ok_2
  | 3, _ => fixed_nodes_ok_3
  | 4, _ => fixed_nodes_ok_4
  | 5, _ => fixed_nodes_ok_5
  | 6, _ => fixed_nodes_ok_6
  | 7, _ => fixed_nodes_ok_7
  | 8, _ => fixed_nodes_ok_8
  | 9, _ => fixed_nodes_ok_9
  | 10, _ => fixed_nodes_ok_10
  | 11, _ => fixed_nodes_ok_11
  | 12, _ => fixed_nodes_ok_12
  | 13, _ => fixed_nodes_ok_13
  | 14, _ => fixed_nodes_ok_14
  | 15, _ => fixed_nodes_ok_15
  | 16, _ => fixed_nodes_ok_16
  | 17, _ => fixed_nodes_ok_17
  | 18, _ => fixed_nodes_ok_18
  | 19, _ => fixed_nodes_ok_19
  | 20, _ => fixed_nodes_ok_20
  | 21, _ => fixed_nodes_ok_21
  | 22, _ => fixed_nodes_ok_22
  | 23, _ => fixed_nodes_ok_23
  | 24, _ => fixed_nodes_ok_24
  | 25, _ => fixed_nodes_ok_25
  | 26, _ => fixed_nodes_ok_26
  | 27, _ => fixed_nodes_ok_27
  | 28, _ => fixed_nodes_ok_28
  | 29, _ => fixed_nodes_ok_29
  | 30, _ => fixed_nodes_ok_30
  | 31, _ => fixed_nodes_ok_31
  | 32, _ => fixed_nodes_ok_32
  | 33, _ => fixed_nodes_ok_33
  | 34, _ => fixed_nodes_ok_34
  | 35, _ => fixed_nodes_ok_35
  | 36, _ => fixed_nodes_ok_36
  | 37, _ => fixed_nodes_ok_37
  | 38, _ => fixed_nodes_ok_38
  | 39, _ => fixed_nodes_ok_39
  | 40, _ => fixed_nodes_ok_40
  | 41, _ => fixed_nodes_ok_41
  | 42, _ => fixed_nodes_ok_42
  | 43, _ => fixed_nodes_ok_43
  | 44, _ => fixed_nodes_ok_44
  | 45, _ => fixed_nodes_ok_45
  | 46, _ => fixed_nodes_ok_46
  | 47, _ => fixed_nodes_ok_47
  | 48, _ => fixed_nodes_ok_48
  | 49, _ => fixed_nodes_ok_49
  | 50, _ => fixed_nodes_ok_50
  | 51, _ => fixed_nodes_ok_51
  | 52, _ => fixed_nodes_ok_52
  | 53, _ => fixed_nodes_ok_53
  | 54, _ => fixed_nodes_ok_54
  | 55, _ => fixed_nodes_ok_55
  | 56, _ => fixed_nodes_ok_56
  | 57, _ => fixed_nodes_ok_57
  | 58, _ => fixed_nodes_ok_58
  | 59, _ => fixed_nodes_ok_59
  | 60, _ => fixed_nodes_ok_60
  | 61, _ => fixed_nodes_ok_61
  | 62, _ => fixed_nodes_ok_62
  | 63, _ => fixed_nodes_ok_63
  | 64, _ => fixed_nodes_ok_64
  | 65, _ => fixed_nodes_ok_65
  | 66, _ => fixed_nodes_ok_66
  | 67, _ => fixed_nodes_ok_67
  | 68, _ => fixed_nodes_ok_68
  | 69, _ => fixed_nodes_ok_69
  | 70, _ => fixed_nodes_ok_70
  | 71, _ => fixed_nodes_ok_71
  | 72, _ => fixed_nodes_ok_72
  | 73, _ => fixed_nodes_ok_73
  | 74, _ => fixed_nodes_ok_74
  | 75, _ => fixed_nodes_ok_75
  | 76, _ => fixed_nodes_ok_76
  | 77, _ => fixed_nodes_ok_77
  | 78, _ => fixed_nodes_ok_78
  | 79, _ => fixed_nodes_ok_79
  | 80, _ => fixed_nodes_ok_80
  | _ + 81, h => by omega

theorem lv_all_rows_ok : ∀ b, b < 80 →
    checkLVRow (lvF_rows[b]!) (lvF_rows[b + 1]!) (lvG_rows[b]!) (lvG_rows[b + 1]!) = true
  | 0, _ => lv_row_ok_0
  | 1, _ => lv_row_ok_1
  | 2, _ => lv_row_ok_2
  | 3, _ => lv_row_ok_3
  | 4, _ => lv_row_ok_4
  | 5, _ => lv_row_ok_5
  | 6, _ => lv_row_ok_6
  | 7, _ => lv_row_ok_7
  | 8, _ => lv_row_ok_8
  | 9, _ => lv_row_ok_9
  | 10, _ => lv_row_ok_10
  | 11, _ => lv_row_ok_11
  | 12, _ => lv_row_ok_12
  | 13, _ => lv_row_ok_13
  | 14, _ => lv_row_ok_14
  | 15, _ => lv_row_ok_15
  | 16, _ => lv_row_ok_16
  | 17, _ => lv_row_ok_17
  | 18, _ => lv_row_ok_18
  | 19, _ => lv_row_ok_19
  | 20, _ => lv_row_ok_20
  | 21, _ => lv_row_ok_21
  | 22, _ => lv_row_ok_22
  | 23, _ => lv_row_ok_23
  | 24, _ => lv_row_ok_24
  | 25, _ => lv_row_ok_25
  | 26, _ => lv_row_ok_26
  | 27, _ => lv_row_ok_27
  | 28, _ => lv_row_ok_28
  | 29, _ => lv_row_ok_29
  | 30, _ => lv_row_ok_30
  | 31, _ => lv_row_ok_31
  | 32, _ => lv_row_ok_32
  | 33, _ => lv_row_ok_33
  | 34, _ => lv_row_ok_34
  | 35, _ => lv_row_ok_35
  | 36, _ => lv_row_ok_36
  | 37, _ => lv_row_ok_37
  | 38, _ => lv_row_ok_38
  | 39, _ => lv_row_ok_39
  | 40, _ => lv_row_ok_40
  | 41, _ => lv_row_ok_41
  | 42, _ => lv_row_ok_42
  | 43, _ => lv_row_ok_43
  | 44, _ => lv_row_ok_44
  | 45, _ => lv_row_ok_45
  | 46, _ => lv_row_ok_46
  | 47, _ => lv_row_ok_47
  | 48, _ => lv_row_ok_48
  | 49, _ => lv_row_ok_49
  | 50, _ => lv_row_ok_50
  | 51, _ => lv_row_ok_51
  | 52, _ => lv_row_ok_52
  | 53, _ => lv_row_ok_53
  | 54, _ => lv_row_ok_54
  | 55, _ => lv_row_ok_55
  | 56, _ => lv_row_ok_56
  | 57, _ => lv_row_ok_57
  | 58, _ => lv_row_ok_58
  | 59, _ => lv_row_ok_59
  | 60, _ => lv_row_ok_60
  | 61, _ => lv_row_ok_61
  | 62, _ => lv_row_ok_62
  | 63, _ => lv_row_ok_63
  | 64, _ => lv_row_ok_64
  | 65, _ => lv_row_ok_65
  | 66, _ => lv_row_ok_66
  | 67, _ => lv_row_ok_67
  | 68, _ => lv_row_ok_68
  | 69, _ => lv_row_ok_69
  | 70, _ => lv_row_ok_70
  | 71, _ => lv_row_ok_71
  | 72, _ => lv_row_ok_72
  | 73, _ => lv_row_ok_73
  | 74, _ => lv_row_ok_74
  | 75, _ => lv_row_ok_75
  | 76, _ => lv_row_ok_76
  | 77, _ => lv_row_ok_77
  | 78, _ => lv_row_ok_78
  | 79, _ => lv_row_ok_79
  | _ + 80, h => by omega

theorem lv_all_nodes_ok : ∀ b, b < 81 →
    checkLVNodes (lvF_rows[b]!) (lvG_rows[b]!) = true
  | 0, _ => lv_nodes_ok_0
  | 1, _ => lv_nodes_ok_1
  | 2, _ => lv_nodes_ok_2
  | 3, _ => lv_nodes_ok_3
  | 4, _ => lv_nodes_ok_4
  | 5, _ => lv_nodes_ok_5
  | 6, _ => lv_nodes_ok_6
  | 7, _ => lv_nodes_ok_7
  | 8, _ => lv_nodes_ok_8
  | 9, _ => lv_nodes_ok_9
  | 10, _ => lv_nodes_ok_10
  | 11, _ => lv_nodes_ok_11
  | 12, _ => lv_nodes_ok_12
  | 13, _ => lv_nodes_ok_13
  | 14, _ => lv_nodes_ok_14
  | 15, _ => lv_nodes_ok_15
  | 16, _ => lv_nodes_ok_16
  | 17, _ => lv_nodes_ok_17
  | 18, _ => lv_nodes_ok_18
  | 19, _ => lv_nodes_ok_19
  | 20, _ => lv_nodes_ok_20
  | 21, _ => lv_nodes_ok_21
  | 22, _ => lv_nodes_ok_22
  | 23, _ => lv_nodes_ok_23
  | 24, _ => lv_nodes_ok_24
  | 25, _ => lv_nodes_ok_25
  | 26, _ => lv_nodes_ok_26
  | 27, _ => lv_nodes_ok_27
  | 28, _ => lv_nodes_ok_28
  | 29, _ => lv_nodes_ok_29
  | 30, _ => lv_nodes_ok_30
  | 31, _ => lv_nodes_ok_31
  | 32, _ => lv_nodes_ok_32
  | 33, _ => lv_nodes_ok_33
  | 34, _ => lv_nodes_ok_34
  | 35, _ => lv_nodes_ok_35
  | 36, _ => lv_nodes_ok_36
  | 37, _ => lv_nodes_ok_37
  | 38, _ => lv_nodes_ok_38
  | 39, _ => lv_nodes_ok_39
  | 40, _ => lv_nodes_ok_40
  | 41, _ => lv_nodes_ok_41
  | 42, _ => lv_nodes_ok_42
  | 43, _ => lv_nodes_ok_43
  | 44, _ => lv_nodes_ok_44
  | 45, _ => lv_nodes_ok_45
  | 46, _ => lv_nodes_ok_46
  | 47, _ => lv_nodes_ok_47
  | 48, _ => lv_nodes_ok_48
  | 49, _ => lv_nodes_ok_49
  | 50, _ => lv_nodes_ok_50
  | 51, _ => lv_nodes_ok_51
  | 52, _ => lv_nodes_ok_52
  | 53, _ => lv_nodes_ok_53
  | 54, _ => lv_nodes_ok_54
  | 55, _ => lv_nodes_ok_55
  | 56, _ => lv_nodes_ok_56
  | 57, _ => lv_nodes_ok_57
  | 58, _ => lv_nodes_ok_58
  | 59, _ => lv_nodes_ok_59
  | 60, _ => lv_nodes_ok_60
  | 61, _ => lv_nodes_ok_61
  | 62, _ => lv_nodes_ok_62
  | 63, _ => lv_nodes_ok_63
  | 64, _ => lv_nodes_ok_64
  | 65, _ => lv_nodes_ok_65
  | 66, _ => lv_nodes_ok_66
  | 67, _ => lv_nodes_ok_67
  | 68, _ => lv_nodes_ok_68
  | 69, _ => lv_nodes_ok_69
  | 70, _ => lv_nodes_ok_70
  | 71, _ => lv_nodes_ok_71
  | 72, _ => lv_nodes_ok_72
  | 73, _ => lv_nodes_ok_73
  | 74, _ => lv_nodes_ok_74
  | 75, _ => lv_nodes_ok_75
  | 76, _ => lv_nodes_ok_76
  | 77, _ => lv_nodes_ok_77
  | 78, _ => lv_nodes_ok_78
  | 79, _ => lv_nodes_ok_79
  | 80, _ => lv_nodes_ok_80
  | _ + 81, h => by omega

end QROMExactConstants.P1WitnessData
