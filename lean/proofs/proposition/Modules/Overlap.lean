import Point
namespace QLatin
open Finset
variable {n : ℕ}

noncomputable def both (x y z : BsVector n) := part x y z + part y x z

theorem cross (x y z : BsVector n) :
    2 * ‖gram x z * gram z y‖ ≤ both x y z := by
  have p : ‖gram z y‖ = ‖gram y z‖ := by rw [flip y z,norm_star]
  rw [norm_mul,p,both,part,part]
  unfold W
  by_cases hx : gram x z = 0
  · simp [hx]
  by_cases hy : gram y z = 0
  · simp [hy]
  rw [ite_eq_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)),
    ite_eq_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))]
  nlinarith [sq_nonneg (‖gram x z‖ - ‖gram y z‖)]

theorem row_lower (x y : BsVector n) (b : Fin n → BsVector n) (hb : bsBasis b) :
    2 * ‖gram x y‖ ≤ ∑ j, both x y (b j) := by
  calc
    _ ≤ 2 * ∑ j, ‖gram x (b j) * gram (b j) y‖ := by
      rw [← parse b hb x y]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => cross _ _ _

theorem special (x y : BsVector n) (b : Fin n → BsVector n)
    (j : Fin n) (hx : b j = x) (hu : gram x x = 1) (hne : W x y ≠ 0) :
    1 + W x y ≤ ∑ k, both x y (b k) := by
  have nn (k : Fin n) (_ : k ∈ univ) : 0 ≤ both x y (b k) := by
    unfold both part
    split_ifs <;> exact add_nonneg (by first | exact Wnonneg _ _ | exact le_rfl)
      (by first | exact Wnonneg _ _ | exact le_rfl)
  apply le_trans _ (single_le_sum nn (mem_univ j))
  rw [hx,both,part,part,Wdiag hu,Wsymm x y,ite_eq_right one_ne_zero,ite_eq_right hne,add_comm]

theorem total (A : BsSquare n) (h : bsQuantumLatin A) (i j k l : Fin n) (hik : i ≠ k)
    (hne : W (A i j) (A k l) ≠ 0) :
    let x := A i j
    let y := A k l
    2 * (1 + W x y) + ((n:ℝ)-2)*(2*‖gram x y‖) ≤
      ∑ r, ∑ c, both x y (A r c) := by
  intro x y
  let g := fun r => ∑ c, both x y (A r c)
  have hi : 1 + W x y ≤ g i := special x y (A i) j rfl (unit h i j) hne
  have hk : 1 + W x y ≤ g k := by
    have he := special y x (A k) l rfl (unit h k l) (by rw [Wsymm x y];exact hne)
    simp only [Wsymm x y,both] at he
    exact he.trans_eq (sum_congr rfl fun _ _ => add_comm _ _)
  have bound : (∑ _r ∈ (univ.erase i).erase k, 2*‖gram x y‖) ≤
      ∑ r ∈ (univ.erase i).erase k, g r :=
    sum_le_sum fun r _ => row_lower x y (A r) (h.1 r)
  have hm : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm,mem_univ _⟩
  have h2 : 2 ≤ n := by
    have hp := card_pos.mpr (show (univ.erase i).Nonempty from ⟨k,hm⟩)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hp
    omega
  rw [sum_const,card_erase_of_mem hm,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.sub_sub,Nat.cast_sub h2] at bound
  push_cast at bound
  change _ ≤ ∑ r, g r
  rw [← sum_erase_add _ g (mem_univ i),← sum_erase_add _ g hm]
  linarith
end QLatin
