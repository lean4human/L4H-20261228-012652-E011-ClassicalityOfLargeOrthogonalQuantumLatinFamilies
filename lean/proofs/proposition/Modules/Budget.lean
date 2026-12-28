import Point
namespace QLatin
open Finset
variable {n t : ℕ} {S : Fin t → BsSquare n}

theorem budget (h : bsMutual S) (a : Fin t) (i j : Fin n)
    (y : BsVector n) (hy : gram y y = 1) :
    (∑ k, ∑ l, part (S a i j) y (S a k l)) + ((t:ℝ)-1) + 1 + 1 ≤
      (n:ℝ) + ((t:ℝ)+1) * W y (S a i j) := by
  let v := fun k l => W y (S a k l)
  let f := fun b k l => v k l * W (S b i j) (S b k l)
  have hn : 1 ≤ t := by have := a.isLt; omega
  have aux : (∑ k, ∑ l, ∑ b ∈ univ.erase a, f b k l) = (t:ℝ)-1 := by
    simp_rw [show ∀ k, (∑ l, ∑ b ∈ univ.erase a, f b k l) =
      ∑ b ∈ univ.erase a, ∑ l, f b k l from fun _ => sum_comm]
    rw [sum_comm]
    have e (b) (hb : b ∈ univ.erase a) : (∑ k, ∑ l, f b k l) = 1 :=
      double_mass (A := S a) (B := S b) (h.2 a b (mem_erase.mp hb).1.symm)
        y (S b i j) hy (unit (h.1 b) i j)
    rw [sum_congr rfl e]
    simp [Nat.cast_sub hn]
  have row (k) : (∑ l, v k l) = 1 := Wmass ((h.1 a).1 k) hy
  have col (l) : (∑ k, v k l) = 1 := Wmass ((h.1 a).2 l) hy
  have hr : (∑ k, ∑ l, if i=k then v k l else 0) = 1 := by
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]; exact row i
  have hc : (∑ k, ∑ l, if j=l then v k l else 0) = 1 := by
    simp only [sum_ite_eq, mem_univ, ite_true]; exact col j
  have hv : (∑ k, ∑ l, v k l) = (n:ℝ) := by simp [row]
  have he : (∑ k, ∑ l, if i=k ∧ j=l then ((t:ℝ)+1)*v k l else 0) =
      ((t:ℝ)+1)*v i j := by simp [ite_and]
  have q := sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun l _ =>
    point h a i j k l y
  dsimp only at q
  simp only [sum_add_distrib] at q
  change (∑ k, ∑ l, part (S a i j) y (S a k l)) + (∑ k, ∑ l, ∑ b ∈ univ.erase a, f b k l) +
    (∑ k, ∑ l, if i=k then v k l else 0) + (∑ k, ∑ l, if j=l then v k l else 0) ≤
    (∑ k, ∑ l, v k l) + (∑ k, ∑ l, if i=k ∧ j=l then ((t:ℝ)+1)*v k l else 0) at q
  rw [aux,hr,hc,hv,he] at q
  exact q
end QLatin
