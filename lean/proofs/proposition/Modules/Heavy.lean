import Point
namespace QLatin
open Finset
variable {n : ℕ} {S : Fin (n-3) → BsSquare n}

theorem heavy (hn : 5 ≤ n) (h : bsMutual S) (a : Fin (n-3)) (i j k : Fin n)
    (hik : i ≠ k) : ∃ l, 1 < 4 * W (S a i j) (S a k l) := by
  by_contra! hs
  let f := fun (b : Fin (n-3)) l => W (S b i j) (S b k l)
  let g := fun b l => if b = a then 4 * f b l else f b l
  have row (b) : (∑ l, f b l) = 1 := Wmass ((h.1 b).1 k) (unit (h.1 b) i j)
  have gr (b) : (∑ l, g b l) = if b=a then 4 else 1 := by
    by_cases e : b=a
    · simp only [g,e,ite_true,← mul_sum,row,mul_one]
    · simp only [g,ite_eq_right e,row]
  have col (l) : (∑ b, g b l) ≤ if j=l then 0 else 1 := by
    by_cases e : j=l
    · have z (b) : f b l = 0 := same_line h b i j k l (.inr e) (fun h' => hik h'.1)
      simp [g,z,e]
    rw [ite_eq_right e]
    apply sparse_sum
    · intro b _
      by_cases hb : b=a
      · subst b
        simpa only [g,f,ite_true] using hs l
      · simp only [g,ite_eq_right hb]
        exact Wle ((h.1 b).1 k) (unit (h.1 b) i j) l
    · intro b _ c _ hbc
      have z : f b l * f c l = 0 := exclusive h b c hbc i j k l (fun h' => hik h'.1)
      unfold g
      split_ifs <;> nlinarith
  have q := sum_le_sum (s := univ) (fun l _ => col l)
  rw [sum_comm] at q
  simp_rw [gr] at q
  have left : (∑ b : Fin (n-3), if b = a then (4:ℝ) else 1) = n := by
    have e (b : Fin (n-3)) : (if b=a then (4:ℝ) else 1) = 1+(if b=a then 3 else 0) := by
      split <;> norm_num
    simp only [e,sum_add_distrib]
    simp [Nat.cast_sub (show 3 ≤ n by omega)]
  have right : (∑ l : Fin n, if j=l then (0:ℝ) else 1) = (n:ℝ)-1 := by
    have e (l : Fin n) : (if j=l then (0:ℝ) else 1) = 1-(if j=l then 1 else 0) := by
      split <;> norm_num
    simp only [e,sum_sub_distrib]
    simp
  rw [left,right] at q
  linarith
end QLatin
