import Product
namespace QLatin
open Finset
variable {n t : ℕ} {S : Fin t → BsSquare n}

theorem sparse_sum {α : Type} (T : Finset α) (g : α → ℝ)
    (h : ∀ i ∈ T, g i ≤ 1) (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → g i * g j = 0) :
    ∑ i ∈ T, g i ≤ 1 := by
  by_cases he : ∃ i ∈ T, g i ≠ 0
  · obtain ⟨i,hi,hn⟩ := he
    rw [sum_eq_single_of_mem i hi (fun j hj hne => (mul_eq_zero.mp
      (hd j hj i hi hne)).resolve_right hn)]
    exact h i hi
  · have hz : ∀ i ∈ T, g i = 0 := by
      intro i hi
      by_contra hni
      exact he ⟨i,hi,hni⟩
    rw [sum_eq_zero hz]
    exact zero_le_one

theorem exclusive (h : bsMutual S) (a b : Fin t) (hab : a ≠ b)
    (i j k l : Fin n) (he : ¬(i=k ∧ j=l)) :
    W (S a i j) (S a k l) * W (S b i j) (S b k l) = 0 := by
  have eq : gram (S a i j) (S a k l) * gram (S b i j) (S b k l) = 0 :=
    (h.2 a b hab i j k l).trans (ite_eq_right he)
  rw [W,W,← mul_pow,← norm_mul,eq,norm_zero]
  norm_num

theorem same_line (h : bsMutual S) (a : Fin t) (i j k l : Fin n)
    (h₁ : i = k ∨ j = l) (h₂ : ¬(i=k ∧ j=l)) :
    W (S a i j) (S a k l) = 0 := by
  have hz : bsGram (S a i j) (S a k l) = 0 := by
    rcases h₁ with h₁|h₁
    · subst k
      rw [(h.1 a).1 i j l,ite_eq_right (show j ≠ l from fun eq => h₂ ⟨rfl,eq⟩)]
    · subst l
      exact ((h.1 a).2 j i k).trans (ite_eq_right (fun eq => h₂ ⟨eq,rfl⟩))
  change ‖bsGram _ _‖ ^ 2 = 0
  rw [hz,norm_zero]
  norm_num

noncomputable def part (x y z : BsVector n) : ℝ := if W x z = 0 then 0 else W y z

theorem point (h : bsMutual S) (a : Fin t) (i j k l : Fin n) (y : BsVector n) :
    let f := fun b => W (S b i j) (S b k l)
    let v := W y (S a k l)
    part (S a i j) y (S a k l) +
      (∑ b ∈ univ.erase a, v * f b) +
      (if i=k then v else 0) + (if j=l then v else 0) ≤
      v + (if i=k ∧ j=l then ((t:ℝ)+1)*v else 0) := by
  intro f v
  have ha := Wnonneg y (S a k l)
  change 0 ≤ v at ha
  by_cases eq : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := eq
    have hf (b : Fin t) : f b = 1 := Wdiag (unit (h.1 b) i j)
    have ht : 1 ≤ t := by have := a.isLt; omega
    have hp : part (S a i j) y (S a i j) = v := by
      rw [part,Wdiag (unit (h.1 a) i j),ite_eq_right one_ne_zero]
    simp only [hp,hf,mul_one,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ a),
      card_univ,Fintype.card_fin,Nat.cast_sub ht,Nat.cast_one,ite_true,and_self]
    linarith
  rw [ite_eq_right eq]
  by_cases line : i=k ∨ j=l
  · have hf (b : Fin t) : f b = 0 := same_line h b i j k l line eq
    have hp : part (S a i j) y (S a k l) = 0 := ite_eq_left (hf a)
    simp only [hp,hf,mul_zero,sum_const_zero]
    split_ifs <;> first | linarith | tauto
  have hi : i ≠ k := fun e => line (.inl e)
  have hj : j ≠ l := fun e => line (.inr e)
  rw [ite_eq_right hi,ite_eq_right hj,add_zero,add_zero,add_zero]
  by_cases hz : f a = 0
  · have hp : part (S a i j) y (S a k l) = 0 := ite_eq_left hz
    rw [hp,zero_add,← mul_sum]
    apply mul_le_of_le_one_right ha
    exact sparse_sum _ f (fun b _ => Wle ((h.1 b).1 k) (unit (h.1 b) i j) l)
      (fun b _ c _ hbc => exclusive h b c hbc i j k l eq)
  · have hp : part (S a i j) y (S a k l) = v := ite_eq_right hz
    have hf (b) (hb : b ∈ univ.erase a) : v * f b = 0 := by
      have he : f b * f a = 0 := exclusive h b a (mem_erase.mp hb).1 i j k l eq
      rw [(mul_eq_zero.mp he).resolve_right hz,mul_zero]
    rw [hp,sum_eq_zero hf,add_zero]
end QLatin
