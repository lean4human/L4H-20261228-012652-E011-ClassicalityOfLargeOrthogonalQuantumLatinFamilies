import Gram
namespace QLatin
open Finset
variable {n : ℕ}

def tensor (x y : BsVector n) (i : Fin n × Fin n) : ℂ := x i.1 * y i.2

theorem tensor_gram (x y u v : BsVector n) :
    gram (tensor x y) (tensor u v) = gram x u * gram y v := by
  unfold gram tensor
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [star_mul]
  ring

def PairOK (A B : BsSquare n) : Prop :=
  ∀ i j k l, gram (A i j) (A k l) * gram (B i j) (B k l) =
    if i = k ∧ j = l then 1 else 0

noncomputable def W (x y : BsVector n) := ‖gram x y‖^2

theorem double_mass {A B : BsSquare n} (hab : PairOK A B)
    (x y : BsVector n) (hx : gram x x = 1) (hy : gram y y = 1) :
    ∑ i, ∑ j, W x (A i j) * W y (B i j) = 1 := by
  let b := fun z : Fin n × Fin n => tensor (A z.1 z.2) (B z.1 z.2)
  have hb : ∀ i j, gram (b i) (b j) = if i = j then 1 else 0 := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [b,tensor_gram,Prod.mk.injEq]
    exact hab i j k l
  have h := mass b hb (tensor x y) (by rw [tensor_gram,hx,hy,mul_one])
  rw [Fintype.sum_prod_type] at h
  simpa only [b,tensor_gram,norm_mul,mul_pow,W] using h

theorem Wnonneg (x y : BsVector n) : 0 ≤ W x y := sq_nonneg _
theorem Wdiag {x : BsVector n} (hx : gram x x = 1) : W x x = 1 := by
  simp [W,hx]
theorem Wsymm (x y : BsVector n) : W y x = W x y := by
  rw [W, W, flip x y, norm_star]

theorem Wmass {b : Fin n → BsVector n} (hb : bsBasis b)
    {x : BsVector n} (hx : gram x x = 1) : ∑ j, W x (b j) = 1 :=
  mass b hb x hx

theorem unit {A : BsSquare n} (h : bsQuantumLatin A) (i j : Fin n) :
    gram (A i j) (A i j) = 1 := by
  change bsGram _ _ = _
  simpa using h.1 i j j

theorem Wle {b : Fin n → BsVector n} (hb : bsBasis b)
    {x : BsVector n} (hx : gram x x = 1) (j : Fin n) : W x (b j) ≤ 1 := by
  exact (single_le_sum (f := fun k => W x (b k)) (fun _ _ => Wnonneg _ _)
    (mem_univ j)).trans_eq (Wmass hb hx)
end QLatin
