import Product
namespace QLatin
open Finset
variable {n : ℕ}

theorem recover (b : Fin n → BsVector n) (hb : bsBasis b)
    (x : BsVector n) (hx : gram x x = 1) (k : Fin n) (hk : W x (b k) = 1) :
    ∃ z : ℂ, star z * z = 1 ∧ ∀ r, x r = z * b k r := by
  have hz (j : Fin n) (hjk : j ≠ k) : gram (b j) x = 0 := by
    have h := Wmass hb hx
    rw [← sum_erase_add _ _ (mem_univ k),hk,add_eq_right] at h
    have u : W x (b j) ≤ 0 := (single_le_sum (f := fun i => W x (b i))
      (fun _ _ => Wnonneg _ _) (mem_erase.mpr ⟨hjk,mem_univ _⟩)).trans_eq h
    have v := le_antisymm u (Wnonneg _ _)
    rw [W,sq_eq_zero_iff,norm_eq_zero] at v
    rw [flip x (b j),v,star_zero]
  refine ⟨gram (b k) x,?_,?_⟩
  · have h := (Wsymm (b k) x).symm.trans hk
    unfold W at h
    have q := Complex.conj_mul' (gram (b k) x)
    rw [← Complex.ofReal_pow,h,Complex.ofReal_one] at q
    exact q
  intro r
  let u := fun j : Fin n => if r = j then (1:ℂ) else 0
  have he (v : BsVector n) : gram u v = v r := by simp [gram,u]
  have p := parse b hb u x
  rw [sum_eq_single_of_mem k (mem_univ _) (fun j _ hne => by rw [hz j hne,mul_zero]),
    he,he,mul_comm] at p
  exact p.symm
end QLatin
