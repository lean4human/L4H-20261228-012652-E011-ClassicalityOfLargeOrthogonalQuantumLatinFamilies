import Target
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Basic

namespace QLatin
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def gram (x y : ι → ℂ) := ∑ i, star (x i) * y i

omit [DecidableEq ι] in
theorem flip (x y : ι → ℂ) : gram y x = star (gram x y) := by
  simp [gram, star_sum, mul_comm]

theorem parse (b : ι → ι → ℂ)
    (hb : ∀ i j, gram (b i) (b j) = if i = j then 1 else 0)
    (x y : ι → ℂ) :
    ∑ i, gram x (b i) * gram (b i) y = gram x y := by
  let M : Matrix ι ι ℂ := Matrix.of (fun i j => b j i)
  have h : M.conjTranspose * M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  have g : M * M.conjTranspose = 1 := mul_eq_one_comm.mp h
  have eq (i j : ι) : ∑ k, b k i * star (b k j) = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply (α := ℂ)]
    exact congrArg (fun T : Matrix ι ι ℂ => T i j) g
  unfold gram
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  calc
    _ = ∑ j, star (x i) * (∑ k, b k i * star (b k j)) * y j := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by simp only [eq]; simp

theorem mass (b : ι → ι → ℂ)
    (hb : ∀ i j, gram (b i) (b j) = if i = j then 1 else 0)
    (x : ι → ℂ) (hx : gram x x = 1) :
    ∑ i, ‖gram x (b i)‖ ^ 2 = 1 := by
  have h := parse b hb x x
  rw [hx] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← h]
  apply sum_congr rfl
  intro i _
  rw [flip x (b i),← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

end QLatin
