import Overlap
import Budget
import Heavy
import Alignment
import Scalar
namespace QLatin
open Finset
variable {n : ℕ} {S : Fin (n-3) → BsSquare n}

theorem concentration (hn : 5 ≤ n) (h : bsMutual S) (a : Fin (n-3)) (i j k l : Fin n)
    (hik : i ≠ k) (hw : 1 < 4 * W (S a i j) (S a k l)) :
    W (S a i j) (S a k l) = 1 := by
  let x := S a i j
  let y := S a k l
  have he : W x y ≠ 0 := by change 1 < 4 * W x y at hw; linarith
  have lo := total (S a) (h.1 a) i j k l hik he
  dsimp only [both] at lo
  simp only [sum_add_distrib] at lo
  have left := budget h a i j y (unit (h.1 a) k l)
  have right := budget h a k l x (unit (h.1 a) i j)
  rw [Wsymm (S a i j) y] at left
  rw [Nat.cast_sub (show 3 ≤ n by omega)] at left right
  push_cast at left right
  have upper := Wle ((h.1 a).1 k) (unit (h.1 a) i j) l
  refine (gap ‖gram x y‖ n (by exact_mod_cast hn) (norm_nonneg _) upper ?_).resolve_right
    (not_le.mpr hw)
  dsimp only [x,y,W] at *
  linarith

theorem classicality (hn : 5 ≤ n) (h : bsMutual S) (a : Fin (n-3)) :
    bsClassical (S a) := by
  let k : Fin n := ⟨0,by omega⟩
  refine ⟨S a k,(h.1 a).1 k,?_⟩
  intro i j
  by_cases e : i = k
  · subst i
    exact ⟨j,1,by simp,fun _ => (one_mul _).symm⟩
  obtain ⟨l,hl⟩ := heavy hn h a i j k e
  exact ⟨l,recover (S a k) ((h.1 a).1 k) (S a i j) (unit (h.1 a) i j) l
    (concentration hn h a i j k l e hl)⟩

end QLatin
