import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
namespace QLatin

theorem gap (r n : ℝ) (hn : 5 ≤ n) (hr : 0 ≤ r) (hu : r^2 ≤ 1)
    (h : 2*(1+r^2)+(n-2)*(2*r) ≤ 4+2*(n-2)*r^2) :
    r^2 = 1 ∨ 4*r^2 ≤ 1 := by
  by_cases eq : r^2 = 1
  · exact Or.inl eq
  have lt : r < 1 := by nlinarith [lt_of_le_of_ne hu eq]
  have lim : (n-3)*r ≤ 1 := by
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hc)]
  right
  have h2 : 2*r ≤ 1 := by nlinarith
  nlinarith

end QLatin
