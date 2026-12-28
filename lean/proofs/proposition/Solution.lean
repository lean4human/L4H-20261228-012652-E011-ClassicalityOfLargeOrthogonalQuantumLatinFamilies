import Target
import Conclusion

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn h4 S h a
  have ha := a.isLt
  exact QLatin.classicality (by omega) h a
