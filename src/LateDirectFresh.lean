import Alias29ContactsInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.LateDirect

/-- After the width-specific opening, wider rows have no larger fresh rate. -/
theorem startRate_antitone {u v b : ℕ} (hu : Width u) (hv : Width v)
    (h : u ≤ v) (hb : 2 ≤ b) : startRate v b ≤ startRate u b := by
  by_cases big : 4 < b
  · simp [startRate, num, den, show b ≠ 0 by omega, show ¬ b ≤ 2 by omega,
      show b ≠ 3 by omega, show b ≠ 4 by omega]
  interval_cases b <;> rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl <;> revert h <;> decide +kernel

theorem startRate_le_sixteen {u b : ℕ} (hu : Width u) (hb : 2 ≤ b) :
    startRate u b ≤ startRate 16 b :=
  startRate_antitone (Or.inl rfl) hu (by unfold Width at hu; omega) hb

theorem starts_eq {b : ℕ} (u v : ℕ) (hb : 2 ≤ b) : starts u b = starts v b := by
  simp [starts, show b ≠ 0 by omega, show b ≠ 1 by omega]

end Short2755.Primary.RootGame.Alias29.Reentry.LateDirect
