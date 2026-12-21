import Target
import SQEntropy

open SingleQudit

private theorem lambda_bounds : 0 ≤ bgjLambda rho ∧ bgjLambda rho ≤ 1 := by
  classical
  let values : Set ℝ := {r | ∃ x : Index × Index,
    0 < ‖charFun rho x‖ ∧ ‖charFun rho x‖ < 1 ∧ r = ‖charFun rho x‖}
  by_cases hasValue : ∃ x : Index × Index, 0 < ‖charFun rho x‖ ∧ ‖charFun rho x‖ < 1
  · have nonempty : values.Nonempty := by
      obtain ⟨x, hp, hq⟩ := hasValue
      exact ⟨‖charFun rho x‖, x, hp, hq, rfl⟩
    have upper : ∀ r ∈ values, r ≤ 1 := by
      rintro r ⟨x, _, hx, eq⟩
      exact eq.le.trans hx.le
    have top : sSup values ≤ 1 := csSup_le nonempty upper
    obtain ⟨r, hr⟩ := nonempty
    have r_nonneg : 0 ≤ r := by
      obtain ⟨x, hp, _, eq⟩ := hr
      exact hp.le.trans eq.ge
    have lower : 0 ≤ sSup values := r_nonneg.trans (le_csSup ⟨1, upper⟩ hr)
    have exactValue : bgjLambda rho = (sSup values) ^ 2 := by
      rw [bgjLambda, magicGap, ite_eq_left hasValue]
      change (1 - (1 - sSup values)) ^ 2 = _
      ring
    rw [exactValue]
    constructor
    · exact sq_nonneg _
    · nlinarith [mul_nonneg lower (sub_nonneg.mpr top)]
  · rw [bgjLambda, magicGap, ite_eq_right hasValue]
    norm_num

theorem wishpool_solution : wishpool_target_prop := by
  change 1 < doubling (2 : ZMod 7) 2 rho ∧ doubling (2 : ZMod 7) 2 rho ≤ Real.sqrt 2 ∧
    ¬ (relEntropy rho (meanState rho) ≤ ((rhs58 rho (bgjLambda rho) (Real.sqrt 2) : ℝ) : EReal)) ∧
    (∀ ell : ℝ, 0 ≤ ell → ell ≤ 1 → rhs58 rho ell (Real.sqrt 2) ≤ Real.log 7 / 2) ∧
    relEntropy rho (meanState rho) = ((Real.log (7 / 2) : ℝ) : EReal) ∧
    Real.log 7 / 2 < Real.log (7 / 2)
  rw [doubling_value]
  refine ⟨?_, le_rfl, ?_, rhs_bound mean_rank, relative_entropy_value, different_logs⟩
  · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num)
  · rw [relative_entropy_value, EReal.coe_le_coe_iff]
    exact not_le_of_gt ((rhs_bound mean_rank _ lambda_bounds.1 lambda_bounds.2).trans_lt different_logs)
