import SQDiagonal

open Matrix

namespace SingleQudit

theorem omega_as_exp (k : ZMod 7) :
    omegaPow 7 k = Complex.exp (((2 * Real.pi * k.val / 7 : ℝ) : ℂ) * Complex.I) := by
  unfold omegaPow
  congr 1
  push_cast
  ring

theorem norm_omega (k : ZMod 7) : ‖omegaPow 7 k‖ = 1 := by
  rw [omega_as_exp, Complex.norm_exp_ofReal_mul_I]

theorem one_omega_iff (k : ZMod 7) : omegaPow 7 k = 1 ↔ k = 0 := by
  constructor
  · rw [omega_as_exp, Complex.exp_eq_one_iff]
    rintro ⟨j, hj⟩
    have h := congrArg Complex.im hj
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, zero_mul,
      add_zero, zero_add] at h
    have hre : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_num [Complex.mul_re]
    rw [hre] at h
    have hmul : (k.val : ℝ) = 7 * (j : ℝ) := by
      apply (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0))
      linear_combination 7 * h
    have hinted : (k.val : ℤ) = 7 * j := by exact_mod_cast hmul
    have bound : k.val < 7 := k.val_lt
    have zero : k.val = 0 := by omega
    exact (ZMod.val_eq_zero k).mp zero
  · rintro rfl
    simp [omegaPow]

private theorem norm_midpoint_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 + z) / 2‖ = 1 ↔ z = 1 := by
  constructor
  · intro hm
    have hnorm : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, hz]
    have hs : Complex.normSq ((1 + z) / 2) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hm, one_pow]
    rw [Complex.normSq_div] at hs
    have hd : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    rw [hd] at hs
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, zero_add] at hnorm hs
    have hr : z.re = 1 := by nlinarith
    have hi : z.im = 0 := by rw [hr] at hnorm; nlinarith
    exact Complex.ext (by simp [hr]) (by simp [hi])
  · rintro rfl
    norm_num

private theorem zdot_single (a b : Index) : zdot a b = coord a * coord b :=
  Fin.sum_univ_one _

theorem char_zero_shift (p : Index) :
    charFun rho (p, 0) = (1 + omegaPow 7 (-coord p)) / 2 := by
  rw [charFun, rho_diagonal, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [sum_index]
  have diagW (j : ZMod 7) :
      weyl (-(p, 0)) (index j) (index j) = omegaPow 7 (-coord p * j) := by
    rw [show -(p, (0 : Index)) = (-p, 0) by simp]
    simp [weyl, zdot_single, coord, index, omegaPow]
  simp_rw [diagW]
  change (∑ j : ZMod 7, ((if j = 0 ∨ j = 1 then (1 / 2 : ℝ) else 0) : ℂ) *
    omegaPow 7 (-coord p * j)) = _
  have restrict :
      (∑ j ∈ ({0, 1} : Finset (ZMod 7)),
        ((if j = 0 ∨ j = 1 then (1 / 2 : ℝ) else 0) : ℂ) * omegaPow 7 (-coord p * j)) =
      ∑ j : ZMod 7, ((if j = 0 ∨ j = 1 then (1 / 2 : ℝ) else 0) : ℂ) *
        omegaPow 7 (-coord p * j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj' : ¬(j = 0 ∨ j = 1) := by simpa using hj
    simp [hj']
  rw [← restrict, Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({1} : Finset _))]
  norm_num
  have onePhase : omegaPow 7 0 = 1 := (one_omega_iff 0).2 rfl
  rw [onePhase]
  ring

theorem char_nonzero_shift (p q : Index) (hq : q ≠ 0) : charFun rho (p, q) = 0 := by
  rw [charFun, rho_diagonal, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i ≠ i + -q := by
    intro h
    apply hq
    rw [← add_zero i] at h
    have eq : (0 : Index) = -q := by
      apply add_left_cancel (a := i)
      simpa only [add_zero, zero_add] using h
    simpa using eq.symm
  change (inputProb i : ℂ) * weyl (-p, -q) i i = 0
  simp [weyl, hi]

theorem char_norm_one (x : Index × Index) : ‖charFun rho x‖ = 1 ↔ x = 0 := by
  rcases x with ⟨p, q⟩
  by_cases hq : q = 0
  · subst q
    rw [char_zero_shift, norm_midpoint_eq_one (norm_omega _), one_omega_iff]
    simp only [neg_eq_zero, Prod.mk_eq_zero, and_true]
    constructor
    · exact fun h => coord_injective h
    · rintro rfl
      rfl
  · simp [char_nonzero_shift p q hq, hq]

theorem mean_diagonal : meanState rho = (1 / 7 : ℂ) • (1 : Matrix Index Index ℂ) := by
  classical
  unfold meanState
  simp_rw [char_norm_one]
  rw [Finset.sum_eq_single (0 : Index × Index)]
  · simp only [pow_one, Nat.cast_ofNat]
    have hzero : charFun rho 0 = 1 := by
      change charFun rho (0, 0) = 1
      rw [char_zero_shift]
      change (1 + omegaPow 7 0) / 2 = 1
      rw [(one_omega_iff 0).2 rfl]
      norm_num
    have wzero : weyl (0 : Index × Index) = (1 : Matrix Index Index ℂ) := by
      ext i j
      change weyl (0, 0) i j = _
      simp [weyl, zdot_single, coord, Matrix.one_apply, (one_omega_iff 0).2 rfl]
    simp [hzero, wzero, one_div]
  · intro x _ h
    simp [h]
  · simp

theorem mean_rank : meanRank rho = 7 := by
  rw [meanRank, mean_diagonal, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 7 : ℂ) ≠ 0)),
    Matrix.rank_one, Fintype.card_congr coordEquiv]
  decide

end SingleQudit
