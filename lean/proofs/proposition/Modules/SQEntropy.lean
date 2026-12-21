import SQPhase
import SQConvolution

open Matrix

namespace SingleQudit

private theorem hermitian_real_diagonal (values : Index → ℝ) :
    (Matrix.diagonal (fun i => (values i : ℂ))).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  simp [IsSelfAdjoint]

private theorem eigen_multiset {A : Matrix Index Index ℂ} (herm : A.IsHermitian)
    (values : Index → ℝ) (diagA : A = Matrix.diagonal (fun i => (values i : ℂ))) :
    Finset.univ.val.map herm.eigenvalues = Finset.univ.val.map values := by
  have h := herm.roots_charpoly_eq_eigenvalues
  have diagonalRoots :
      (Matrix.diagonal (fun i => (values i : ℂ))).charpoly.roots =
        Finset.univ.val.map (fun i => (values i : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hDiagRoots : A.charpoly.roots = _ := (congrArg (fun M : Matrix Index Index ℂ => M.charpoly.roots) diagA).trans diagonalRoots
  have realParts := congrArg (Multiset.map Complex.re) (h.symm.trans hDiagRoots)
  simpa [Multiset.map_map, Function.comp_def] using realParts

private theorem entropy_diagonal {A : Matrix Index Index ℂ} (values : Index → ℝ)
    (diagA : A = Matrix.diagonal (fun i => (values i : ℂ))) :
    vnEntropy A = ∑ i, Real.negMulLog (values i) := by
  have h : A.IsHermitian := diagA ▸ hermitian_real_diagonal values
  unfold vnEntropy
  rw [dite_eq_left h]
  have emm := eigen_multiset h values diagA
  have h := congrArg (fun s : Multiset ℝ => (s.map Real.negMulLog).sum) emm
  simpa only [Multiset.map_map, Finset.sum, Function.comp_def] using h

private theorem finite_support_sum {B : Type*} [AddCommMonoid B] (s : Finset (ZMod 7))
    (f : ZMod 7 → B) (hf : ∀ i ∉ s, f i = 0) :
    (∑ i : ZMod 7, f i) = ∑ i ∈ s, f i := by
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hf i hi)

private theorem log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  ring

private theorem log_quarter : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), Real.log_one]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  ring

theorem input_entropy : vnEntropy rho = Real.log 2 := by
  rw [entropy_diagonal inputProb rho_diagonal, sum_index]
  rw [finite_support_sum ({0, 1} : Finset (ZMod 7)) _ (by
    intro i hi
    have hout : ¬(i = 0 ∨ i = 1) := by simpa using hi
    simp [inputProb, index, coord, hout])]
  rw [Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({1} : Finset _))]
  norm_num [inputProb, index, coord, Real.negMulLog, log_half]
  ring

theorem output_entropy : vnEntropy (qconv (2 : ZMod 7) 2 rho rho) = 3 * Real.log 2 / 2 := by
  rw [entropy_diagonal outputProb convolution_diagonal, sum_index]
  rw [finite_support_sum ({0, 2, 4} : Finset (ZMod 7)) _ (by
    intro i hi
    have h0 : i ≠ 0 := fun e => hi (by simp [e])
    have h2 : i ≠ 2 := fun e => hi (by simp [e])
    have h4 : i ≠ 4 := fun e => hi (by simp [e])
    simp [outputProb, index, coord, h0, h2, h4])]
  rw [Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({2, 4} : Finset _)),
    Finset.sum_insert (by decide : (2 : ZMod 7) ∉ ({4} : Finset _))]
  norm_num [outputProb, index, coord, Real.negMulLog, log_half, log_quarter,
    show (2 : ZMod 7) ≠ 0 by decide, show (2 : ZMod 7) ≠ 4 by decide]
  ring

theorem doubling_value : doubling (2 : ZMod 7) 2 rho = Real.sqrt 2 := by
  rw [doubling, output_entropy, input_entropy]
  rw [show 3 * Real.log 2 / 2 - Real.log 2 = Real.log 2 / 2 by ring]
  rw [← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.exp_log (by positivity)]

private theorem trace_rho : Matrix.trace rho = 1 := by
  rw [rho_diagonal, Matrix.trace_diagonal, sum_index]
  rw [finite_support_sum ({0, 1} : Finset (ZMod 7)) _ (by
    intro i hi
    have hout : ¬(i = 0 ∨ i = 1) := by simpa using hi
    simp [inputProb, index, coord, hout])]
  rw [Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({1} : Finset _))]
  norm_num [inputProb, index, coord]

private theorem rho_cfc (h : rho.IsHermitian) :
    h.cfc Real.log = ((2 * Real.log (1 / 2) : ℝ) : ℂ) • rho := by
  let coeff : ℂ := ((2 * Real.log (1 / 2) : ℝ) : ℂ)
  have hm := eigen_multiset h inputProb rho_diagonal
  have eig (i : Index) : h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 / 2 := by
    have hmem : h.eigenvalues i ∈ (Finset.univ.val.map h.eigenvalues) :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hm] at hmem
    obtain ⟨j, _, eq⟩ := Multiset.mem_map.mp hmem
    rw [← eq]
    by_cases hJ : coord j = 0 ∨ coord j = 1 <;> simp [inputProb, hJ]
  have calcFn :
      (RCLike.ofReal ∘ Real.log ∘ h.eigenvalues : Index → ℂ) =
        coeff • (RCLike.ofReal ∘ h.eigenvalues : Index → ℂ) := by
    funext i
    rcases eig i with hi | hi
    · simp [hi]
    · change (Real.log (h.eigenvalues i) : ℂ) = coeff * (h.eigenvalues i : ℂ)
      rw [hi]
      simp only [coeff, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      ring
  rw [Matrix.IsHermitian.cfc, calcFn, Matrix.diagonal_smul, map_smul, ← h.spectral_theorem]

private theorem mean_as_diagonal :
    meanState rho = Matrix.diagonal (fun _ : Index => (((1 / 7 : ℝ)) : ℂ)) := by
  rw [mean_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext i
  norm_num

private theorem mean_cfc (h : (meanState rho).IsHermitian) :
    h.cfc Real.log = (Real.log (1 / 7 : ℝ) : ℂ) • (1 : Matrix Index Index ℂ) := by
  have hm := eigen_multiset h (fun _ => (1 / 7 : ℝ)) mean_as_diagonal
  have eig (i : Index) : h.eigenvalues i = 1 / 7 := by
    have hmem : h.eigenvalues i ∈ (Finset.univ.val.map h.eigenvalues) :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hm] at hmem
    obtain ⟨_, _, eq⟩ := Multiset.mem_map.mp hmem
    exact eq.symm
  unfold Matrix.IsHermitian.cfc
  have values :
      (RCLike.ofReal ∘ Real.log ∘ h.eigenvalues : Index → ℂ) =
        (Real.log (1 / 7 : ℝ) : ℂ) • (fun _ => 1) := by
    funext i
    simp [eig i]
  rw [values, Matrix.diagonal_smul, Matrix.diagonal_one, map_smul, map_one]

theorem relative_entropy_value :
    relEntropy rho (meanState rho) = ((Real.log (7 / 2) : ℝ) : EReal) := by
  have hr : rho.IsHermitian := rho_diagonal ▸ hermitian_real_diagonal inputProb
  have hm : (meanState rho).IsHermitian := mean_as_diagonal ▸ hermitian_real_diagonal _
  have support : ∀ v : Index → ℂ, meanState rho *ᵥ v = 0 → rho *ᵥ v = 0 := by
    intro v hv
    rw [mean_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hz : v = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
    simp [hz]
  unfold relEntropy
  rw [dite_eq_left ⟨hr, hm, support⟩, rho_cfc, mean_cfc]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_rho]
  have hpur := rho_purity
  unfold purity at hpur
  simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hpur]
  rw [log_half, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
    Real.log_one, zero_sub, Real.log_div (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  exact congrArg (fun x : ℝ => (x : EReal)) (by ring)

end SingleQudit
