import Target

open Matrix

namespace SingleQudit

abbrev Index := Qd 1 7

noncomputable def rho : Matrix Index Index ℂ := tensorPow rho0 1

def coord (x : Index) : ZMod 7 := x 0

def index (i : ZMod 7) : Index := fun _ => i

theorem coord_injective : Function.Injective coord := by
  intro a b hab
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hab

def coordEquiv : Index ≃ ZMod 7 := ⟨coord, index, fun _ => coord_injective rfl, fun _ => rfl⟩

noncomputable def inputProb (i : Index) : ℝ := if coord i = 0 ∨ coord i = 1 then 1 / 2 else 0

noncomputable def outputProb (i : Index) : ℝ :=
  if coord i = 0 ∨ coord i = 4 then 1 / 4 else if coord i = 2 then 1 / 2 else 0

theorem rho_diagonal : rho = Matrix.diagonal (fun a => (inputProb a : ℂ)) := by
  ext a b
  change (∏ i : Fin 1, rho0 (a i) (b i)) = _
  rw [Fin.prod_univ_one]
  by_cases heq : coord a = coord b
  · have h : a = b := coord_injective heq
    subst b
    simp only [rho0, Matrix.diagonal_apply_eq, inputProb, coord]
    split <;> norm_num [*]
  · have h : a ≠ b := fun eq => heq (congrArg coord eq)
    have hoff : a 0 ≠ b 0 := heq
    rw [rho0, Matrix.diagonal_apply_ne _ hoff, Matrix.diagonal_apply_ne _ h]

theorem sum_index {A : Type*} [AddCommMonoid A] (f : Index → A) :
    (∑ i : Index, f i) = ∑ j : ZMod 7, f (index j) :=
  (Fintype.sum_equiv coordEquiv.symm (fun j => f (index j)) f (fun _ => rfl)).symm

theorem rho_purity : purity rho = 1 / 2 := by
  rw [rho_diagonal, purity, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sum_index]
  change (∑ i : ZMod 7, ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ) *
    ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ)).re = _
  have sum_support : (∑ i : ZMod 7, ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ) *
    ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ)) =
      ∑ i ∈ ({0, 1} : Finset (ZMod 7)), ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ) *
        ((if i = 0 ∨ i = 1 then (1 / 2 : ℝ) else 0) : ℂ) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hout
    have h : ¬(i = 0 ∨ i = 1) := by simpa using hout
    simp [h]
  rw [sum_support, Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({1} : Finset _))]
  norm_num

theorem rhs_bound (hR : meanRank rho = 7) (ell : ℝ) (hell : 0 ≤ ell) (hu : ell ≤ 1) :
    rhs58 rho ell (Real.sqrt 2) ≤ Real.log 7 / 2 := by
  rw [rhs58, hR, rho_purity, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [Nat.cast_ofNat]
  have a_pos : 0 < 1 + ell * (5 / 2 : ℝ) := by linarith
  have a_upper : 1 + ell * (5 / 2 : ℝ) ≤ 7 / 2 := by linarith
  have l_upper := Real.log_le_log a_pos a_upper
  rw [Real.log_div (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at l_upper
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have den : 0 < Real.log 7 - Real.log (1 + ell * (5 / 2 : ℝ)) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ den]
  have p := mul_nonneg l7 (show 0 ≤
    Real.log 7 - Real.log (1 + ell * (5 / 2 : ℝ)) - Real.log 2 by linarith)
  nlinarith

theorem different_logs : Real.log 7 / 2 < Real.log (7 / 2) := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)
    (by norm_num : (2 : ℝ) ^ 2 < 7)
  rw [Real.log_pow] at h
  rw [Real.log_div (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num at h
  linarith

end SingleQudit
