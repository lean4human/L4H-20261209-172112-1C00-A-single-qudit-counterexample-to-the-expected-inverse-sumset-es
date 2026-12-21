import SQDiagonal

open Matrix

namespace SingleQudit

private def mix (j : Index × Index) : Index × Index :=
  ((2 : ZMod 7) • j.1 + (2 : ZMod 7) • j.2, -((2 : ZMod 7) • j.1) + (2 : ZMod 7) • j.2)

private theorem conv_entry (a j : Index × Index) :
    convU (2 : ZMod 7) 2 a j = if a = mix j then 1 else 0 := by
  simp [convU, mix, Prod.ext_iff]

private theorem finite_support_weighted_sum {A : Type*} [AddCommMonoid A] (f : ZMod 7 → A)
    (hf : ∀ x, x ≠ 0 → x ≠ 1 → f x = 0) :
    ∑ x : ZMod 7, f x = f 0 + f 1 := by
  calc
    _ = ∑ x ∈ ({0, 1} : Finset (ZMod 7)), f x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx' : ¬(x = 0 ∨ x = 1) := by simpa using hx
      exact hf _ (fun h => hx' (Or.inl h)) (fun h => hx' (Or.inr h))
    _ = _ := by
      rw [Finset.sum_insert (by decide : (0 : ZMod 7) ∉ ({1} : Finset _)), Finset.sum_singleton]

theorem convolution_diagonal :
    qconv (2 : ZMod 7) 2 rho rho = Matrix.diagonal (fun a => (outputProb a : ℂ)) := by
  classical
  have kron :
      (kroneckerMap (· * ·) rho rho : Matrix (Index × Index) (Index × Index) ℂ) =
        Matrix.diagonal (fun j => (inputProb j.1 : ℂ) * (inputProb j.2 : ℂ)) := by
    rw [rho_diagonal, Matrix.kroneckerMap_diagonal_diagonal _ zero_mul mul_zero]
  ext a a'
  unfold qconv
  rw [kron]
  simp only [Matrix.mul_apply (N := (convU (n := 1) (2 : ZMod 7) 2)ᴴ), Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, conv_entry]
  let w (j : Index × Index) : ℂ := (inputProb j.1 : ℂ) * (inputProb j.2 : ℂ)
  change (∑ b : Index, ∑ j : Index × Index,
    ((if (a, b) = mix j then 1 else 0) * w j) *
      star (if (a', b) = mix j then 1 else 0)) = _
  by_cases h : a = a'
  · subst a'
    rw [Matrix.diagonal_apply_eq]
    calc
      _ = ∑ b : Index, ∑ j : Index × Index, if (a, b) = mix j then w j else 0 := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases e : (a, b) = mix j <;> simp [e]
      _ = ∑ j : Index × Index, if a = (mix j).1 then w j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_eq_single (mix j).2]
        · simp [Prod.ext_iff]
        · intro b _ hb
          simp [Prod.ext_iff, hb]
        · simp
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_index]
        simp_rw [sum_index]
        have support (j k : ZMod 7) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
            (if a = (mix (index j, index k)).1 then w (index j, index k) else 0) = 0 := by
          simp [w, inputProb, coord, index, hj0, hj1]
        rw [finite_support_weighted_sum _ (fun j hj0 hj1 =>
          Finset.sum_eq_zero (fun k _ => support j k hj0 hj1))]
        have row (j : ZMod 7) :
            (∑ k : ZMod 7, if a = (mix (index j, index k)).1 then w (index j, index k) else 0) =
              (if a = (mix (index j, index 0)).1 then w (index j, index 0) else 0) +
                (if a = (mix (index j, index 1)).1 then w (index j, index 1) else 0) := by
          apply finite_support_weighted_sum
          intro k hk0 hk1
          simp [w, inputProb, coord, index, hk0, hk1]
        rw [row, row]
        have mixed (j k : ZMod 7) :
            a = (mix (index j, index k)).1 ↔ coord a = 2 * j + 2 * k :=
          ⟨fun ha => by rw [ha]; rfl, fun ha => coord_injective ha⟩
        simp only [mixed]
        have one_mul_half : (inputProb (index 0) : ℂ) = 1 / 2 ∧
            (inputProb (index 1) : ℂ) = 1 / 2 := by norm_num [inputProb, coord, index]
        simp only [w, one_mul_half.1, one_mul_half.2]
        have z₂ : (2 : ZMod 7) * 1 = 2 := by decide
        have z₄ : (2 : ZMod 7) + 2 = 4 := by decide
        simp only [mul_zero, zero_add, add_zero, z₂, z₄, outputProb]
        by_cases h0 : coord a = 0
        · norm_num [h0, show (0 : ZMod 7) ≠ 2 by decide, show (0 : ZMod 7) ≠ 4 by decide]
        by_cases h2 : coord a = 2
        · norm_num [h2, show (2 : ZMod 7) ≠ 0 by decide, show (2 : ZMod 7) ≠ 4 by decide]
        by_cases h4 : coord a = 4
        · norm_num [h4, show (4 : ZMod 7) ≠ 0 by decide, show (4 : ZMod 7) ≠ 2 by decide]
        · simp [h0, h2, h4]
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun j _ => ?_))
    by_cases e : (a, b) = mix j
    · have e' : (a', b) ≠ mix j := by
        intro alt
        exact h (congrArg Prod.fst (e.trans alt.symm))
      simp [e, e']
    · simp [e]

end SingleQudit
