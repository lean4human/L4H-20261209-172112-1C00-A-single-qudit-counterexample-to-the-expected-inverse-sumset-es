import Mathlib

open Matrix

-- Computational basis of `n` qudits of dimension `d`, indexed by `(𝔽_d)^n`
-- (note §1: "For $n$ qudits, this map acts coordinatewise").
abbrev Qd (n d : ℕ) := Fin n → ZMod d

-- `ω^k` for `k ∈ 𝔽_d`, `ω = e^{2πi/d}` (note §1); well defined since `ω^d = 1`.
noncomputable def omegaPow (d : ℕ) (k : ZMod d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℕ) : ℂ) / (d : ℂ))

-- Dot product on `(𝔽_d)^n`.
def zdot {n d : ℕ} (p q : Qd n d) : ZMod d := ∑ i, p i * q i

-- Weyl operator `w(p,q) = ω^{-pq/2} Z^p X^q`, `Z|j⟩ = ω^j|j⟩`, `X|j⟩ = |j+1⟩`,
-- division by two = multiplication by `2⁻¹` in `𝔽_d` (note §1), tensored over qudits:
-- `(Z^p X^q)_{a,b} = ω^{p·a} [a = b + q]`.
noncomputable def weyl {n d : ℕ} (x : Qd n d × Qd n d) : Matrix (Qd n d) (Qd n d) ℂ :=
  fun a b => omegaPow d (-(zdot x.1 x.2) * (2 : ZMod d)⁻¹) *
    (if a = b + x.2 then omegaPow d (zdot x.1 a) else 0)

-- Characteristic function `Ξ_ρ(p,q) = Tr(ρ w(-p,-q))` (note §1).
noncomputable def charFun {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ)
    (x : Qd n d × Qd n d) : ℂ :=
  trace (ρ * weyl (-x))

-- Mean state (BGJ Defs. 6–10, note §1): retain exactly the characteristic coefficients
-- of modulus one in the expansion `ρ = d^{-n} ∑_x Ξ_ρ(x) w(x)`.
noncomputable def meanState {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ) :
    Matrix (Qd n d) (Qd n d) ℂ :=
  ((d : ℂ) ^ n)⁻¹ • ∑ x : Qd n d × Qd n d,
    if ‖charFun ρ x‖ = 1 then charFun ρ x • weyl x else 0

-- `U_{s,t}|i,j⟩ = |si+tj, -ti+sj⟩`, coordinatewise (note eq. (1)).
def convU {n d : ℕ} (s t : ZMod d) : Matrix (Qd n d × Qd n d) (Qd n d × Qd n d) ℂ :=
  fun a b => if a.1 = s • b.1 + t • b.2 ∧ a.2 = -(t • b.1) + s • b.2 then 1 else 0

-- Quantum convolution `ρ ⊠_{s,t} σ = Tr_2[U_{s,t}(ρ⊗σ)U_{s,t}^*]` (note eq. (1)).
noncomputable def qconv {n d : ℕ} [NeZero d] (s t : ZMod d)
    (ρ σ : Matrix (Qd n d) (Qd n d) ℂ) : Matrix (Qd n d) (Qd n d) ℂ :=
  fun a a' => ∑ b : Qd n d,
    ((convU s t * kroneckerMap (· * ·) ρ σ * (convU s t)ᴴ :
      Matrix (Qd n d × Qd n d) (Qd n d × Qd n d) ℂ) (a, b) (a', b))

-- von Neumann entropy `S(ρ) = -Tr ρ log ρ`, natural log, `0 log 0 = 0` (note §1),
-- computed from the eigenvalues of the Hermitian matrix `ρ`.
noncomputable def vnEntropy {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

-- Relative entropy `D(ρ‖σ) = Tr ρ(log ρ - log σ)` if `supp ρ ⊆ supp σ`
-- (equivalently `ker σ ⊆ ker ρ` for Hermitian matrices), `+∞` otherwise (note §1).
open Classical in
noncomputable def relEntropy {m : Type*} [Fintype m] [DecidableEq m]
    (ρ σ : Matrix m m ℂ) : EReal :=
  if h : ρ.IsHermitian ∧ σ.IsHermitian ∧ (∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) then
    (((trace (ρ * (h.1.cfc Real.log - h.2.1.cfc Real.log))).re : ℝ) : EReal)
  else ⊤

-- `R(ρ) = rank M(ρ)` (note §1).
noncomputable def meanRank {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ) : ℕ :=
  (meanState ρ).rank

-- `Tr ρ²` (real for Hermitian `ρ`).
noncomputable def purity {m : Type*} [Fintype m] (ρ : Matrix m m ℂ) : ℝ :=
  (trace (ρ * ρ)).re

-- `MG(ρ) = 1 - max_{0<|Ξ_ρ(x)|<1} |Ξ_ρ(x)|`, with `MG = 0` if that set is empty (note §1).
open Classical in
noncomputable def magicGap {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ) : ℝ :=
  if ∃ x, 0 < ‖charFun ρ x‖ ∧ ‖charFun ρ x‖ < 1 then
    1 - sSup {r : ℝ | ∃ x, 0 < ‖charFun ρ x‖ ∧ ‖charFun ρ x‖ < 1 ∧ r = ‖charFun ρ x‖}
  else 0

-- `λ = (1 - MG(ρ))^2` (note §1).
noncomputable def bgjLambda {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ) : ℝ :=
  (1 - magicGap ρ) ^ 2

-- quantum doubling `δ_q[ρ] = exp(S(ρ⊠ρ) - S(ρ))` (note §1).
noncomputable def doubling {n d : ℕ} [NeZero d] (s t : ZMod d)
    (ρ : Matrix (Qd n d) (Qd n d) ℂ) : ℝ :=
  Real.exp (vnEntropy (qconv s t ρ ρ) - vnEntropy ρ)

-- Right-hand side of (BGJ 58), with `λ` replaced by a parameter `ℓ`.
noncomputable def rhs58 {n d : ℕ} [NeZero d] (ρ : Matrix (Qd n d) (Qd n d) ℂ)
    (ℓ C : ℝ) : ℝ :=
  Real.log (meanRank ρ) /
    (Real.log (meanRank ρ) - Real.log (1 + ℓ * ((meanRank ρ : ℝ) * purity ρ - 1))) *
    Real.log C

-- The single-qudit state `ρ = ½(|0⟩⟨0| + |1⟩⟨1|)` on `ℂ^7` (Theorem 1).
noncomputable def rho0 : Matrix (ZMod 7) (ZMod 7) ℂ :=
  diagonal (fun j => if j = 0 ∨ j = 1 then (1 / 2 : ℂ) else 0)

-- Tensor power `ρ^{⊗n}` on `(ℂ^7)^{⊗n} ≅ ℂ^{(𝔽_7)^n}`: `(ρ^{⊗n})_{a,b} = ∏_i ρ_{a_i b_i}`.
-- For `n = 1` this is `ρ` itself on `ℂ^{(𝔽_7)^1} ≅ ℂ^7`.
noncomputable def tensorPow {d : ℕ} (ρ : Matrix (ZMod d) (ZMod d) ℂ) (n : ℕ) :
    Matrix (Qd n d) (Qd n d) ℂ :=
  fun a b => ∏ i, ρ (a i) (b i)

-- Theorem 1: with `d = 7`, `s = t = 2`, the hypothesis `1 < δ_q[ρ] ≤ C` of (BGJ 58)
-- holds at `C = √2` but (BGJ 58) fails; moreover the RHS is `≤ ½ log 7` for every
-- replacement `ℓ ∈ [0,1]` of `λ`, while `D(ρ‖M(ρ)) = log(7/2) > ½ log 7`.
def wishpool_target_prop : Prop :=
  let ρ := tensorPow rho0 1
  1 < doubling (2 : ZMod 7) 2 ρ ∧ doubling (2 : ZMod 7) 2 ρ ≤ Real.sqrt 2 ∧
  ¬ (relEntropy ρ (meanState ρ) ≤ ((rhs58 ρ (bgjLambda ρ) (Real.sqrt 2) : ℝ) : EReal)) ∧
  (∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → rhs58 ρ ℓ (Real.sqrt 2) ≤ Real.log 7 / 2) ∧
  relEntropy ρ (meanState ρ) = ((Real.log (7 / 2) : ℝ) : EReal) ∧
  Real.log 7 / 2 < Real.log (7 / 2)
