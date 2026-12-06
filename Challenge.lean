module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.SumCoeff

@[expose] public section

namespace Erdos490

/-- Two finite sets of natural numbers are product-injective if distinct pairs have distinct
products. -/
def IsProdInj (A B : Finset ℕ) : Prop :=
  ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Admissible product-injective pair of subsets of `{1, ..., N}`. -/
def IsAdm (N : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧ IsProdInj A B

/-- Extremal product `M(N)` cast to `R`, matching the `sSup` in `erdos_490.variants.limit`. -/
noncomputable def maxProd (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
    (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
    x = A.card * B.card}

/-- Normalized extremal product density `g(N) = M(N) * log N / N ^ 2`. -/
noncomputable def normProd (N : ℕ) : ℝ :=
  maxProd N * Real.log N / (N : ℝ) ^ 2

/-- Finite set of prime numbers at most `W`. -/
noncomputable def primesLe (W : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor W + 1)).filter Nat.Prime

open scoped Classical in
/-- Finite set of prime numbers in the half-open interval `(Y, W]`. -/
noncomputable def primesIoc (Y W : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor W + 1)).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ))

/-- Mertens Euler product `P_W = prod_{p <= W} (1 - 1 / p)`. -/
noncomputable def mertensProd (W : ℝ) : ℝ :=
  ∏ p ∈ primesLe W, (1 - 1 / (p : ℝ))

open scoped Classical in
/-- Finite set of `W`-smooth positive integers at most `x`. -/
noncomputable def smoothLe (W x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor x)).filter (fun n => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ W)

/-- Finite set of positive integers at most `X` all of whose prime factors lie in `Q`. -/
noncomputable def semigroupLe (Q : Finset ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor X)).filter (fun n => n.primeFactors ⊆ Q)

/-- Counting function `Phi_Q(X)` of `Q`-generated positive integers in `[1, X]`. -/
noncomputable def semigroupCount (Q : Finset ℕ) (X : ℝ) : ℝ :=
  ((semigroupLe Q X).card : ℝ)

/-- Inverse Euler product `E(Q) = prod_{p in Q} (1 - 1 / p)^(-1)`. -/
noncomputable def eulerFactor (Q : Finset ℕ) : ℝ :=
  ∏ p ∈ Q, (1 - 1 / (p : ℝ))⁻¹

/-- Predicate asserting that `n` is a positive integer whose prime factors all lie in `Q`. -/
def IsInSemigroup (Q : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n.primeFactors ⊆ Q

/-- Prime separation above `W`: no prime `p > W` divides elements of both `A` and `B`. -/
def IsPrimeSep (W : ℝ) (A B : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → W < (p : ℝ) → (∃ a ∈ A, p ∣ a) → ∀ b ∈ B, ¬ p ∣ b

open scoped Classical in
/-- The `W`-smooth part `s_W(n)` of a natural number `n`. -/
noncomputable def smoothPart (W : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ W), p ^ n.factorization p

/-- Quantitative `(Y, K)`-separation of an admissible pair at scale `N`. -/
def IsSepYK (Y : ℝ) (K N : ℕ) (A B : Finset ℕ) : Prop :=
  IsAdm N A B ∧ IsPrimeSep Y A B ∧
    (∀ a ∈ A, smoothPart Y a ≤ K) ∧ (∀ b ∈ B, smoothPart Y b ≤ K)

/-- Telescoping Abel weight `w_m^{(K)}` on `{1, ..., K}`. -/
noncomputable def abelWeight (K m : ℕ) : ℝ :=
  if m < K then 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) else if m = K then 1 / (K : ℝ) else 0

/-- Admissible `(Y, K)`-smooth profile family `(U, V)` indexed by `{1, ..., K}`. -/
def IsSmoothProfile (Y : ℝ) (K : ℕ) (U V : ℕ → Finset ℕ) : Prop :=
  (∀ m ∈ Finset.Icc 1 K, U m ⊆ smoothLe Y m) ∧
    (∀ l ∈ Finset.Icc 1 K, V l ⊆ smoothLe Y l) ∧
    (∀ m ∈ Finset.Icc 1 K, ∀ l ∈ Finset.Icc 1 K, IsProdInj (U m) (V l))

/-- Finite smooth variational constant `L_*(Y, K)`. -/
noncomputable def smoothVarK (Y : ℝ) (K : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ U V : ℕ → Finset ℕ, IsSmoothProfile Y K U V ∧
    x = mertensProd Y * (∑ m ∈ Finset.Icc 1 K, abelWeight K m * (U m).card) *
      (∑ l ∈ Finset.Icc 1 K, abelWeight K l * (V l).card)}

/-- Global smooth variational constant `L_* = sup_{Y >= 2, K >= 1} L_*(Y, K)`. -/
noncomputable def smoothVar : ℝ :=
  sSup {x : ℝ | ∃ Y : ℝ, 2 ≤ Y ∧ ∃ K : ℕ, 1 ≤ K ∧ x = smoothVarK Y K}

/-- First Chebyshev prime-counting function `theta(x) = sum_{p <= x} log p`. -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ primesLe x, Real.log (p : ℝ)

open scoped Classical in
/-- Left-continuous step function on `(z 0, z H]` equal to `val i` on `(z i, z (i + 1)]`. -/
noncomputable def stepFun (H : ℕ) (z val : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range H, if z i < v ∧ v ≤ z (i + 1) then val i else 0

open scoped Classical in
/-- Finite-stage Volterra iterate on `(delta, 1]`. -/
noncomputable def volterraStage : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, _, _ => 0
  | k + 1, δ, ψ, v =>
      if δ < v ∧ v ≤ 1 then
        (ψ v + if v ≤ 2 * δ then 0 else
          ∫ u in Set.Ioc δ (v - δ), ψ u * volterraStage k δ ψ (v - u)) / v
      else 0

/-- Continuous step-Volterra kernel `H_v(psi)` on `(delta, 1]`, vanishing outside `(delta, 1]`. -/
noncomputable def stepVolterra (δ : ℝ) (ψ : ℝ → ℝ) (v : ℝ) : ℝ :=
  volterraStage (Nat.ceil (1 / δ)) δ ψ v

/-- Uniform Szemeredi upper bound `M(N) <= 11000000 * N ^ 2 / log N` for all `N >= 2`. -/
theorem szemeredi_upper_bound (N : ℕ) (hN : 2 ≤ N) :
    maxProd N ≤ 11000000 * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
  sorry

open Filter in
/-- Asymptotic upper bound for Erdos Problem 490, proved as an immediate corollary of
`szemeredi_upper_bound`. -/
theorem erdos_490_upper_bound : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) →
        (A.card * B.card : ℝ) ≤ C * N ^ 2 / Real.log N := by
  sorry

/-- Quantitative uniform prime separation above `Y >= 10000` with negligible loss in normalized
product density. -/
theorem uniform_prime_separation {Y : ℝ} (hY : 10000 ≤ Y) {N : ℕ}
    (hN : max (Nat.ceil (Real.exp 11000)) (Nat.ceil (Real.exp (Y ^ ((1 : ℝ) / 3)))) ≤ N)
    {A B : Finset ℕ} (hAB : IsAdm N A B) :
    ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ IsAdm N A' B' ∧ IsPrimeSep Y A' B' ∧
      ((A.card : ℝ) * (B.card : ℝ) - (A'.card : ℝ) * (B'.card : ℝ)) *
        Real.log (N : ℝ) / (N : ℝ) ^ 2 ≤
        220000000 / (Y ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log Y)) := by
  sorry

/-- Uniform reduction of any admissible pair to a `(Y, K_0)`-separated subpair with normalized
product loss at most `eta`. -/
theorem uniform_sepYK_reduction {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℝ, 10000 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∃ K₀ N₀ : ℕ, 1 ≤ K₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ A B : Finset ℕ, IsAdm N A B → ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ IsSepYK Y K₀ N A' B' ∧
            ((A.card : ℝ) * (B.card : ℝ) - (A'.card : ℝ) * (B'.card : ℝ)) *
              Real.log (N : ℝ) / (N : ℝ) ^ 2 ≤ η := by
  sorry

/-- Monotonicity of the finite smooth variational constant `L_*(Y, K)` in the truncation `K`. -/
theorem smoothVarK_mono_K {Y : ℝ} (_hY : 2 ≤ Y) {K K' : ℕ} (hK : 1 ≤ K) (hle : K ≤ K') :
    smoothVarK Y K ≤ smoothVarK Y K' := by
  sorry

/-- Explicit `{2, 3}`-smooth staircase lower bound `L_*(3, 256) >= 3388505 / 3359232`. -/
theorem smoothVarK_lower_bound_256 : (3388505 : ℝ) / 3359232 ≤ smoothVarK 3 256 := by
  sorry

/-- Explicit `{2, 3}`-smooth staircase lower bound `L_*(3, 2048) >= 81706891 / 80621568`. -/
theorem smoothVarK_lower_bound_2048 : (81706891 : ℝ) / 80621568 ≤ smoothVarK 3 2048 := by
  sorry

open Filter in
/-- The variational supremum `smoothVar` is a lower bound for the limit inferior of the
normalized optimal product-set size `normProd N` as `N` tends to infinity. -/
theorem smoothVar_le_liminf : smoothVar ≤ liminf normProd atTop := by
  sorry

open Filter in
/-- Resolution of the limit variant of Erdos Problem 490: the normalized maximum product
`|A| * |B| * log N / N ^ 2` over subsets `A, B` of `{1, ..., N}` with all pairwise products
`a * b` distinct converges to a finite real limit `L` as `N` tends to infinity. -/
theorem erdos_490.variants.limit : ∃ L : ℝ, Tendsto (fun N : ℕ =>
    (sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
      x = A.card * B.card}) * Real.log N / N ^ 2) atTop (nhds L) := by
  sorry

open Filter in
/-- Explicit quantitative bounds on the Erdos 490 limit constant `L`: `normProd N` tends to `L`,
with `81706891 / 80621568 <= L`, `smoothVar <= L`, and `L <= 11000000`. -/
theorem erdos_490_limit_bounds :
    ∃ L : ℝ, Tendsto normProd atTop (nhds L) ∧
      (81706891 : ℝ) / 80621568 ≤ L ∧ smoothVar ≤ L ∧ L ≤ 11000000 := by
  sorry

end Erdos490

end
