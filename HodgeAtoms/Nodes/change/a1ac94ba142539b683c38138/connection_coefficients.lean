module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import Mathlib.LinearAlgebra.Dual.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth

public noncomputable section

namespace HodgeAtoms.EquivariantConnection

variable (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- Coefficient families of elements of `H_T^*(F)[z][[Q, θ]]`: the coefficient of `Q^d θ^m`, with
the bulk coordinates written to the left of the cohomology class. -/
abbrev Family (D J : Type) : Type := D → (J →₀ ℕ) → BorelLoopCohomologyRing F ℂ

variable {F} {D J : Type} [LinearOrder J] (odd : J → Bool)

/-- The parity of a bulk coordinate. -/
def parity (j : J) : ZMod 2 := if odd j then 1 else 0

/-- The parity of a coordinate is `1` when it is odd and `0` when it is even. -/
theorem parity_apply (j : J) : parity odd j = if odd j then 1 else 0 := by rfl

/-- The sign of sorting the product of two bulk monomials, both written in increasing order. -/
def mergeSign (m n : J →₀ ℕ) : ℤ :=
  bulkKoszulSign (fun j => if odd j then 1 else 0) (m.toMultiset.sort ++ n.toMultiset.sort).get

/-- Multiplication by the polynomial variable commutes with coefficientwise scalar
multiplication: `X * (p • v) = p • (X * v)`. -/
theorem x_mul_smul {S R : Type*} [Semiring S] [Semiring R] [Module S R] (p : S) (v : Polynomial R) :
    (Polynomial.X : Polynomial R) * (p • v) = p • (Polynomial.X * v) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_smul]

section Graded

open scoped Classical in
/-- Left multiplication by the bulk coordinate `θ^j` on a coefficient family valued in an additive
commutative group `V`. -/
def gradedMulCoordinate {V : Type} [AddCommGroup V] (j : J)
    (f : D → (J →₀ ℕ) → V) : D → (J →₀ ℕ) → V := fun d m =>
  if TauCeti.OddSquarefree (parity odd) m ∧ m j ≠ 0 then
    mergeSign odd (Finsupp.single j 1) (m - Finsupp.single j 1) • f d (m - Finsupp.single j 1)
  else 0

/-- The degreewise grading operator `μ` on an `ℕ`-graded `ℂ`-module `⨁ k, M k` of dimension `dim`,
multiplying each homogeneous component of degree `k` by `k/2 - dim/2`. -/
def gradedDegreeOperator {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module ℂ (M k)]
    (dim : ℕ) : DirectSum ℕ M →ₗ[ℂ] DirectSum ℕ M :=
  DirectSum.lmap (R := ℂ) (M := M) (N := M)
    (fun k : ℕ => ((k : ℂ) / 2 - (dim : ℂ) / 2) • LinearMap.id)

/-- The grading operator `μ` on `Polynomial (⨁ k, M k)`, applying `gradedDegreeOperator dim`
coefficientwise in `z`. -/
def gradedGradingOperator {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module ℂ (M k)]
    [DirectSum.GRing M] (dim : ℕ) (p : Polynomial (DirectSum ℕ M)) : Polynomial (DirectSum ℕ M) :=
  p.sum fun n c => Polynomial.monomial n (gradedDegreeOperator dim c)

/-- The grading operator preserves addition of polynomial coefficients. -/
theorem gradedGradingOperator_add {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    [∀ k, Module ℂ (M k)] [DirectSum.GRing M] (dim : ℕ)
    (p q : Polynomial (DirectSum ℕ M)) :
    gradedGradingOperator dim (p + q) =
      gradedGradingOperator dim p + gradedGradingOperator dim q := by
  unfold gradedGradingOperator
  rw [Polynomial.sum_add_index]
  · intro n
    simp
  · intro n a b
    rw [map_add]
    ext m
    by_cases h : n = m <;> simp [h, Polynomial.coeff_monomial, Polynomial.coeff_add]

/-- The grading operator preserves scalar multiplication of polynomial coefficients. -/
theorem gradedGradingOperator_smul {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    [∀ k, Module ℂ (M k)] [DirectSum.GRing M] (dim : ℕ) (c : ℂ)
    (p : Polynomial (DirectSum ℕ M)) :
    gradedGradingOperator dim (c • p) = c • gradedGradingOperator dim p := by
  unfold gradedGradingOperator
  rw [Polynomial.sum_smul_index']
  · unfold Polynomial.sum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only
    rw [map_smul, ← Polynomial.smul_monomial]
  · intro n
    simp

/-- The grading operator preserves scalar multiplication by a scalar `p` of the coefficient
module, when the degree operator commutes with `p`. -/
theorem gradedGradingOperator_smul_of {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    [∀ k, Module ℂ (M k)] [DirectSum.GRing M] {A : Type} [CommRing A] [Algebra ℚ A]
    [Module A (DirectSum ℕ M)] (dim : ℕ) (p : A)
    (hgrad : ∀ x : DirectSum ℕ M,
      gradedDegreeOperator dim (p • x) = p • gradedDegreeOperator dim x)
    (P : Polynomial (DirectSum ℕ M)) :
    gradedGradingOperator dim (p • P) = p • gradedGradingOperator dim P := by
  unfold gradedGradingOperator
  rw [Polynomial.sum_smul_index']
  · unfold Polynomial.sum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only
    rw [hgrad, ← Polynomial.smul_monomial]
  · intro n
    simp

open scoped Classical in
/-- The coefficient of `Q^d θ^m` in the quantum product `a ⋆_θ c` on an `ℕ`-graded module
`⨁ k, M k` with an `A`-linear pairing and correlators: the class which pairs with `b` to the sign
of moving odd coordinates past `a` times the sum over homogeneous components `c_k` of `c` of each
component's crossing sign times the descendant bulk coefficient of
`⟨a, c_k, θ, …, θ, b⟩_{0,n+3,d} / n!`. -/
def gradedProductCoefficient {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a c : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) : DirectSum ℕ M :=
  ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
    pairing.symm (∑ k ∈ c.support,
      ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        descendantBulkCoefficient bulkOdd m fun word =>
          correlator d 0 (a :: DirectSum.of M k (c k) :: word.map bulk))

/-- The quantum product coefficient of the zero class is zero. -/
theorem gradedProductCoefficient_zero {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) :
    gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a 0 d m = 0 := by
  classical
  unfold gradedProductCoefficient
  simp

/-- The quantum product coefficient preserves addition in the second input, when the
correlator is additive in that insertion slot. -/
theorem gradedProductCoefficient_add {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (x + y) :: rest) =
        correlator d n (a :: x :: rest) + correlator d n (a :: y :: rest))
    (c₁ c₂ : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) :
    gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a (c₁ + c₂) d m =
      gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c₁ d m +
        gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c₂ d m := by
  classical
  have hcorr0 : ∀ (n : ℕ) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (0 : DirectSum ℕ M) :: rest) = 0 := by
    intro n rest
    have h := hcorr d n 0 0 rest
    simp only [add_zero] at h
    exact add_eq_left.mp h.symm
  have hof_add : ∀ (k : ℕ) (x y : M k),
      DirectSum.of M k (x + y) = DirectSum.of M k x + DirectSum.of M k y := by
    intro k x y
    ext j
    rw [DFinsupp.add_apply]
    by_cases hj : j = k
    · subst hj
      simp [DirectSum.of_eq_same]
    · simp [hj]
  have hof_zero : ∀ k : ℕ, DirectSum.of M k (0 : M k) = (0 : DirectSum ℕ M) := by
    intro k
    ext j
    by_cases hj : j = k
    · subst hj
      simp [DirectSum.of_eq_same]
    · simp [hj]
  set F : (DirectSum ℕ M) → ℕ → Module.Dual A (DirectSum ℕ M) := fun c k =>
    ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
      descendantBulkCoefficient bulkOdd m
        (fun word => correlator d 0 (a :: DirectSum.of M k (c k) :: word.map bulk)) with hF
  have hterm : ∀ k : ℕ, F (c₁ + c₂) k = F c₁ k + F c₂ k := by
    intro k
    have heval : (fun word : List J => correlator d 0 (a :: DirectSum.of M k ((c₁ + c₂) k) ::
        word.map bulk)) =
        (fun word : List J => correlator d 0 (a :: DirectSum.of M k (c₁ k) :: word.map bulk) +
          correlator d 0 (a :: DirectSum.of M k (c₂ k) :: word.map bulk)) := by
      funext word
      rw [DFinsupp.add_apply, hof_add, hcorr]
    show ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        descendantBulkCoefficient bulkOdd m
          (fun word : List J => correlator d 0 (a :: DirectSum.of M k ((c₁ + c₂) k) :: word.map bulk)) = _
    rw [heval, descendantBulkCoefficient_add, smul_add]
  have hzero : ∀ (c : DirectSum ℕ M) (k : ℕ), c k = 0 → F c k = 0 := by
    intro c k hc
    have heval : (fun word : List J => correlator d 0 (a :: DirectSum.of M k (c k) :: word.map bulk)) =
        (fun _ => (0 : Module.Dual A (DirectSum ℕ M))) := by
      funext word
      rw [hc, hof_zero]
      exact hcorr0 0 (word.map bulk)
    show ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        descendantBulkCoefficient bulkOdd m
          (fun word => correlator d 0 (a :: DirectSum.of M k (c k) :: word.map bulk)) = 0
    rw [heval, descendantBulkCoefficient_zero, smul_zero]
  have hsum : (∑ k ∈ (c₁ + c₂).support, F (c₁ + c₂) k) =
      (∑ k ∈ c₁.support, F c₁ k) + ∑ k ∈ c₂.support, F c₂ k := by
    have step1 : (∑ k ∈ (c₁ + c₂).support, F (c₁ + c₂) k) =
        ∑ k ∈ c₁.support ∪ c₂.support ∪ (c₁ + c₂).support, F (c₁ + c₂) k :=
      Finset.sum_subset Finset.subset_union_right (fun k _ hk =>
        hzero _ _ (DFinsupp.notMem_support_iff.mp hk))
    have step2 : (∑ k ∈ c₁.support, F c₁ k) =
        ∑ k ∈ c₁.support ∪ c₂.support ∪ (c₁ + c₂).support, F c₁ k :=
      Finset.sum_subset (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
        (fun k _ hk => hzero _ _ (DFinsupp.notMem_support_iff.mp hk))
    have step3 : (∑ k ∈ c₂.support, F c₂ k) =
        ∑ k ∈ c₁.support ∪ c₂.support ∪ (c₁ + c₂).support, F c₂ k :=
      Finset.sum_subset (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        (fun k _ hk => hzero _ _ (DFinsupp.notMem_support_iff.mp hk))
    rw [step1, step2, step3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  unfold gradedProductCoefficient
  show ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
      pairing.symm (∑ k ∈ (c₁ + c₂).support, F (c₁ + c₂) k) =
    ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
        pairing.symm (∑ k ∈ c₁.support, F c₁ k) +
      ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
        pairing.symm (∑ k ∈ c₂.support, F c₂ k)
  rw [hsum, map_add, smul_add]

/-- The quantum product coefficient preserves scalar multiplication in the second input,
for a scalar `p` when the correlator is additive in that insertion slot, homogeneous for
`p` in that slot, zero at the zero insertion, and `p` preserves the parity of homogeneous
degrees. -/
theorem gradedProductCoefficient_smul {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (x + y) :: rest) =
        correlator d n (a :: x :: rest) + correlator d n (a :: y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (p • x) :: rest) = p • correlator d n (a :: x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (0 : DirectSum ℕ M) :: rest) = 0)
    (hpar : ∀ (k : ℕ) (x : M k) (j : ℕ), (p • DirectSum.of M k x) j ≠ 0 → (Odd j ↔ Odd k))
    (c : DirectSum ℕ M) (d : D) (m : J →₀ ℕ) :
    gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a (p • c) d m =
      p • gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c d m := by
  classical
  have hof_add : ∀ (k : ℕ) (x y : M k),
      DirectSum.of M k (x + y) = DirectSum.of M k x + DirectSum.of M k y := by
    intro k x y
    ext j
    rw [DFinsupp.add_apply]
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  have hof_zero : ∀ k : ℕ, DirectSum.of M k (0 : M k) = (0 : DirectSum ℕ M) := by
    intro k
    ext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  set G : (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M) := fun z =>
    descendantBulkCoefficient bulkOdd m
      (fun word => correlator d 0 (a :: z :: word.map bulk)) with hG
  have hGadd : ∀ x y : DirectSum ℕ M, G (x + y) = G x + G y := by
    intro x y
    have heval : (fun word : List J => correlator d 0 (a :: (x + y) :: word.map bulk)) =
        (fun word : List J => correlator d 0 (a :: x :: word.map bulk) +
          correlator d 0 (a :: y :: word.map bulk)) := by
      funext word
      exact hcorr_add d 0 x y _
    show descendantBulkCoefficient bulkOdd m
        (fun word => correlator d 0 (a :: (x + y) :: word.map bulk)) = _
    rw [heval, descendantBulkCoefficient_add]
  have hGzero : G 0 = 0 := by
    have heval : (fun word : List J => correlator d 0 (a :: (0 : DirectSum ℕ M) ::
        word.map bulk)) = (fun _ => (0 : Module.Dual A (DirectSum ℕ M))) := by
      funext word
      exact hcorr0 d 0 _
    show descendantBulkCoefficient bulkOdd m
        (fun word => correlator d 0 (a :: (0 : DirectSum ℕ M) :: word.map bulk)) = 0
    rw [heval, descendantBulkCoefficient_zero]
  have hGsum : ∀ (s : Finset ℕ) (z : ℕ → DirectSum ℕ M),
      G (∑ k ∈ s, z k) = ∑ k ∈ s, G (z k) := by
    intro s z
    induction s using Finset.induction with
    | empty => simp [hGzero]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hGadd, ih]
  have hGsmul : ∀ z : DirectSum ℕ M, G (p • z) = p • G z := by
    intro z
    have heval : (fun word : List J => correlator d 0 (a :: (p • z) :: word.map bulk)) =
        (fun word : List J => p • correlator d 0 (a :: z :: word.map bulk)) := by
      funext word
      exact hcorr_smul d 0 z _
    have hdesc : descendantBulkCoefficient bulkOdd m
        (fun word : List J => p • correlator d 0 (a :: z :: word.map bulk)) =
        p • descendantBulkCoefficient bulkOdd m
          (fun word => correlator d 0 (a :: z :: word.map bulk)) := by
      have h := descendantBulkCoefficient_map
        (((p • (LinearMap.id : Module.Dual A (DirectSum ℕ M) →ₗ[A]
          Module.Dual A (DirectSum ℕ M))).restrictScalars ℚ)) bulkOdd m
        (fun word => correlator d 0 (a :: z :: word.map bulk))
      simpa [LinearMap.restrictScalars_apply] using h.symm
    show descendantBulkCoefficient bulkOdd m
        (fun word => correlator d 0 (a :: (p • z) :: word.map bulk)) =
      p • descendantBulkCoefficient bulkOdd m
        (fun word => correlator d 0 (a :: z :: word.map bulk))
    rw [heval, hdesc]
  set F : (DirectSum ℕ M) → ℕ → Module.Dual A (DirectSum ℕ M) := fun c k =>
    ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
      G (DirectSum.of M k (c k)) with hF
  have hFzero : ∀ (c : DirectSum ℕ M) (k : ℕ), c k = 0 → F c k = 0 := by
    intro c k hc
    show ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        G (DirectSum.of M k (c k)) = 0
    rw [hc, hof_zero, hGzero, smul_zero]
  have hsign : ∀ k j : ℕ, (Odd k ↔ Odd j) →
      ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) =
        ((-1 : ℚ) ^ (if Odd j ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) := by
    intro k j hkj
    have hiff : (Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m)) ↔
        (Odd j ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m)) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hkj.mp h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hkj.mpr h1, h2⟩
    by_cases h1 : Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) <;>
      by_cases h2 : Odd j ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) <;> simp_all
  have hcomp_sum : ∀ j : ℕ, (p • c) j = ∑ k ∈ c.support, (p • DirectSum.of M k (c k)) j := by
    intro j
    conv_lhs => rw [← DirectSum.sum_support_of c]
    rw [Finset.smul_sum, DFinsupp.finsetSum_apply]
  have hof_sum : ∀ (j : ℕ) (s : Finset ℕ) (y : ℕ → M j),
      DirectSum.of M j (∑ k ∈ s, y k) = ∑ k ∈ s, DirectSum.of M j (y k) := by
    intro j s y
    induction s using Finset.induction with
    | empty => simp [hof_zero]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hof_add, ih]
  have hinner : ∀ j : ℕ,
      (∑ k ∈ c.support, ((-1 : ℚ) ^
        (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        G (DirectSum.of M j ((p • DirectSum.of M k (c k)) j))) = F (p • c) j := by
    intro j
    show (∑ k ∈ c.support, ((-1 : ℚ) ^
        (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        G (DirectSum.of M j ((p • DirectSum.of M k (c k)) j))) =
      ((-1 : ℚ) ^ (if Odd j ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
        G (DirectSum.of M j ((p • c) j))
    rw [hcomp_sum j, hof_sum, hGsum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hy : (p • DirectSum.of M k (c k)) j = 0
    · rw [hy, hof_zero, hGzero, smul_zero, smul_zero]
    · have hkj : Odd k ↔ Odd j := (hpar k (c k) j hy).symm
      rw [hsign k j hkj]
  have hsum : (∑ j ∈ (p • c).support, F (p • c) j) = p • ∑ k ∈ c.support, F c k := by
    have hRHS : p • ∑ k ∈ c.support, F c k =
        ∑ k ∈ c.support, ∑ j ∈ (p • c).support ∪
          Finset.biUnion c.support (fun k => (p • DirectSum.of M k (c k)).support),
          ((-1 : ℚ) ^ (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
            G (DirectSum.of M j ((p • DirectSum.of M k (c k)) j)) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      show p • (((-1 : ℚ) ^
          (if Odd k ∧ Odd (TauCeti.oddDegree (parity bulkOdd) m) then 1 else 0)) •
          G (DirectSum.of M k (c k))) = _
      rw [smul_comm, ← hGsmul]
      have hsupp : G (p • DirectSum.of M k (c k)) =
          ∑ j ∈ (p • DirectSum.of M k (c k)).support,
            G (DirectSum.of M j ((p • DirectSum.of M k (c k)) j)) := by
        conv_lhs => rw [← DirectSum.sum_support_of (p • DirectSum.of M k (c k))]
        rw [hGsum]
      rw [hsupp, Finset.smul_sum]
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hj⟩)
      · intro j _ hj
        have hj0 : (p • DirectSum.of M k (c k)) j = 0 := DFinsupp.notMem_support_iff.mp hj
        rw [hj0, hof_zero, hGzero, smul_zero]
    rw [hRHS, Finset.sum_comm]
    have hTU : ∀ j ∈ (p • c).support ∪
        Finset.biUnion c.support (fun k => (p • DirectSum.of M k (c k)).support),
        j ∉ (p • c).support → F (p • c) j = 0 := by
      intro j _ hj
      exact hFzero _ _ (DFinsupp.notMem_support_iff.mp hj)
    rw [Finset.sum_subset Finset.subset_union_left hTU]
    exact Finset.sum_congr rfl (fun j _ => (hinner j).symm)
  unfold gradedProductCoefficient
  show ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
      pairing.symm (∑ j ∈ (p • c).support, F (p • c) j) =
    p • (((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) •
      pairing.symm (∑ k ∈ c.support, F c k))
  rw [hsum, map_smul]
  have h1or : ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) = 1 ∨
      ((-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) m else 0)) = -1 :=
    neg_one_pow_eq_or (R := ℤ) _
  rcases h1or with h | h <;> rw [h] <;> simp

open scoped Classical in
/-- The quantum product `a ⋆_θ f` with a polynomial coefficient family `f` over an `ℕ`-graded ring
`⨁ k, M k`, linear in `z` and in the Novikov variables and Koszul-signed in the bulk coordinates. -/
def gradedStar {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M)
    (f : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M) := fun d m =>
  if TauCeti.OddSquarefree (parity bulkOdd) m then
    ∑ e ∈ Finset.antidiagonal d, ∑ p ∈ Finset.antidiagonal m,
      (mergeSign bulkOdd p.1 p.2 *
        (-1 : ℤ) ^ (if aOdd then TauCeti.oddDegree (parity bulkOdd) p.1 else 0)) •
        (f e.1 p.1).sum fun n c =>
          Polynomial.monomial n
            (gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c e.2 p.2)
  else 0

/-- The quantum product with a fixed class preserves addition in the series input, when
the correlator is additive in the second insertion slot. -/
theorem gradedStar_add {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (x + y) :: rest) =
        correlator d n (a :: x :: rest) + correlator d n (a :: y :: rest))
    (f g : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    gradedStar pairing bulkOdd bulk correlator aOdd a (f + g) =
      gradedStar pairing bulkOdd bulk correlator aOdd a f +
        gradedStar pairing bulkOdd bulk correlator aOdd a g := by
  classical
  funext d m
  by_cases hm : TauCeti.OddSquarefree (parity bulkOdd) m
  · simp only [gradedStar, Pi.add_apply, hm, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.sum_add_index]
    · rw [smul_add]
    · intro n
      rw [gradedProductCoefficient_zero]
      ext k
      by_cases h : n = k <;> simp [h, Polynomial.coeff_monomial]
    · intro n c₁ c₂
      rw [gradedProductCoefficient_add pairing bulkOdd bulk correlator aOdd a hcorr]
      ext k
      by_cases h : n = k <;> simp [h, Polynomial.coeff_monomial, Polynomial.coeff_add]
  · simp [gradedStar, hm]

/-- The quantum product with a fixed class preserves scalar multiplication in the series
input, for a scalar `p` under the correlator hypotheses of
`gradedProductCoefficient_smul`. -/
theorem gradedStar_smul {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (aOdd : Bool) (a : DirectSum ℕ M) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (x + y) :: rest) =
        correlator d n (a :: x :: rest) + correlator d n (a :: y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (p • x) :: rest) = p • correlator d n (a :: x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (DirectSum ℕ M)),
      correlator d n (a :: (0 : DirectSum ℕ M) :: rest) = 0)
    (hpar : ∀ (k : ℕ) (x : M k) (j : ℕ), (p • DirectSum.of M k x) j ≠ 0 → (Odd j ↔ Odd k))
    (f : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    gradedStar pairing bulkOdd bulk correlator aOdd a (p • f) =
      p • gradedStar pairing bulkOdd bulk correlator aOdd a f := by
  classical
  have hcommP : ∀ (s : ℤ) (v : Polynomial (DirectSum ℕ M)), s • (p • v) = p • (s • v) := by
    intro s v
    have hcomm : ∀ (t : ℤ) (x : DirectSum ℕ M), t • (p • x) = p • (t • x) := by
      intro t x
      have h := map_zsmul (p • (LinearMap.id : (DirectSum ℕ M) →ₗ[A] (DirectSum ℕ M))) t x
      simpa using h.symm
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact hcomm s (v.coeff n)
  funext d m
  by_cases hm : TauCeti.OddSquarefree (parity bulkOdd) m
  · simp only [gradedStar, Pi.smul_apply, hm, ↓reduceIte]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hF0 : ∀ n : ℕ, Polynomial.monomial n
        (gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a 0 e.2 q.2) = 0 := by
      intro n
      rw [gradedProductCoefficient_zero]
      ext k
      by_cases h : n = k <;> simp [h, Polynomial.coeff_monomial]
    rw [Polynomial.sum_smul_index' _ _ _ hF0]
    have hsump : (f e.1 q.1).sum (fun n c => Polynomial.monomial n
          (gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a (p • c) e.2 q.2)) =
        p • (f e.1 q.1).sum (fun n c => Polynomial.monomial n
          (gradedProductCoefficient pairing bulkOdd bulk correlator aOdd a c e.2 q.2)) := by
      unfold Polynomial.sum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only
      rw [gradedProductCoefficient_smul pairing bulkOdd bulk correlator aOdd a p hcorr_add
        hcorr_smul hcorr0 hpar, Polynomial.smul_monomial]
    rw [hsump, hcommP]
  · simp [gradedStar, hm]

/-- The operator `z∇_{z∂_z} = z (z∂_z + μ) - E ⋆_θ` on polynomial coefficient families over an
`ℕ`-graded `ℂ`-algebra `⨁ k, M k`, for the grading operator of dimension `dim` and the Euler
vector field `E = c₁ + Σ_j (1 - bulkDeg j / 2) θ^j φ_j`. -/
def gradedNablaZ {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module ℂ (M k)] [DirectSum.GRing M]
    [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkDeg : J → ℕ) (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (dim : ℕ) (c₁Odd : Bool) (c₁ : DirectSum ℕ M)
    (f : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M) := fun d m =>
  Polynomial.X * (Polynomial.X * Polynomial.derivative (f d m) +
      gradedGradingOperator dim (f d m)) -
    gradedStar pairing bulkOdd bulk correlator c₁Odd c₁ f d m -
    ∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
      gradedMulCoordinate bulkOdd j
        (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f) d m

/-- `z∇_{z∂_z}` preserves addition in the series input, when the correlator is additive in
the second insertion slot at the first insertion and at each bulk insertion. -/
theorem gradedNablaZ_add {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module ℂ (M k)]
    [DirectSum.GRing M] [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkDeg : J → ℕ) (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (dim : ℕ) (c₁Odd : Bool) (c₁ : DirectSum ℕ M)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (c₁ :: (x + y) :: rest) =
        correlator d n (c₁ :: x :: rest) + correlator d n (c₁ :: y :: rest))
    (hcorrBulk : ∀ (j : J) (d : D) (n : ℕ) (x y : DirectSum ℕ M)
      (rest : List (DirectSum ℕ M)),
      correlator d n (bulk j :: (x + y) :: rest) =
        correlator d n (bulk j :: x :: rest) + correlator d n (bulk j :: y :: rest))
    (f g : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    gradedNablaZ pairing bulkDeg bulkOdd bulk correlator dim c₁Odd c₁ (f + g) =
      gradedNablaZ pairing bulkDeg bulkOdd bulk correlator dim c₁Odd c₁ f +
        gradedNablaZ pairing bulkDeg bulkOdd bulk correlator dim c₁Odd c₁ g := by
  classical
  funext d m
  have hstar1 := gradedStar_add pairing bulkOdd bulk correlator c₁Odd c₁ hcorr f g
  have hstarj : ∀ j : J, gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j)
      (f + g) = gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f +
        gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) g :=
    fun j => gradedStar_add pairing bulkOdd bulk correlator (bulkOdd j) (bulk j)
      (hcorrBulk j) f g
  have hsumj : (∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
        gradedMulCoordinate bulkOdd j
          (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) (f + g)) d m) =
      (∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
        gradedMulCoordinate bulkOdd j
          (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f) d m) +
      ∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
        gradedMulCoordinate bulkOdd j
          (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) g) d m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hstarj j]
    by_cases hj : TauCeti.OddSquarefree (parity bulkOdd) m ∧ m j ≠ 0
    · unfold gradedMulCoordinate
      rw [if_pos hj, if_pos hj, if_pos hj]
      simp only [Pi.add_apply, smul_add]
    · simp [gradedMulCoordinate, hj]
  simp only [gradedNablaZ, Pi.add_apply]
  rw [Polynomial.derivative_add, gradedGradingOperator_add, hstar1, hsumj]
  simp only [Pi.add_apply, mul_add]
  abel

/-- `z∇_{z∂_z}` preserves scalar multiplication in the series input, for a scalar `p` under
the correlator hypotheses of `gradedProductCoefficient_smul` at the first insertion and at
each bulk insertion, when `p` commutes with the complex scalars, with the grading operator
and with polynomial differentiation. -/
theorem gradedNablaZ_smul {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module ℂ (M k)]
    [DirectSum.GRing M] [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (pairing : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (bulkDeg : J → ℕ) (bulkOdd : J → Bool) (bulk : J → DirectSum ℕ M)
    (correlator : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (dim : ℕ) (c₁Odd : Bool) (c₁ : DirectSum ℕ M) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (c₁ :: (x + y) :: rest) =
        correlator d n (c₁ :: x :: rest) + correlator d n (c₁ :: y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : DirectSum ℕ M) (rest : List (DirectSum ℕ M)),
      correlator d n (c₁ :: (p • x) :: rest) = p • correlator d n (c₁ :: x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (DirectSum ℕ M)),
      correlator d n (c₁ :: (0 : DirectSum ℕ M) :: rest) = 0)
    (hpar : ∀ (k : ℕ) (x : M k) (j : ℕ), (p • DirectSum.of M k x) j ≠ 0 → (Odd j ↔ Odd k))
    (hcorr_add_bulk : ∀ (j : J) (d : D) (n : ℕ) (x y : DirectSum ℕ M)
      (rest : List (DirectSum ℕ M)),
      correlator d n (bulk j :: (x + y) :: rest) =
        correlator d n (bulk j :: x :: rest) + correlator d n (bulk j :: y :: rest))
    (hcorr_smul_bulk : ∀ (j : J) (d : D) (n : ℕ) (x : DirectSum ℕ M)
      (rest : List (DirectSum ℕ M)),
      correlator d n (bulk j :: (p • x) :: rest) =
        p • correlator d n (bulk j :: x :: rest))
    (hcorr0_bulk : ∀ (j : J) (d : D) (n : ℕ) (rest : List (DirectSum ℕ M)),
      correlator d n (bulk j :: (0 : DirectSum ℕ M) :: rest) = 0)
    (hpar_bulk : ∀ (j0 : J) (k : ℕ) (x : M k) (j : ℕ),
      (p • DirectSum.of M k x) j ≠ 0 → (Odd j ↔ Odd k))
    (hcommC : ∀ (c : ℂ) (x : DirectSum ℕ M), c • (p • x) = p • (c • x))
    (hgrad : ∀ x : DirectSum ℕ M,
      gradedDegreeOperator dim (p • x) = p • gradedDegreeOperator dim x)
    (hderiv : ∀ P : Polynomial (DirectSum ℕ M),
      Polynomial.derivative (p • P) = p • Polynomial.derivative P)
    (f : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M)) :
    gradedNablaZ pairing bulkDeg bulkOdd bulk correlator dim c₁Odd c₁ (p • f) =
      p • gradedNablaZ pairing bulkDeg bulkOdd bulk correlator dim c₁Odd c₁ f := by
  classical
  have hcommP : ∀ (s : ℤ) (v : Polynomial (DirectSum ℕ M)), s • (p • v) = p • (s • v) := by
    intro s v
    have hcomm : ∀ (t : ℤ) (x : DirectSum ℕ M), t • (p • x) = p • (t • x) := by
      intro t x
      have h := map_zsmul (p • (LinearMap.id : (DirectSum ℕ M) →ₗ[A] (DirectSum ℕ M))) t x
      simpa using h.symm
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact hcomm s (v.coeff n)
  have hcommCP : ∀ (c : ℂ) (v : Polynomial (DirectSum ℕ M)), c • (p • v) = p • (c • v) := by
    intro c v
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact hcommC c (v.coeff n)
  funext d m
  have hstar1 := gradedStar_smul pairing bulkOdd bulk correlator c₁Odd c₁ p hcorr_add
    hcorr_smul hcorr0 hpar f
  have hstarj : ∀ j : J, gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j)
      (p • f) = p • gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f :=
    fun j => gradedStar_smul pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) p
      (hcorr_add_bulk j) (hcorr_smul_bulk j) (hcorr0_bulk j) (hpar_bulk j) f
  have hsumj : (∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
        gradedMulCoordinate bulkOdd j
          (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) (p • f)) d m) =
      p • ∑ j ∈ m.support, (1 - (bulkDeg j : ℂ) / 2) •
        gradedMulCoordinate bulkOdd j
          (gradedStar pairing bulkOdd bulk correlator (bulkOdd j) (bulk j) f) d m := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hstarj j]
    by_cases hj : TauCeti.OddSquarefree (parity bulkOdd) m ∧ m j ≠ 0
    · unfold gradedMulCoordinate
      rw [if_pos hj, if_pos hj]
      simp only [Pi.smul_apply]
      rw [hcommP, hcommCP]
    · simp [gradedMulCoordinate, hj]
  simp only [gradedNablaZ, Pi.smul_apply]
  rw [hderiv, gradedGradingOperator_smul_of dim p hgrad, hstar1, hsumj]
  simp only [Pi.smul_apply]
  have e1 : Polynomial.X * (Polynomial.X * (p • Polynomial.derivative (f d m)) +
        p • gradedGradingOperator dim (f d m)) =
      p • (Polynomial.X * (Polynomial.X * Polynomial.derivative (f d m) +
        gradedGradingOperator dim (f d m))) := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [Polynomial.coeff_X_mul, Polynomial.coeff_smul]
      | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_smul, smul_add]
  rw [e1, smul_sub, smul_sub]

end Graded

open scoped Classical in
/-- Left multiplication by the bulk coordinate `θ^j`. -/
def mulCoordinate (j : J) (f : Family F D J) : Family F D J :=
  gradedMulCoordinate odd j f

/-- The left partial derivative in the bulk coordinate `θ^j`. -/
def derivative (j : J) (f : Family F D J) : Family F D J := fun d m =>
  fourierLeftBulkCoefficient (fun i => if odd i then 1 else 0) j m • f d (m + Finsupp.single j 1)

/-- The left partial derivative in a bulk coordinate preserves addition of coefficient
families. -/
theorem derivative_add (j : J) (f g : Family F D J) :
    derivative odd j (f + g) = derivative odd j f + derivative odd j g := by
  funext d m
  simp [derivative, Pi.add_apply, smul_add]

variable {A : Type} [CommRing A] [Algebra ℚ A] [Module A (BorelCohomologyRing F ℂ)]
  (pairing : BorelCohomologyRing F ℂ ≃ₗ[A] Module.Dual A (BorelCohomologyRing F ℂ))
  (bulkDeg : J → ℕ)
  (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
  (correlator : D → ℕ → List (BorelCohomologyRing F ℂ) → Module.Dual A (BorelCohomologyRing F ℂ))

/-- The left partial derivative in a bulk coordinate preserves scalar multiplication of
coefficient families. -/
theorem derivative_smul (p : A) (j : J) (f : Family F D J) :
    derivative odd j (p • f) = p • derivative odd j f := by
  funext d m
  show fourierLeftBulkCoefficient (fun i => if odd i then 1 else 0) j m •
        (p • f d (m + Finsupp.single j 1)) =
      p • (fourierLeftBulkCoefficient (fun i => if odd i then 1 else 0) j m •
        f d (m + Finsupp.single j 1))
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_smul]
  have h := map_zsmul (p • (LinearMap.id :
    BorelCohomologyRing F ℂ →ₗ[A] BorelCohomologyRing F ℂ))
    (fourierLeftBulkCoefficient (fun i => if odd i then 1 else 0) j m)
    ((f d (m + Finsupp.single j 1)).coeff n)
  simpa using h.symm

open scoped Classical in
/-- The coefficient of `Q^d θ^m` in the quantum product `a ⋆_θ c`, for the homogeneous class
`a` of degree `aDeg` and homogeneous bulk classes of degrees `bulkDeg`: the class which pairs
with `b` to the sum over the homogeneous components `c_k` of `c` of each component's crossing
sign times the bulk coefficient of `⟨a, c_k, θ, …, θ, b⟩_{0,n+3,d} / n!` in the dual, with
`θ = Σ_j θ^j φ_j`, the coordinates `θ^j` of the parity of `bulkDeg j`, and the sign of moving
the odd coordinates to the left of `a` and of `c_k`. -/
def productCoefficient (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c : BorelCohomologyRing F ℂ) (d : D) (m : J →₀ ℕ) : BorelCohomologyRing F ℂ :=
  gradedProductCoefficient pairing (fun j => decide (Odd (bulkDeg j)))
    (fun j => DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
      (bulkDeg j) (bulk j))
    correlator (decide (Odd aDeg))
    (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) c d m

open scoped Classical in
/-- The quantum product `a ⋆_θ f` with a series `f`, linear in `z`, in the Novikov variables and
(with Koszul signs) in the bulk coordinates, for the homogeneous class `a` of degree `aDeg`
and homogeneous bulk classes of degrees `bulkDeg`. -/
def star [AddMonoid D] [Finset.HasAntidiagonal D]
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (f : Family F D J) : Family F D J :=
  gradedStar pairing (fun j => decide (Odd (bulkDeg j)))
    (fun j => DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
      (bulkDeg j) (bulk j))
    correlator (decide (Odd aDeg))
    (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) f

/-- The quantum product with a fixed homogeneous class preserves addition in the series
input, when the correlator is additive in the second insertion slot. -/
theorem star_add [AddMonoid D] [Finset.HasAntidiagonal D] (aDeg : ℕ)
    (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (hcorr : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: (x + y) ::
        rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: y ::
            rest))
    (f g : Family F D J) :
    star pairing bulkDeg bulk correlator aDeg a (f + g) =
      star pairing bulkDeg bulk correlator aDeg a f +
        star pairing bulkDeg bulk correlator aDeg a g := by
  unfold star
  exact gradedStar_add pairing _ _ correlator _ _ hcorr f g

/-- The quantum product with a fixed homogeneous class preserves scalar multiplication in
the series input, for a scalar `p` under the correlator hypotheses of
`gradedProductCoefficient_smul`. -/
theorem star_smul [AddMonoid D] [Finset.HasAntidiagonal D] (aDeg : ℕ)
    (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type)) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: (x + y) ::
        rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: y ::
            rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: (p • x) ::
        rest) =
        p • correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) :: x ::
          rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) ::
        (0 : BorelCohomologyRing F ℂ) :: rest) = 0)
    (hpar : ∀ (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      (p • DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k))
    (f : Family F D J) :
    star pairing bulkDeg bulk correlator aDeg a (p • f) =
      p • star pairing bulkDeg bulk correlator aDeg a f := by
  unfold star
  exact gradedStar_smul pairing _ _ correlator _ _ p hcorr_add hcorr_smul hcorr0 hpar f

/-- The grading operator `μ`, which multiplies a class of degree `k` by `k/2 - dim/2`, applied to
every power of `z`. -/
def gradingOperator (dim : ℕ) (p : BorelLoopCohomologyRing F ℂ) : BorelLoopCohomologyRing F ℂ :=
  gradedGradingOperator dim p

/-- The operator `z∇_{θ^j} = z ∂_{θ^j} + φ_j ⋆_θ` on coefficient families, for the homogeneous
bulk class `φ_j` of degree `bulkDeg j`. -/
def nablaTheta [AddMonoid D] [Finset.HasAntidiagonal D] (j : J) (f : Family F D J) : Family F D J :=
  fun d m => Polynomial.X * derivative (fun j => decide (Odd (bulkDeg j))) j f d m +
    star pairing bulkDeg bulk correlator (bulkDeg j) (bulk j) f d m

/-- The operator `z∇_{z∂_z} = z (z∂_z + μ) - E ⋆_θ` on coefficient families, for the Euler vector
field `E = c₁ + Σ_j (1 - deg φ_j / 2) θ^j φ_j`, with `c₁` homogeneous of degree `c₁Deg` and
`deg φ_j = bulkDeg j`. -/
def nablaZ [AddMonoid D] [Finset.HasAntidiagonal D] (dim : ℕ) (c₁Deg : ℕ)
    (c₁ : (borelCohomology (ModuleCat.of ℂ ℂ) F c₁Deg : Type)) (f : Family F D J) : Family F D J :=
  gradedNablaZ pairing bulkDeg (fun j => decide (Odd (bulkDeg j)))
    (fun j => DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
      (bulkDeg j) (bulk j))
    correlator dim (decide (Odd c₁Deg))
    (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) f

/-- The operator `z∇_{ξQ∂_Q} = z ξQ∂_Q + ξ ⋆_θ` on coefficient families, for a class `ξ` of degree
two and its pairing with the Novikov exponents. -/
def nablaQ [AddMonoid D] [Finset.HasAntidiagonal D]
    (ξ : (borelCohomology (ModuleCat.of ℂ ℂ) F 2 : Type))
    (character : D → ℂ) (f : Family F D J) : Family F D J :=
  fun d m => Polynomial.X * (character d • f d m) +
    star pairing bulkDeg bulk correlator 2 ξ f d m

/-- `z∇_{θ^j}` preserves addition in the series input, when the correlator is additive in
the second insertion slot at the bulk insertion `φ_j`. -/
theorem nablaTheta_add [AddMonoid D] [Finset.HasAntidiagonal D] (j : J)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
            (bulk j)) :: y :: rest))
    (f g : Family F D J) :
    nablaTheta pairing bulkDeg bulk correlator j (f + g) =
      nablaTheta pairing bulkDeg bulk correlator j f +
        nablaTheta pairing bulkDeg bulk correlator j g := by
  funext d m
  have hd := congrFun (congrFun (derivative_add (fun j => decide (Odd (bulkDeg j))) j f g) d) m
  have hs := congrFun (congrFun (star_add pairing bulkDeg bulk correlator (bulkDeg j)
    (bulk j) hcorr f g) d) m
  simp only [nablaTheta, Pi.add_apply] at hd hs ⊢
  rw [hd, hs, mul_add]
  abel

/-- `z∇_{θ^j}` preserves scalar multiplication in the series input, for a scalar `p` under
the correlator hypotheses of `gradedProductCoefficient_smul` at the bulk insertion `φ_j`. -/
theorem nablaTheta_smul [AddMonoid D] [Finset.HasAntidiagonal D] (j : J) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
            (bulk j)) :: y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (p • x) :: rest) =
        p • correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (0 : BorelCohomologyRing F ℂ) :: rest) = 0)
    (hpar : ∀ (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      (p • DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k))
    (f : Family F D J) :
    nablaTheta pairing bulkDeg bulk correlator j (p • f) =
      p • nablaTheta pairing bulkDeg bulk correlator j f := by
  funext d m
  have hd := congrFun (congrFun (derivative_smul (fun j => decide (Odd (bulkDeg j))) p j f) d) m
  have hs := congrFun (congrFun (star_smul pairing bulkDeg bulk correlator (bulkDeg j)
    (bulk j) p hcorr_add hcorr_smul hcorr0 hpar f) d) m
  simp only [nablaTheta, Pi.smul_apply] at hd hs ⊢
  have hx : Polynomial.X * (p • derivative (fun j => decide (Odd (bulkDeg j))) j f d m) =
      p • (Polynomial.X * derivative (fun j => decide (Odd (bulkDeg j))) j f d m) := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_smul]
  calc Polynomial.X * derivative (fun j => decide (Odd (bulkDeg j))) j (p • f) d m +
        star pairing bulkDeg bulk correlator (bulkDeg j) (bulk j) (p • f) d m
      = Polynomial.X * (p • derivative (fun j => decide (Odd (bulkDeg j))) j f d m) +
          p • star pairing bulkDeg bulk correlator (bulkDeg j) (bulk j) f d m := by
        rw [hd, hs]
    _ = p • (Polynomial.X * derivative (fun j => decide (Odd (bulkDeg j))) j f d m) +
          p • star pairing bulkDeg bulk correlator (bulkDeg j) (bulk j) f d m := by
        rw [hx]
    _ = p • (Polynomial.X * derivative (fun j => decide (Odd (bulkDeg j))) j f d m +
          star pairing bulkDeg bulk correlator (bulkDeg j) (bulk j) f d m) :=
        (smul_add p _ _).symm

/-- `z∇_{z∂_z}` preserves addition in the series input, when the correlator is additive in
the second insertion slot at the first insertion and at each bulk insertion. -/
theorem nablaZ_add [AddMonoid D] [Finset.HasAntidiagonal D] (dim : ℕ) (c₁Deg : ℕ)
    (c₁ : (borelCohomology (ModuleCat.of ℂ ℂ) F c₁Deg : Type))
    (hcorr : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
        (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
          x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
            y :: rest))
    (hcorrBulk : ∀ (j : J) (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
            (bulk j)) :: y :: rest))
    (f g : Family F D J) :
    nablaZ pairing bulkDeg bulk correlator dim c₁Deg c₁ (f + g) =
      nablaZ pairing bulkDeg bulk correlator dim c₁Deg c₁ f +
        nablaZ pairing bulkDeg bulk correlator dim c₁Deg c₁ g := by
  unfold nablaZ
  exact gradedNablaZ_add pairing bulkDeg _ _ correlator dim _ _ hcorr hcorrBulk f g

/-- `z∇_{z∂_z}` preserves scalar multiplication in the series input, for a scalar `p` under
the correlator hypotheses of `gradedProductCoefficient_smul` at the first insertion and at
each bulk insertion, when `p` commutes with the complex scalars, with the grading operator
and with polynomial differentiation. -/
theorem nablaZ_smul [AddMonoid D] [Finset.HasAntidiagonal D] (dim : ℕ) (c₁Deg : ℕ)
    (c₁ : (borelCohomology (ModuleCat.of ℂ ℂ) F c₁Deg : Type)) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
        (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
          x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
            y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
        (p • x) :: rest) =
        p • correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
          x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) c₁Deg c₁) ::
        (0 : BorelCohomologyRing F ℂ) :: rest) = 0)
    (hpar : ∀ (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      (p • DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k))
    (hcorr_add_bulk : ∀ (j : J) (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
            (bulk j)) :: y :: rest))
    (hcorr_smul_bulk : ∀ (j : J) (d : D) (n : ℕ) (x : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (p • x) :: rest) =
        p • correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
          (bulk j)) :: x :: rest))
    (hcorr0_bulk : ∀ (j : J) (d : D) (n : ℕ) (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) (bulkDeg j)
        (bulk j)) :: (0 : BorelCohomologyRing F ℂ) :: rest) = 0)
    (hpar_bulk : ∀ (j0 : J) (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      (p • DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k))
    (hcommC : ∀ (c : ℂ) (x : BorelCohomologyRing F ℂ), c • (p • x) = p • (c • x))
    (hgrad : ∀ x : BorelCohomologyRing F ℂ,
      gradedDegreeOperator dim (p • x) = p • gradedDegreeOperator dim x)
    (hderiv : ∀ P : Polynomial (BorelCohomologyRing F ℂ),
      Polynomial.derivative (p • P) = p • Polynomial.derivative P)
    (f : Family F D J) :
    nablaZ pairing bulkDeg bulk correlator dim c₁Deg c₁ (p • f) =
      p • nablaZ pairing bulkDeg bulk correlator dim c₁Deg c₁ f := by
  unfold nablaZ
  exact gradedNablaZ_smul pairing bulkDeg _ _ correlator dim _ _ p hcorr_add hcorr_smul
    hcorr0 hpar hcorr_add_bulk hcorr_smul_bulk hcorr0_bulk hpar_bulk hcommC hgrad hderiv f

/-- `z∇_{ξQ∂_Q}` preserves addition in the series input, when the correlator is additive in
the second insertion slot at the insertion `ξ`. -/
theorem nablaQ_add [AddMonoid D] [Finset.HasAntidiagonal D]
    (ξ : (borelCohomology (ModuleCat.of ℂ ℂ) F 2 : Type)) (character : D → ℂ)
    (hcorr : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
        (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
          x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
            y :: rest))
    (f g : Family F D J) :
    nablaQ pairing bulkDeg bulk correlator ξ character (f + g) =
      nablaQ pairing bulkDeg bulk correlator ξ character f +
        nablaQ pairing bulkDeg bulk correlator ξ character g := by
  funext d m
  have hs := congrFun (congrFun (star_add pairing bulkDeg bulk correlator 2 ξ hcorr f g) d) m
  simp only [nablaQ, Pi.add_apply] at hs ⊢
  rw [hs, smul_add, mul_add]
  abel

/-- `z∇_{ξQ∂_Q}` preserves scalar multiplication in the series input, for a scalar `p` under
the correlator hypotheses of `gradedProductCoefficient_smul` at the insertion `ξ`, when `p`
commutes with the complex scalars. -/
theorem nablaQ_smul [AddMonoid D] [Finset.HasAntidiagonal D]
    (ξ : (borelCohomology (ModuleCat.of ℂ ℂ) F 2 : Type)) (character : D → ℂ) (p : A)
    (hcorr_add : ∀ (d : D) (n : ℕ) (x y : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
        (x + y) :: rest) =
        correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
          x :: rest) +
          correlator d n ((DirectSum.of
            (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
            y :: rest))
    (hcorr_smul : ∀ (d : D) (n : ℕ) (x : BorelCohomologyRing F ℂ)
      (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
        (p • x) :: rest) =
        p • correlator d n ((DirectSum.of
          (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
          x :: rest))
    (hcorr0 : ∀ (d : D) (n : ℕ) (rest : List (BorelCohomologyRing F ℂ)),
      correlator d n ((DirectSum.of
        (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) 2 ξ) ::
        (0 : BorelCohomologyRing F ℂ) :: rest) = 0)
    (hpar : ∀ (k : ℕ)
      (x : (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (j : ℕ),
      (p • DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        k x) j ≠ 0 → (Odd j ↔ Odd k))
    (hcommC : ∀ (c : ℂ) (x : BorelCohomologyRing F ℂ), c • (p • x) = p • (c • x))
    (f : Family F D J) :
    nablaQ pairing bulkDeg bulk correlator ξ character (p • f) =
      p • nablaQ pairing bulkDeg bulk correlator ξ character f := by
  funext d m
  have hs := congrFun (congrFun (star_smul pairing bulkDeg bulk correlator 2 ξ p hcorr_add
    hcorr_smul hcorr0 hpar f) d) m
  have hcommCP : ∀ (c : ℂ) (v : Polynomial (BorelCohomologyRing F ℂ)),
      c • (p • v) = p • (c • v) := by
    intro c v
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_smul]
    exact hcommC c (v.coeff n)
  simp only [nablaQ, Pi.smul_apply] at hs ⊢
  have hx : Polynomial.X * (character d • (p • f d m)) =
      p • (Polynomial.X * (character d • f d m)) := by
    rw [hcommCP]
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_smul]
  rw [hs, hx, smul_add]

end HodgeAtoms.EquivariantConnection
