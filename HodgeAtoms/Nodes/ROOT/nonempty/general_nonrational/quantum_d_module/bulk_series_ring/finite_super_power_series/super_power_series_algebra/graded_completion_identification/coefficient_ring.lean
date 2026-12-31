module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.coefficient_ring_laws
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Algebra.TransferInstance
public section
open scoped TensorProduct
universe u_R u_J

/-- The coefficient ring, central graded scalar map, supercommutativity and parity. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.coefficient_ring"]
theorem HodgeAtoms.gradedCompletionIdentification_coefficientRing
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let zeroIndex : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} :=
      ⟨0, by intro j _; simp⟩
    let unit : ∀ n : ℤ, 𝒜 n →
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1) :=
      fun n r => Pi.single zeroIndex ⟨r.1, by simp [zeroIndex]⟩
    ∃ _ : DirectSum.GRing fun w : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1),
      (∀ (w v : ℤ)
          (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1))
          (b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)),
        GradedMonoid.GMul.mul (A := fun w : ℤ =>
            ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) a b =
          F.2.2.2.2.2 w v a b) ∧
      (∃ ι : R →+* DirectSum ℤ fun w : ℤ =>
          ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1),
        (∀ (n : ℤ) (r : 𝒜 n), ι r = DirectSum.of (fun w : ℤ =>
          ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) n
            (unit n r)) ∧
        ∀ r x, ι r * x = x * ι r) ∧
      (∀ (w v : ℤ)
          (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1))
          (b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)),
        DirectSum.of (fun w : ℤ =>
            ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a *
          DirectSum.of (fun w : ℤ =>
            ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b =
        if Odd w ∧ Odd v then
          -(DirectSum.of (fun w : ℤ =>
              ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b *
            DirectSum.of (fun w : ℤ =>
              ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a)
        else
          DirectSum.of (fun w : ℤ =>
              ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b *
            DirectSum.of (fun w : ℤ =>
              ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a) ∧
      (∀ (w : ℤ)
          (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1))
          (I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}),
        (a I : R) ≠ 0 → (w : ZMod 2) = ∑ j, ε j * (I.1 j : ZMod 2)) := by
  intro F zeroIndex unit
  obtain ⟨g, hmul, ι, hι₀, hcentral⟩ :=
    HodgeAtoms.coefficientRing_centralScalarHomomorphism 𝒜 d ε oddPieceZero degreeParity
  have hι : ∀ (n : ℤ) (r : 𝒜 n),
      ι r = DirectSum.of (fun w : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          𝒜 (w - Finsupp.weight d I.1)) n (unit n r) := by
    intro n r
    rw [hι₀ n r]
    congr 1
  exact ⟨g, hmul, ⟨ι, hι, hcentral⟩,
    HodgeAtoms.coefficientRing_convolutionSupercommutativity 𝒜 d ε oddPieceZero degreeParity
      g hmul,
    HodgeAtoms.coefficientRing_coefficientParity 𝒜 d ε oddPieceZero degreeParity⟩
