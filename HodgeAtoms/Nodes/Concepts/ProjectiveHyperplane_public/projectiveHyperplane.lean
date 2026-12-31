module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties

@[expose] public section

open AlgebraicGeometry

/-- The projective hyperplane cut out by a nonzero homogeneous linear form: the actual
closed immersion from the Proj of the quotient by its principal homogeneous ideal to the
Proj of the native multivariable polynomial ring. -/
@[blueprint "change.1d168266c53af51d57025df3"]
noncomputable def projectiveHyperplane
    (k : Type*) [Field k] (N : ℕ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 1) :
    let A : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
    letI : GradedRing A := MvPolynomial.gradedAlgebra
    let I : Ideal (MvPolynomial (Fin (N + 1)) k) := Ideal.span {F}
    let hI : Ideal.IsHomogeneous A I := by
      apply Ideal.homogeneous_span A {F}
      intro x hx
      rcases hx with rfl
      exact ⟨1, hhom⟩
    let B : ℕ → Submodule k ((MvPolynomial (Fin (N + 1)) k) ⧸ I) :=
      fun n => TauCeti.GradedAlgebra.quotientPiece A I n
    let _ : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece A I hI
    { i : Proj B ⟶ Proj A // IsClosedImmersion i } := by
  let A : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
  letI : GradedRing A := MvPolynomial.gradedAlgebra
  let I : Ideal (MvPolynomial (Fin (N + 1)) k) := Ideal.span {F}
  have hI : Ideal.IsHomogeneous A I := by
    apply Ideal.homogeneous_span A {F}
    intro x hx
    rcases hx with rfl
    exact ⟨1, hhom⟩
  let B : ℕ → Submodule k ((MvPolynomial (Fin (N + 1)) k) ⧸ I) :=
    fun n => TauCeti.GradedAlgebra.quotientPiece A I n
  letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece A I hI
  let q := Ideal.Quotient.mkₐ k I
  let f : A →+*ᵍ B :=
    { toRingHom := q.toRingHom
      map_mem := by
        intro i x hx
        change q.toLinearMap x ∈ TauCeti.GradedAlgebra.quotientPiece A I i
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff A I).2 ⟨x, hx, rfl⟩ }
  have hIrrelevant : HomogeneousIdeal.irrelevant B ≤
      (HomogeneousIdeal.irrelevant A).map f := by
    show (HomogeneousIdeal.irrelevant B).toIdeal ≤
      ((HomogeneousIdeal.irrelevant A).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, hq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff A I).1 hy
    rw [← hq]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem A hi hx)
  have hSurjective : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  refine ⟨Proj.map f hIrrelevant, ?_⟩
  exact AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective f hIrrelevant hSurjective

