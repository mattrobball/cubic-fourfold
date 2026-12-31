module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- For a graded commutative ring A and a homogeneous element F of degree d,
the scheme-theoretic projective hypersurface V_+(F) is the closed subscheme
of Proj(A) defined by the homogeneous principal ideal (F), with its
quotient-scheme structure: it is the Proj of the quotient graded ring
A ⧸ (F), with the canonical closed immersion into Proj(A) induced by the
graded quotient map. The positivity hypothesis of
`schemeTheoreticProjectiveHypersurface` is not needed for this construction
and is dropped here. -/
@[blueprint "scheme_theoretic_projective_hypersurface_general"]
noncomputable def schemeTheoreticProjectiveHypersurfaceGeneral
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (F : A) (d : ℕ) (hF : F ∈ 𝒜 d) :
    let I : Ideal A := Ideal.span {F}
    let hI : I.IsHomogeneous 𝒜 := by
      apply Ideal.homogeneous_span 𝒜 {F}
      intro x hx
      rcases hx with rfl
      exact ⟨d, hF⟩
    let B : ℕ → Submodule R (A ⧸ I) :=
      fun n => TauCeti.GradedAlgebra.quotientPiece 𝒜 I n
    let _ : GradedAlgebra B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    { i : Proj B ⟶ Proj 𝒜 // IsClosedImmersion i } := by
  let I : Ideal A := Ideal.span {F}
  have hI : I.IsHomogeneous 𝒜 := by
    apply Ideal.homogeneous_span 𝒜 {F}
    intro x hx
    rcases hx with rfl
    exact ⟨d, hF⟩
  let B : ℕ → Submodule R (A ⧸ I) :=
    fun n => TauCeti.GradedAlgebra.quotientPiece 𝒜 I n
  letI : GradedAlgebra B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  let q := Ideal.Quotient.mkₐ R I
  let f : 𝒜 →+*ᵍ B :=
    { toRingHom := q.toRingHom
      map_mem := by
        intro i x hx
        change q.toLinearMap x ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I i
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).2 ⟨x, hx, rfl⟩ }
  have hIrrelevant : HomogeneousIdeal.irrelevant B ≤
      (HomogeneousIdeal.irrelevant 𝒜).map f := by
    show (HomogeneousIdeal.irrelevant B).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, hq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
    rw [← hq]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hSurjective : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  refine ⟨Proj.map f hIrrelevant, ?_⟩
  exact AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective f hIrrelevant hSurjective

end HodgeAtoms
