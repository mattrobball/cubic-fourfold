module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- For every nonzero homogeneous cubic `F ∈ R₃`, the Proj morphism `j_F : Proj(A_F) → Proj(R)`
induced by the graded quotient map `R → A_F = R/(F)` is a closed immersion, and the canonical pullback morphism
`j_F^* O_{Proj(R)}(1) → O_{Proj(A_F)}(1)` is an isomorphism. -/
@[blueprint "def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback"]
theorem «def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback» :
  ∀ (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3),
    let R := MvPolynomial (Fin 6) ℂ
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let I := Ideal.span ({F} : Set R)
    let A := R ⧸ I
    let q := Ideal.Quotient.mkₐ ℂ I
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    let hI : Ideal.IsHomogeneous 𝒜 I :=
      Ideal.homogeneous_span 𝒜 {F} (by
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact ⟨3, hhom⟩)
    letI : GradedAlgebra ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    let f : 𝒜 →+*ᵍ ℬ :=
      { toRingHom := q.toRingHom
        map_mem := fun {n r} hr =>
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).2 ⟨r, hr, rfl⟩ }
    let hf : HomogeneousIdeal.irrelevant ℬ ≤
        (HomogeneousIdeal.irrelevant 𝒜).map f := by
      show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro n hn y hy
      obtain ⟨r, hr, hqr⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
      rw [← hqr]
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hr)
    let jF : Proj ℬ ⟶ Proj 𝒜 :=
      HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    IsClosedImmersion jF ∧
      IsIso (Proj.pullbackTwistingSheafMap
        f hf 1) := by
  intro F hF hhom
  classical
  intro R 𝒜 I A q ℬ hI f hf jF
  letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  letI : GradedAlgebra ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  refine ⟨?_, ?_⟩
  · exact HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  · exact Proj.isIso_pullbackTwistingSheafMap f hf MvPolynomial.X
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X ℂ i))
      proj_mvPolynomial_iSup_basicOpen_X_eq_top 1

end
