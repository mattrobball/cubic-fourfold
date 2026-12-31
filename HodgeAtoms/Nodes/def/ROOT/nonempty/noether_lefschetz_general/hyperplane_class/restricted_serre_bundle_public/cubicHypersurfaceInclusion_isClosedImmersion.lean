module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

/-!
# The restricted Serre bundle `O_{P^5}(1)|_X` on a smooth cubic fourfold
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra



/-- The canonical morphism `Proj(R/(F)) → P^5_C` is a closed immersion. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.inclusion_closed_immersion"]
theorem cubicHypersurfaceInclusion_isClosedImmersion
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
    apply Ideal.homogeneous_span 𝒜 {F}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hhom⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  let : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let f : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := fun {i x} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
  have hIrrelevant : HomogeneousIdeal.irrelevant ℬ ≤
      (HomogeneousIdeal.irrelevant 𝒜).map f := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hSurjective : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  change IsClosedImmersion (Proj.map f hIrrelevant)
  exact AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective f hIrrelevant hSurjective






end HodgeAtoms
