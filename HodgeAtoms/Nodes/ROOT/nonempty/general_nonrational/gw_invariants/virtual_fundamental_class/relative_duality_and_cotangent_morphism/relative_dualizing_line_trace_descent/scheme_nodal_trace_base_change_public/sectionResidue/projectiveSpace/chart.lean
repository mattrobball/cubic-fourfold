module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.shear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinateClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Compute the class from one affine presentation of the entire section in a coordinate open. -/
theorem projectiveResidue_affineChart {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)))
    (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A))
    (hk : IsIso k)
    (hg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g))
    (ht : IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)))
    (hρ : IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g a k sq (structureSheafFrame k) t) :
    derivedSectionEvaluatesAtClass (projToSpec R M) _ n (projectiveSpaceTopCechClass n b)
      (structureSheafIdentityUnit _ ≫ (derivedPushforwardCompIso (𝟙 _) σ (projToSpec R M) hσ).hom.app _ ≫
        R[projToSpec R M].map ρ) := by
  obtain ⟨d, b', A₁, g₁, a₁, ha₁, k₁, sq₁, t₁, hd, hb, hk₁, hg₁, ht₁, hρ₁, hc⟩ :=
    projectiveResidue_coordinatePresentation n b σ hσ ρ j hj A g a k sq t hk hg ht hρ
  have hj' : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b' j)) := by
    rw [hb, hd, zero_smul, sub_zero]
    exact hj
  rw [← projectiveSpaceTopCechClass_shear n b j d b' hd hb]
  exact projectiveResidue_coordinateClass n b' σ hσ ρ j hj' A₁ g₁ a₁ k₁ sq₁ t₁ hk₁ hg₁ ht₁ hρ₁ hc

end HodgeAtoms
