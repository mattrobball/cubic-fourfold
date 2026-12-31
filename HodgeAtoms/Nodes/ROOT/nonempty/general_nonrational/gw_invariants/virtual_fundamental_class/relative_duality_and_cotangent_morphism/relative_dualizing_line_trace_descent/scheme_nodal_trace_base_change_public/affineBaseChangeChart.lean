module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- Along an affine base change, the preimage of an affine open is an affine open. -/
theorem exists_affine_baseChange_chart {S S' P P' : Scheme.{u}} {g : S' ⟶ S} [IsAffineHom g]
    {h : P' ⟶ P} {p' : P' ⟶ S'} {p : P ⟶ S} (sq : IsPullback h p' p g) {A : CommRingCat.{u}}
    (a : Spec A ⟶ P) [IsOpenImmersion a] :
    ∃ (A' : CommRingCat.{u}) (a' : Spec A' ⟶ P') (χ : A ⟶ A') (_ : IsOpenImmersion a'),
      IsPullback a' (Spec.map χ) h a := by
  have hh : IsAffineHom h := MorphismProperty.of_isPullback sq.flip inferInstance
  have hY : IsAffine (Limits.pullback h a) := isAffine_of_isAffineHom (Limits.pullback.snd h a)
  let Y := Limits.pullback h a
  have s := (IsPullback.of_hasPullback h a)
  have s' : IsPullback (Y.isoSpec.inv ≫ Limits.pullback.fst h a)
      (Y.isoSpec.inv ≫ Limits.pullback.snd h a) h a :=
    IsPullback.of_iso s Y.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  refine ⟨_, Y.isoSpec.inv ≫ Limits.pullback.fst h a,
    Spec.preimage (Y.isoSpec.inv ≫ Limits.pullback.snd h a), inferInstance, ?_⟩
  rw [Spec.map_preimage]
  exact s'

end HodgeAtoms
