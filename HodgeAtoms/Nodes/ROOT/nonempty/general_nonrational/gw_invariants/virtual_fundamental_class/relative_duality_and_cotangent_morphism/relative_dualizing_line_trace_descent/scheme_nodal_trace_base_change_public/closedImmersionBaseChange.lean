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
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChangeIsIso
import StacksFrontier.AlgebraicGeometry.Intersection.ProductTorIndependence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks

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

/-- Derived base change for a morphism `i : C → P` over `S`, with `C` and `P` flat over `S`, along
a base change of `S`. -/
theorem isIso_derivedPushforwardBaseChange_of_flat_comp {C P S C' P' S' : Scheme.{u}}
    (i : C ⟶ P) (p : P ⟶ S) (i' : C' ⟶ P') (p' : P' ⟶ S') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    [QuasiCompact i] [QuasiSeparated i] [Flat p] [Flat (i ≫ p)]
    [CompactSpace C] [QuasiSeparatedSpace C] [CompactSpace P] [QuasiSeparatedSpace P]
    [CompactSpace C'] [QuasiSeparatedSpace C'] [CompactSpace P'] [QuasiSeparatedSpace P']
    (sqi : IsPullback g' i' i h) (sqp : IsPullback h p' p g) (K : DerivedCategory C.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor C.Modules j).obj K).IsQuasicoherent) :
    IsIso ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app K) := by
  have h0 := (Stacks.AlgebraicGeometry.torIndependent_pullback_fst_of_flat g p i).iso_left
    sqp.isoPullback
  rw [sqp.isoPullback_hom_fst] at h0
  apply schemeDerivedPushforwardBaseChange_isIso_of_stacks i h g' i' sqi.w K
  exact Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sqi h0.symm K hK

end HodgeAtoms
