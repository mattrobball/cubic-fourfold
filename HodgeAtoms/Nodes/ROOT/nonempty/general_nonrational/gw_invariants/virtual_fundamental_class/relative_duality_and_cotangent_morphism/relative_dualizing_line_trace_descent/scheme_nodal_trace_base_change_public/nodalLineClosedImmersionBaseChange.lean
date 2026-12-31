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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.closedImmersionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible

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

set_option quotPrecheck false
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- Derived base change for a nodal family in a proper flat scheme, at the nodal line. -/
theorem isIso_derivedPushforwardBaseChange_nodalLine {C P S C' P' S' : Scheme.{u}}
    (f : C ⟶ S) [PrestableFamily f] (i : C ⟶ P) (p : P ⟶ S) (hf : i ≫ p = f)
    (f' : C' ⟶ S') [PrestableFamily f'] (i' : C' ⟶ P') (p' : P' ⟶ S') (g : S' ⟶ S) (h : P' ⟶ P)
    (g' : C' ⟶ C) [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace S'] [QuasiSeparatedSpace S']
    [Flat p] [IsProper p] [IsProper p']
    (sqi : IsPullback g' i' i h) (sqp : IsPullback h p' p g) :
    IsIso ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app
      ((D[C, -1]).obj DualizingLine[f])) := by
  obtain ⟨_, _⟩ := nodalTotalSpace_compact f
  obtain ⟨_, _⟩ := nodalTotalSpace_compact f'
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated p
  have : CompactSpace P' := QuasiCompact.compactSpace_of_compactSpace p'
  have : QuasiSeparatedSpace P' := quasiSeparatedSpace_of_quasiSeparated p'
  have : Flat (i ≫ p) := by rw [hf]; infer_instance
  have hq : (DualizingLine[f]).IsQuasicoherent := by
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C DualizingLine[f] :=
      schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
    have := TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := DualizingLine[f])
    infer_instance
  exact isIso_derivedPushforwardBaseChange_of_flat_comp i p i' p' g h g' sqi sqp _
    (Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree _ hq (-1))

end HodgeAtoms
