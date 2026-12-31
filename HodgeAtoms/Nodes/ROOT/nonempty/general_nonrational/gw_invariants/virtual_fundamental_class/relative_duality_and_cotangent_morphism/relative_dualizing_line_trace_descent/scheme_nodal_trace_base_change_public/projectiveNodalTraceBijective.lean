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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulDual.chartIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalUniversalTrace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.universalTraceCompare
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.QcqsPushforwardArbitraryTarget

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- A projectively normalized trace is universal. -/
theorem IsProjectiveNodalTrace.bijective {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (c : ℕ) (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f) (τ : E[C, f] ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveNodalTrace c basis f i hi τ) (K : DerivedCategory C.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun t : K ⟶
      (DerivedCategory.singleFunctor C.Modules (-1)).obj DualizingLine[f] => R[f].map t ≫ τ) := by
  obtain ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, cover, tests⟩ :=
    (isProjectiveNodalTrace_iff_koszulChart c basis f i hi τ).mp hτ
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace C := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  have hfin : Module.Finite R M := Module.Finite.of_basis basis
  have hp : IsProper (projToSpec R M) := inferInstance
  have : CompactSpace (Proj (homogeneousSubmodule R M)) :=
    QuasiCompact.compactSpace_of_compactSpace (projToSpec R M)
  have : QuasiSeparatedSpace (Proj (homogeneousSubmodule R M)) :=
    (quasiSeparated_iff_quasiSeparatedSpace (projToSpec R M)).mp inferInstance
  obtain ⟨M', hM', t₀, ht₀⟩ := exists_universalNodalTrace f
  have hL := schemeNodalDualizingLine_isInvertible (𝟙 _) f f (Category.comp_id f)
  obtain ⟨w, hw, hwκ⟩ := exists_map_comp_eq_of_universal f i (projToSpec R M) hi hL hM' t₀ ht₀ τP
    (IsProjectiveSpaceNormalizedTrace.bijective (c + 1) basis τP hP) κ τ hκ
  have hwi : IsIso w := by
    refine isIso_of_forall_exists_openImmersion w fun x => ?_
    obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, hx⟩ := cover x
    obtain ⟨-, hD', htr⟩ := (isNodalKoszulChart_iff c basis f i hi hr hs rank κ A r a k sq eE t).mp
      (tests A r a k sq eI eE t hreg hord)
    refine ⟨_, k, MorphismProperty.of_isPullback sq.flip ha, hx, ?_⟩
    obtain ⟨κ', hκ'⟩ := hwκ
    exact IsSchemeAffineKoszulTrace.isIso_pullback_map i _ M' _ hM' _ (κ' ≫ _) w
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hκ')) r hreg a k sq _ t htr
  exact bijective_of_map_comp_eq f t₀ ht₀ τ ((DerivedCategory.singleFunctor C.Modules (-1)).map w)
    inferInstance hw K hK

end HodgeAtoms
