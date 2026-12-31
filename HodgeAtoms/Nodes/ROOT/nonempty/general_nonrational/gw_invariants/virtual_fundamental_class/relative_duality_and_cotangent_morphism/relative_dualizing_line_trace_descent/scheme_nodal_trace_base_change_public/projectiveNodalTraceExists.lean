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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.nodalKoszulChartChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.nodalKoszulMapExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_normalized_trace_exists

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

/-- Every projectively embedded nodal family over an affine base has a projectively normalized
trace. -/
theorem exists_isProjectiveNodalTrace {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (c : ℕ) (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f) :
    ∃ τ : E[C, f] ⟶ derivedStructureSheaf _, IsProjectiveNodalTrace c basis f i hi τ := by
  obtain ⟨hr, hs, rank, hΩ, hD, κ, hκ⟩ := exists_nodalKoszulMap c basis f i hi
  obtain ⟨τP, hP⟩ := projectiveSpaceNormalizedTrace_exists (c + 1) basis
  refine ⟨_, (isProjectiveNodalTrace_iff_koszulChart c basis f i hi _).mpr
    ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, rfl, ?_, ?_⟩⟩
  · intro x
    obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, -, hx⟩ := hκ x
    exact ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, hx⟩
  · intro A r a _ k _ sq eI eE t hreg hord
    exact IsNodalKoszulChart.of_cover c basis f i hi hr hs rank κ hκ A r a k sq eI eE t hreg hord

end HodgeAtoms
