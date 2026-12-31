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
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalLineClosedImmersionBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceCompositeEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulCoverBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.nodalKoszulChartChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.nodalKoszulMapExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_normalized_trace_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveSpaceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveSpaceTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.compositeBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.closedImmersionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.affineBaseChangeChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChartBaseChange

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

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The projectively normalized trace of a nodal family commutes with base change of the ring. -/
theorem IsProjectiveNodalTrace.baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n))
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    {C' : Scheme.{u}} (f' : C' ⟶ Spec (CommRingCat.of R')) [PrestableFamily f']
    (i' : C' ⟶ Proj (homogeneousSubmodule R' M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R' M' = f') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
    (sqi : IsPullback g' i' i (Proj.map ψ hψ))
    (τ : E[C, f] ⟶ derivedStructureSheaf _) (τ' : E[C', f'] ⟶ derivedStructureSheaf _)
    (hrel : Rel[sq, Spec.map (CommRingCat.ofHom φ), τ, τ'])
    (hτ : IsProjectiveNodalTrace c b f i hi τ) : IsProjectiveNodalTrace c b' f' i' hi' τ' := by
  obtain ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, hcov, htest⟩ :=
    (isProjectiveNodalTrace_iff_koszulChart c b f i hi τ).mp hτ
  obtain ⟨hr', hs', rank', hΩ', hD', -⟩ := exists_nodalKoszulMap c b' f' i' hi'
  obtain ⟨τP', hP', hN⟩ := projectiveSpaceNormalizedTrace_baseChange (c + 1) b b' φ ψ hψ hψb hψR
    sqP hθ τP hP
  have hBC : IsIso ((derivedPushforwardBaseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩).app
      ((D[C, -1]).obj DualizingLine[f])) := by
    have : Module.Finite R M := Module.Finite.of_basis b
    have : Module.Finite R' M' := Module.Finite.of_basis b'
    have : Smooth (projToSpec R M) := hs.smooth
    exact isIso_derivedPushforwardBaseChange_nodalLine f i _ hi f' i' _ _ _ g' sqi sqP
  have hΛ : IsIso (nodalShiftedLineMap sq) := by
    rw [nodalShiftedLineMap_eq]
    exact nodalLineShiftIsIso f g' _
  obtain ⟨κ', hκ'⟩ := exists_directImageMap_baseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩ κ
    (nodalShiftedLineMap sq) (isSchemeAffinePullSingle (Proj.map ψ hψ) (-((c + 1 : ℕ) : ℤ))
        (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _))) hBC hΛ
  have hcov2 := IsNodalKoszulChart.exists_cover_baseChange c b b' φ ψ hψ hψb hψR sqP hθ f i hi f' i'
    hi' g' sq sqi hr hs rank κ hr' hs' rank' κ' hκ' hBC hD' hΩ' (fun x => by
      obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, hx⟩ := hcov x
      exact ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, htest A r a k sq eI eE t hreg hord, hx⟩)
  refine (isProjectiveNodalTrace_iff_koszulChart c b' f' i' hi' τ').mpr
    ⟨τP', hP', hr', hs', rank', hΩ', hD', κ', ?_, ?_, ?_⟩
  · exact nodalTrace_eq_composite f i _ hi f' i' _ hi' _ _ g' sq ⟨sqi.w⟩ ⟨sqP.w⟩ κ τP κ' τP' _ hκ' hN
      τ τ' hrel hκ
  · intro x
    obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, -, hx⟩ := hcov2 x
    exact ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, hx⟩
  · intro A r a _ k _ sq eI eE t hreg hord
    exact IsNodalKoszulChart.of_cover c b' f' i' hi' hr' hs' rank' κ' hcov2 A r a k sq eI eE t hreg hord

end HodgeAtoms
