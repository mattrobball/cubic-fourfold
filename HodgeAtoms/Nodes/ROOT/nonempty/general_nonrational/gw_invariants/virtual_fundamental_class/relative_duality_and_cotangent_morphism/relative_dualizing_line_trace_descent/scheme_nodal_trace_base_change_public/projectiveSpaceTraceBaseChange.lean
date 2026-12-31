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
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedSectionBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.topCechClassBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_normalized_trace_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace.evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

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
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The diagram chase behind the base change of a normalized trace. -/
theorem nodalNormalizedTrace_chase {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (Lg : 𝒞 ⥤ 𝒟)
    {o w : 𝒞} {o' m w' : 𝒟} (ξ : o ⟶ w) [IsIso ξ] (τ : w ⟶ o) (cn : Lg.obj o ≅ o')
    (B : Lg.obj w ⟶ m) (Θ : m ⟶ w') (τ' : w' ⟶ o') (ξ' : o' ⟶ w') (hs : ξ ≫ τ = 𝟙 o)
    (h : cn.inv ≫ Lg.map ξ ≫ B ≫ Θ = ξ') (hs' : ξ' ≫ τ' = 𝟙 o') :
    B ≫ Θ ≫ τ' = Lg.map τ ≫ cn.hom := by
  rw [← cancel_epi (Lg.map ξ), ← cancel_epi cn.inv, ← Lg.map_comp_assoc, hs]
  subst h
  simpa using hs'

/-- The normalized trace of projective space commutes with base change. -/
theorem projectiveSpaceNormalizedTrace_baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n))
    (τ : R[projToSpec R M].obj ((D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))) ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveSpaceNormalizedTrace n b τ) :
    ∃ τ' : R[projToSpec R' M'].obj ((D[Proj (homogeneousSubmodule R' M'), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))) ⟶ derivedStructureSheaf _,
      IsProjectiveSpaceNormalizedTrace n b' τ' ∧
      (derivedPushforwardBaseChange (projToSpec R M) (projToSpec R' M')
          (Spec.map (CommRingCat.ofHom φ)) (Proj.map ψ hψ) ⟨sqP.w⟩).app _ ≫
        R[projToSpec R' M'].map (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
          (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _))) ≫ τ' =
        L[Spec.map (CommRingCat.ofHom φ)].map τ ≫ can[Spec.map (CommRingCat.ofHom φ)] := by
  obtain ⟨τ', hτ'⟩ := projectiveSpaceNormalizedTrace_exists n b'
  refine ⟨τ', hτ', ?_⟩
  obtain ⟨hi, ξ, hξ, hs⟩ := IsProjectiveSpaceNormalizedTrace.exists_section n b τ hτ
  obtain ⟨-, ξ', hξ', hs'⟩ := IsProjectiveSpaceNormalizedTrace.exists_section n b' τ' hτ'
  have h1 := hξ.baseChange _ (projToSpec R' M') (Spec.map (CommRingCat.ofHom φ)) (Proj.map ψ hψ)
    ⟨sqP.w⟩ (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)) n
  have h2 := projectiveSpaceTopCechClass_baseChange n b b' φ ψ hψ hψb hψR sqP hθ
  have h3 := (Eq.mp (congrArg (fun c => derivedSectionEvaluatesAtClass _ _ n c _) h2) h1).unique hξ'
  have h4 : IsIso ξ := by
    rw [IsIso.eq_inv_of_inv_hom_id hs]
    infer_instance
  exact nodalNormalizedTrace_chase _ ξ τ (derivedPullbackStructureSheafIso _) _ _ τ' ξ' hs h3 hs'

end HodgeAtoms
