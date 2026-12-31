module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.contract_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.«def».qrr_flow.grr.universal_atlas
import HodgeAtoms.Nodes.«def».qrr_flow.grr.transport.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.with_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- The actual first-mark forgetting map intertwines the virtual index
characters on the two stable-map stacks in every homogeneous degree. -/
theorem qrrFlowGRRForgetIndex (stable : β ≠ 0 ∨ 3 ≤ n)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    let f := (actualStabilizationStableRange Y n β stable).2.val.2.1
    let hM := stableMapDMRealization_dm Y n β
    let hN := stableMapDMRealization_dm Y (n+1) β
    ∀ (hf : IsProperMorphismDMStacks hN hM f) (j : ℕ) (m : ℤ)
      (x : rationalChowGroup (stableMapDMRealization Y (n+1) β).X m),
    chowProperPushforward ℂ (m - (j : ℤ)) hN hM f hf
      (stableMapIndexChernCharacter (n+1) β V hV j m x) =
      stableMapIndexChernCharacter n β V hV j m (chowProperPushforward ℂ m hN hM f hf x) := by
  intro f hM hN hf j m x
  let goal := chowProperPushforward ℂ (m - (j : ℤ)) hN hM f hf
      (stableMapIndexChernCharacter (n+1) β V hV j m x) =
      stableMapIndexChernCharacter n β V hV j m (chowProperPushforward ℂ m hN hM f hf x)
  have geo := stableMapUniversalSquareWith_geometry_of_pred
    (stableMapForgettingWithContraction Y n β stable (stableMapForgettingGeometry Y n β stable))
  refine stableMapUniversalSquareWith_extra_elim (some (fun {_ _} _ _ => goal))
    (stableMapUniversalSquareWith_elimComparison geo ?_) (fun _ _ a => a)
  intro B C p q _ _ _ ho _
  obtain ⟨inner,_,_,models⟩ := ho
  have geo' := stableMapUniversalSquareWith_geometry_of_pred inner
  refine stableMapUniversalSquareWith_extra_elim (some (fun {_ _} _ _ => goal))
    (stableMapUniversalSquareWith_elimComparison geo' ?_) (fun _ _ a => a)
  intro B' C' p' q' _ _ _ hn _
  obtain ⟨H,_,_,models'⟩ := hn
  obtain ⟨old,new,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,P,Q,hP,hQ,k₀,k₁,t₀,t₁,ρ,
    ⟨sq₀⟩,⟨sq₁⟩,⟨base⟩,⟨top⟩,hu⟩ := H
  obtain ⟨hp,hflat⟩ := nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p q)
    old.hU old.hM old.hc
  have fib := universalStableMapLift_genusZeroFibres Y n β p q old.hM old.hU
    old.h old.F old.valid.1 old.hc
  let U : StableMapUniversalCurve Y n β :=
    ⟨_,_,p,q,old.h,old.F,old.valid.1,old.hU,hp,hflat,fib⟩
  obtain ⟨hp',hflat'⟩ := nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p' q')
    new.hU new.hM new.hc
  have fib' := universalStableMapLift_genusZeroFibres Y (n+1) β p' q' new.hM new.hU
    new.h new.F new.valid.1 new.hc
  let T : StableMapUniversalCurve Y (n+1) β :=
    ⟨_,_,p',q',new.h,new.F,new.valid.1,new.hU,hp',hflat',fib'⟩
  obtain ⟨A,ea,sa⟩ := qrrFlowGRRChartOfSchemeModels U models
  obtain ⟨A',eb,sb⟩ := qrrFlowGRRChartOfSchemeModels T models'
  exact qrrFlowGRRContractIndex U T A A' ea sa eb sb f hf hP hQ sq₀ sq₁ ρ base top
    (fun W hW => hu W hW 0) V hV j m x

/-- First-mark forgetting commutes with every coefficient of the full
twisting operation on arbitrary inhomogeneous rational Chow classes. -/
theorem qrrFlowGRRForgetTwist (stable : β ≠ 0 ∨ 3 ≤ n)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    let f := (actualStabilizationStableRange Y n β stable).2.val.2.1
    let hM := stableMapDMRealization_dm Y n β
    let hN := stableMapDMRealization_dm Y (n+1) β
    ∀ (hf : IsProperMorphismDMStacks hN hM f),
    let T : CH[stableMapDMRealization Y (n+1) β] →ₗ[ℚ] CH[stableMapDMRealization Y n β] :=
      DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ m).comp
        (chowProperPushforward ℂ m hN hM f hf)
    ∀ (r j : ℕ) x, T (((qrrFlowTwistingOperationTotal (n+1) β W hW V j).coeff r).val x) =
      ((qrrFlowTwistingOperationTotal n β W hW V j).coeff r).val (T x) := by
  intro f hM hN hf T
  refine qrrFlowGRRTwistTransport (n+1) n β hW V T ?_
  intro α k _
  let D := (normalChartEtaleModule Y.scheme).obj (V α).obj
  let hD := SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V α)
  have h : T.comp (stableMapIndexChernCharacterTotal (n+1) β D hD k) =
      (stableMapIndexChernCharacterTotal n β D hD k).comp T := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro x
    dsimp only [T, LinearMap.comp_apply]
    rw [stableMapIndexChernCharacterTotal_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
      DirectSum.toModule_lof, LinearMap.comp_apply, stableMapIndexChernCharacterTotal_lof,
      qrrFlowGRRForgetIndex stable D hD hf]
  exact fun x => LinearMap.congr_fun h x

end HodgeAtoms.Stack
