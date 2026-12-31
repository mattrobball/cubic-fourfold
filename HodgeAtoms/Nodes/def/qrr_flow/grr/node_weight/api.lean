module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_character_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "Tw" => qrrFlowTwistingOperationTotal
local notation "BC" => qrrFlowGRRBranchClass
local notation "NC" => qrrFlowGRRNodeCap
local notation "NP" => qrrFlowGRRNodePowers
local notation "NW" => qrrFlowGRRNodeWeight
local notation "EI" => qrrFlowGRREvalImage
local notation "Idx" => qrrFlowGRRWeightedIndex
local notation "SM" => stableMapDMRealization
local notation "Homog" F:arg n:arg β:arg k:arg =>
  DirectSum.summand ℚ (fun d => rationalChowGroup (StackOver.X (stableMapDMRealization F n β)) d) k

theorem qrrFlowGRRNodeCap_lof (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : H₂(Y)) (i : Fin n) (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme))
    (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) (m : ℤ)
    (w : rationalChowGroup (SM Y n β).X m) :
    let b := schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    let ev := (evaluationProductMorphism Y n β).left
    let U := stackFiniteLocallyFree_pullback ev (stackFiniteLocallyFree_pullback b E)
    let hU := stackFiniteLocallyFree_pullback_rank ev _ r (stackFiniteLocallyFree_pullback_rank b E r hr)
    NC Y n β i E r hr l (DirectSum.lof ℚ ℤ _ m w) =
      DirectSum.lof ℚ ℤ _ _ ((dmStackChernCharacter _ (stableMapDMRealization_dm Y n β)).1
        U r hU l m w) := by
  intro b ev U hU
  unfold qrrFlowGRRNodeCap
  dsimp only
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

variable (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))

/-- The branch class is the descendant product on the total virtual class. -/
theorem qrrFlowGRRBranchClass_eq (b : Fin n → ℕ) :
    qrrFlowGRRBranchClass F n β b =
      ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
        (virtualFundamentalClass F n β).classes := by
  rfl

/-- The node cap, a Chern character total operation, commutes with every
total psi-power operation on the same stable-map stack. -/
theorem qrrFlowGRRNodeCap_commute_psiTotal (i : Fin n)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) (j : Fin n) (e : ℕ) :
    Commute (qrrFlowGRRNodeCap F n β i E r hr l) (stableMapPsiPowerTotal F n β j e) := by
  classical
  let M := stableMapDMRealization F n β
  let hY := stableMapDMRealization_dm F n β
  let A := fun d : ℤ => rationalChowGroup M.X d
  let Dsum := DirectSum ℤ A
  let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
  let G0 := stackFiniteLocallyFree_pullback p E
  let hG0 := stackFiniteLocallyFree_pullback_rank p E r hr
  let F' := stackFiniteLocallyFree_pullback (evaluationProductMorphism F n β).left G0
  let hF' := stackFiniteLocallyFree_pullback_rank (evaluationProductMorphism F n β).left G0 r hG0
  let idxOp (E' : StackFiniteLocallyFreeModule M.X) (r' : ℕ)
      (hE' : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E'.pullback x).rank t = r') (k0 : ℕ) : Module.End ℚ Dsum :=
    DirectSum.toModule ℚ ℤ Dsum fun m =>
      (DirectSum.lof ℚ ℤ A (m - (k0 : ℤ))).comp
        ((dmStackChernCharacter M hY).1 E' r' hE' k0 m)
  have hNCeq : qrrFlowGRRNodeCap F n β i E r hr l = idxOp F' r hF' l := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [show qrrFlowGRRNodeCap F n β i E r hr l
        (DirectSum.lof ℚ ℤ A m γ) =
      DirectSum.lof ℚ ℤ A (m - (l : ℤ))
        ((dmStackChernCharacter M hY).1 F' r hF' l m γ) from
      qrrFlowGRRNodeCap_lof F n β i E r hr l m γ]
    have h2 : idxOp F' r hF' l (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - (l : ℤ))
          ((dmStackChernCharacter M hY).1 F' r hF' l m γ) :=
      DirectSum.toModule_lof ℚ m γ
    exact h2.symm
  let L := stableMapPsiPowerCotangentModule F n β hY.1
    (chosenStableMapMarkedCotangentPresentation F n β hY.1) j
  haveI hLinv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) L :=
    stableMapPsiPowerCotangentModule_isInvertible F n β hY.1
      (chosenStableMapMarkedCotangentPresentation F n β hY.1) j
  obtain ⟨G, hGrank, hGiso⟩ := stackFiniteLocallyFree_ofEtale_rank_one hY.1 L
  let eG : stackFiniteLocallyFree_toEtale G ≅ L := hGiso.some
  have hGinv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale G) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} eG.symm
  letI := hGinv
  let S_G := idxOp G 1 hGrank 1
  have hchar : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
      (dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ =
        chernOperationsDMStacks M hY G 1 hGrank 1 m γ := by
    intro m γ
    haveI : IsMulCommutative (Algebra.adjoin ℚ
        (Set.range fun i : Fin 1 => chernOperationTotal M hY G 1 hGrank (i + 1))) := by
      apply Algebra.isMulCommutative_adjoin ℚ
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact (chernOperationTotal_commute M hY G G 1 1 hGrank hGrank
        (a + 1) (b + 1)).eq
    rw [(dmStackChernCharacter_def M hY).1 G 1 hGrank 1 m]
    rw [TauCeti.chernCharacterPolynomial_one_right]
    rw [chernPolynomialOperation_apply]
    simp only [MvPolynomial.aeval_X]
    change DirectSum.component ℚ ℤ A (m - ((1 : ℕ) : ℤ))
      (chernOperationTotal M hY G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ)) =
      chernOperationsDMStacks M hY G 1 hGrank 1 m γ
    rw [chernOperationTotal_lof, DirectSum.component.lof_self]
  have hSG_eq : S_G = chernOperationTotal M hY G 1 hGrank 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    change idxOp G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ) =
      chernOperationTotal M hY G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ)
    rw [show idxOp G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - ((1 : ℕ) : ℤ))
          ((dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ) from
      DirectSum.toModule_lof ℚ m γ]
    rw [chernOperationTotal_lof, hchar]
  have hcomm : Commute (idxOp F' r hF' l) S_G := by
    have hS : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
        idxOp F' r hF' l (DirectSum.lof ℚ ℤ A m γ) =
          DirectSum.lof ℚ ℤ A (m - (l : ℤ))
            ((dmStackChernCharacter M hY).1 F' r hF' l m γ) :=
      fun m γ => DirectSum.toModule_lof ℚ m γ
    have hT : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
        S_G (DirectSum.lof ℚ ℤ A m γ) =
          DirectSum.lof ℚ ℤ A (m - ((1 : ℕ) : ℤ))
            ((dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ) :=
      fun m γ => DirectSum.toModule_lof ℚ m γ
    exact dmStackChernCharacter_total_commute M hY F' G r 1 hF' hGrank l 1
      (idxOp F' r hF' l) S_G hS hT
  have hP_eq : stableMapPsiPowerTotal F n β j e = S_G ^ e := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    have hP_lof : stableMapPsiPowerTotal F n β j e (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - (e : ℤ)) (stableMapPsiPower F n β j e m γ) :=
      stableMapPsiPowerTotal_lof F n β j e m γ
    have hpow : S_G ^ e = (chernOperationTotal M hY G 1 hGrank 1) ^ e := by
      rw [hSG_eq]
    simp only [LinearMap.comp_apply]
    rw [hP_lof, hpow, chernOperationTotal_pow_apply M hY G hGrank e m γ]
    congr 1
    have hpsi := stableMapPsiPower_eq.{0, 0} F n β hY.1 j e m
    exact (LinearMap.congr_fun hpsi γ).trans
      (LinearMap.congr_fun
        (firstChernChowOperationIter_iso_congr M hY L
          (stackFiniteLocallyFree_toEtale G) eG.symm e m) γ)
  rw [hNCeq, hP_eq]
  exact hcomm.pow_right e

end HodgeAtoms
