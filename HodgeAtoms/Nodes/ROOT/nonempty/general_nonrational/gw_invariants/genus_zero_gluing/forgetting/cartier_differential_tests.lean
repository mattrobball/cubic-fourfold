module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_local_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_local_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_marked_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- The contraction differential restricted to the surviving section is injective. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_differential_mono"]
theorem forgettingCartier_differential_mono
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hN : IsSeparatedDMFiniteType (stableMapDMRealization Y (n+1) β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let U := (universalCurveEvaluationsAndForgetting Y n β).1
    let U' := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
    let r := chosenStableMapMarkedCotangentPresentation Y (n+1) β hN.1
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∀ (ρ : U'.1 ⟶ U.1) (θρ : ρ ≫ U.2 ≅ U'.2 ≫ liftStrongTrans.{1} d.1),
      (∀ (T : B) (x : U'.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ d.2.2.2 T x.fst) →
      ∀ R : r.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
      Nonempty ((r.iU ≫ A.whiskerLeft r.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      ∀ δ, DmRelativeDifferentialOnSections hM.1 p.hU hN.1 r.hU p.π r.π R δ →
      let f := (dmModulePullback (r.σ i.succ) r.hU hN.1).map δ
      Mono f := by
  intro B U U' d p r A ρ θρ hρ R hR δ hδ f
  obtain ⟨σ, τ, he, hc⟩ := forgettingMarkedSection_exists Y n β hStable i
  let s : ForgettingMarkedSection Y n β hStable i := ⟨τ, σ, he, hc⟩
  have hl := forgettingCartier_marked_local Y n β hStable i hM hN ρ θρ hρ R hR δ hδ s
  refine forgettingCartier_local_mono hN.1 f ?_
  intro W q hq u
  obtain ⟨V, b, hb, hu, hm, hz⟩ := hl W q hq u
  exact ⟨V, b, hb, hu, hm⟩

/-- The pulled differential vanishes exactly over the marked bubble section. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_differential_zero"]
theorem forgettingCartier_differential_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hN : IsSeparatedDMFiniteType (stableMapDMRealization Y (n+1) β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let U := (universalCurveEvaluationsAndForgetting Y n β).1
    let U' := (universalCurveEvaluationsAndForgetting Y (n + 1) β).1
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
    let r := chosenStableMapMarkedCotangentPresentation Y (n+1) β hN.1
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∀ (ρ : U'.1 ⟶ U.1) (θρ : ρ ≫ U.2 ≅ U'.2 ≫ liftStrongTrans.{1} d.1),
      (∀ (T : B) (x : U'.1.obj ⟨op T⟩),
        let y := (ρ.app ⟨op T⟩).toFunctor.obj x
        let secX : T.left ⟶ x.fst.obj.of.obj.curve.total :=
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let secY : T.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θρCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op T⟩).toFunctor.obj x.fst).obj.of.obj.curve.total :=
          ((θρ.hom.as.app ⟨op T⟩).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom
        secY ≫ θρCurve = secX ≫ d.2.2.2 T x.fst) →
      ∀ R : r.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
      Nonempty ((r.iU ≫ A.whiskerLeft r.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      ∀ δ, DmRelativeDifferentialOnSections hM.1 p.hU hN.1 r.hU p.π r.π R δ →
      let f := (dmModulePullback (r.σ i.succ) r.hU hN.1).map δ
      ∀ (s : ForgettingMarkedSection Y n β hStable i)
        (T : Scheme.{0}) (x : (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor.obj ⟨op T⟩),
        (dmModulePullback (projectiveBundlePoint
          (⟨T,x⟩ : (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor.CoGrothendieck))
          hN.1 (schemeStack_isDeligneMumford T)).map f = 0 ↔
          ∃ y : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((s.hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
  intro B U U' d p r A ρ θρ hρ R hR δ hδ f s
  have hsec (j : Fin n) : Nonempty (ForgettingMarkedSection Y n β hStable j) := by
    obtain ⟨σ, τ, he, hc⟩ := forgettingMarkedSection_exists Y n β hStable j
    exact ⟨τ, σ, he, hc⟩
  let S := Function.update (fun j => Classical.choice (hsec j)) i s
  have hc : IsClosedImmersion (S i).hom.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff 1 _).mp
      ((forgettingSectionDivisors Y n β hStable S hM hN).2.1 i)).1
  rw [show S i = s from Function.update_self ..] at hc
  have hl := forgettingCartier_marked_local Y n β hStable i hM hN ρ θρ hρ R hR δ hδ s
  refine forgettingCartier_local_zero hN.1 hM.1 s.hom.left hc f ?_
  intro W q hq u
  obtain ⟨V, b, hb, hu, hm, hz⟩ := hl W q hq u
  exact ⟨V, b, hb, hu, hz⟩

end HodgeAtoms.Stack
