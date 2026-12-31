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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_atlas
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_contraction_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_marked_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
/-- The contraction differential along the surviving marking pulls back to the differential of the contraction of the classified family, up to isomorphism of arrows. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_family_derivative"]
theorem forgettingCartier_family_derivative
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
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack S) (stableMapDMRealization Y (n+1) β).X)
      (g : S ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      Nonempty ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ SliceExtension.mk (F := Mn1) g η) →
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj
      let a := d.2.2.2 (Over.mk g) η
      let hS := schemeStack_isDeligneMumford S
      let hF := schemeStack_isDeligneMumford F.curve.total
      let hG := schemeStack_isDeligneMumford G.curve.total
      ∃ D, DmRelativeDifferentialOnSections hS hG hS hF
        (schemeStackMap G.curve.toBase) (schemeStackMap F.curve.toBase) (schemeStackMap a) D ∧
        Nonempty (Arrow.mk ((dmModulePullback q hN.1 hS).map f) ≅
          Arrow.mk ((dmModulePullback (schemeStackMap (F.curve.marking i.succ)) hF hS).map D)) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro B U U' d p r A ρ θρ hρ R hR δ hδ f N S q g η hq F G a hS hF hG
  obtain ⟨L,v,w,hv,hw,⟨e⟩,⟨m⟩⟩ :=
    forgettingCartier_contraction_chart Y n β hStable i hM hN ρ θρ hρ R hR S q g η hq
  obtain ⟨ha,-⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β hStable).2.2.2
    (Over.mk g) η
  have hbase : a ≫ G.curve.toBase = F.curve.toBase ≫ 𝟙 S :=
    ha.trans (Category.comp_id _).symm
  let ca : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack F.curve.total).toSchPseudofunctor)
      (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap a).vcomp (schemeStackMap G.curve.toBase))
      ((schemeStackMap F.curve.toBase).vcomp (schemeStackMap (𝟙 S))) :=
    eqToIso ((schemeStackMap_comp_eq a G.curve.toBase).symm.trans
    ((congrArg schemeStackMap hbase).trans (schemeStackMap_comp_eq F.curve.toBase (𝟙 S))))
  obtain ⟨D,hD,-⟩ := dmRelativeDifferentialOnSquare hS hG hS hF
    (schemeStackMap G.curve.toBase) (schemeStackMap F.curve.toBase)
    (schemeStackMap a) (schemeStackMap (𝟙 S)) ca
  refine ⟨D,hD,?_⟩
  obtain ⟨ev,hev,-⟩ := dmRelativeDifferentialBaseChange hN.1 r.hU hS hF r.π
    (schemeStackMap F.curve.toBase) q v hv
  obtain ⟨ew,hew,-⟩ := dmRelativeDifferentialBaseChange hM.1 p.hU hS hG p.π
    (schemeStackMap G.curve.toBase) L w hw
  obtain ⟨cw⟩ := IsTwoCartesian.twoCell hw
  apply forgettingCartier_marked_arrow hN.1 r.hU hS hF (r.σ i.succ) q
    (schemeStackMap (F.curve.marking i.succ)) v m.symm δ D
  exact forgettingCartier_differential_composite hS hN.1 hM.1 hF r.hU p.hU
    (schemeStackMap F.curve.toBase) r.π hS hG (schemeStackMap G.curve.toBase) p.π
    e (Bicategory.whiskerRightIso (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{0}) e p.π ≪≫ pasteSquareCells cw ca) hev hδ hD hew

end HodgeAtoms.Stack
