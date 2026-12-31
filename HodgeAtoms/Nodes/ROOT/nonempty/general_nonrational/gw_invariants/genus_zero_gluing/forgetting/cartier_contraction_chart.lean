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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.fibre_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
public section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
/-- The family contraction computes the universal contraction on total
schemes and the new family chart carries the surviving marking. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_contraction_chart"]
theorem forgettingCartier_contraction_chart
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
    let Mn1 := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack S) (stableMapDMRealization Y (n+1) β).X)
      (g : S ⟶ Spec (.of ℂ)) (η : Mn1.obj ⟨op (Over.mk g)⟩),
      Nonempty ((q.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ SliceExtension.mk (F := Mn1) g η) →
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op (Over.mk g)⟩).toFunctor.obj η).obj.of.obj
      let a := d.2.2.2 (Over.mk g) η
      ∃ (L : StackInGroupoids.Hom (schemeStack S) (stableMapDMRealization Y n β).X)
        (v : StackInGroupoids.Hom (schemeStack F.curve.total) r.U)
        (w : StackInGroupoids.Hom (schemeStack G.curve.total) p.U),
        IsTwoCartesian v (schemeStackMap F.curve.toBase) r.π q ∧
        IsTwoCartesian w (schemeStackMap G.curve.toBase) p.π L ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack F.curve.total).toSchPseudofunctor)
          (G := p.U.toSchPseudofunctor)) (v.vcomp R) ((schemeStackMap a).vcomp w)) ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack S).toSchPseudofunctor)
          (G := r.U.toSchPseudofunctor)) ((schemeStackMap (F.curve.marking i.succ)).vcomp v)
          (q.vcomp (r.σ i.succ))) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro B U U' d p r A ρ θρ hρ R hR N S q g η hq F G a
  let C := Over.mk g
  let ξ := (d.1.app ⟨op C⟩).toFunctor.obj η
  let M := (degreeStableMapProperty Y n β).fullsubcategory
  let E := StackInGroupoids.yonedaEquiv S (stableMapDMRealization Y n β).X
  let L := E.inverse.obj (SliceExtension.mk (F := M) g ξ)
  obtain ⟨v,hv,pv,mv⟩ := stableMap_curve_chart_point Y (n+1) β C hN.1 r q η hq
  obtain ⟨w,hw,pw,-⟩ := stableMap_curve_chart_point Y n β C hM.1 p L ξ
    ⟨E.counitIso.app (SliceExtension.mk (F := M) g ξ)⟩
  refine ⟨L,v,w,hv,hw,?_,mv i.succ⟩
  let T := Over.mk (F.curve.toBase ≫ g)
  let b : T ⟶ C := Over.homMk F.curve.toBase rfl
  obtain ⟨x,φ,ψ,hx,hy⟩ :=
    forgettingCartier_diagonal_section Y n β hStable ρ θρ hρ C η
  let y := (ρ.app ⟨op T⟩).toFunctor.obj x
  have ax := pv T b x φ
  have ay := pw T b y ψ
  dsimp only at ax ay
  erw [hx] at ax
  erw [hy] at ay
  obtain ⟨ex⟩ := ax
  obtain ⟨ey⟩ := ay
  obtain ⟨sq⟩ := slicePresentation_fibre_square r.isSliceInclusion_iU p.isSliceInclusion_iU
    r.eU p.eU ρ R T.left T.hom hR.some
  have ha : ((schemeStackMap a).app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩ =
      ⟨⟨a⟩⟩ := by
    rw [schemeStackMap_def]
    change ULift.up (Discrete.mk (𝟙 T.left ≫ a)) = _
    rw [Category.id_comp]
  refine ⟨(StackInGroupoids.yonedaEquiv T.left p.U).functor.preimageIso ?_⟩
  exact (R.app ⟨op T.left⟩).toFunctor.mapIso ex ≪≫ sq.app x ≪≫ ey.symm ≪≫
    (w.app ⟨op T.left⟩).toFunctor.mapIso (eqToIso ha.symm)

end HodgeAtoms.Stack
