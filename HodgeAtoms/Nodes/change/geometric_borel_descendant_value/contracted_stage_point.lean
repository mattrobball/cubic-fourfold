module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_along
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_fiber_const
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.eval.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_scheme_eval
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point_eq
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.marked_torsor_comparison

/-! # Agreement of insertion projections on the evaluation image of a contracted Borel stage -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

private theorem over_eqToHom_left_symm_comp {S : Scheme} {A : Over S} {Z : Scheme}
    (h : A = Over.mk (𝟙 S)) (f : S ⟶ Z) :
    (eqToHom h.symm).left ≫
      eqToHom (congrArg (fun U : Over S => U.left) h) ≫ f = f := by
  cases h
  simp

private theorem scheme_eval_calc {C : Type*} [Category* C]
    {A B D E F : C} (g : A ⟶ B) (s : B ⟶ D) (m : D ⟶ E) (f₁ : D ⟶ F) (f₂ : E ⟶ F)
    {lhs rhs : A ⟶ F}
    (h1 : lhs = g ≫ (s ≫ f₁)) (h2 : f₁ = m ≫ f₂) (h3 : rhs = ((g ≫ s) ≫ m) ≫ f₂) :
    lhs = rhs := by
  rw [h1, h2, h3, Category.assoc, Category.assoc]

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance high] SubMulAction.mulAction
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Under an isomorphism `eW : wZ ≅ (stackActionQuotientTotalMap T (α k)).obj wX`, evaluating the
chart morphism `fC` at a section transporting to `t₀` gives the `k`-th marked point of the
stable map `ξ` obtained by evaluating `wX` at `t₀`. -/
private theorem stage_pr_fC_eq_mark
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (k : Fin n) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let Xs := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
    let αk := stableMapChowEvaluation Y T hT n β (𝟙 T) k
    let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (wX : StackActionQuotientTotal T Xs.action)
      (wZ : StackActionQuotientTotal T Z.action)
      (eW : wZ ≅ (stackActionQuotientTotalMap T αk).obj wX)
      (hwbase : wZ.base.base = Over.mk (𝟙 S))
      (sec : wZ.base.base ⟶ Efunc.obj wZ.base)
      (t₀ : Over.mk (𝟙 S) ⟶ Efunc.obj wX.base)
      (_ : (eqToHom hwbase.symm ≫ sec) ≫ Efunc.map eW.hom.base = t₀),
      let yC : Z.stack.val.obj ⟨op wZ.base.base⟩ :=
        coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj wZ.base) wZ.base.base
          sec wZ.fiber
      let fMix : wZ.base.base ⟶ Y.over :=
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op wZ.base.base⟩) rep)).toFunctor.obj yC).down.as
      let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩ :=
        coherentEquivariantMap_at T Xs.action ((torsorTotalSpace T).obj wX.base) (Over.mk (𝟙 S))
          t₀ wX.fiber
      (eqToHom hwbase.symm ≫ fMix : ComplexPoint Y.over) = markedMapMark n k ξ.obj := by
  intro hT Xs Z αk Efunc rep wX wZ eW hwbase sec t₀ htk yC fMix ξ
  let _ := degreeStableMapProperty_isClosed Y n β
  have hZact := schemeActionEquivariantChowStack_id_action_action (R := ℂ) (r := 1) Y.over
  obtain ⟨evMap, hev_at, hev_hom, hev_precomp⟩ :=
    coherentEquivariantMap_at_scheme_eval_exists T Y.over Z.action rep hZact
  let Q₁ := (torsorTotalSpace T).obj wZ.base
  let Q₂ := (torsorTotalSpace T).obj wX.base
  let mQ : Q₁ ⟶ Q₂ := (torsorTotalSpace T).map eW.hom.base
  let fX : CoherentEquivariantMaps T Z.action Q₂ :=
    ((stackActionQuotientTotalMap T αk).obj wX).fiber
  have h1 : (eqToHom hwbase.symm ≫ fMix : ComplexPoint Y.over) =
      eqToHom hwbase.symm ≫ (sec ≫ (evMap wZ.fiber).hom) :=
    congrArg (eqToHom hwbase.symm ≫ ·) (hev_at wZ.base.base sec wZ.fiber)
  have h2 : (evMap wZ.fiber).hom = mQ.hom ≫ (evMap fX).hom :=
    congrArg CategoryTheory.Mod.Hom.hom ((hev_hom eW.hom.fiber).trans (hev_precomp mQ fX))
  have h3 : ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op (Over.mk (𝟙 S))⟩) rep)).toFunctor.obj
      (coherentEquivariantMap_at T Z.action Q₂ (Over.mk (𝟙 S)) t₀ fX)).down.as =
      ((eqToHom hwbase.symm ≫ sec) ≫ mQ.hom) ≫ (evMap fX).hom :=
    (hev_at (Over.mk (𝟙 S)) t₀ fX).trans (congrArg (· ≫ (evMap fX).hom) htk.symm)
  have hstep : (eqToHom hwbase.symm ≫ fMix : ComplexPoint Y.over) =
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op (Over.mk (𝟙 S))⟩) rep)).toFunctor.obj
      (coherentEquivariantMap_at T Z.action Q₂ (Over.mk (𝟙 S)) t₀ fX)).down.as :=
    scheme_eval_calc (eqToHom hwbase.symm) sec mQ.hom (evMap wZ.fiber).hom (evMap fX).hom h1 h2 h3
  have hev_k := stableMapChowEvaluation_at_totalMap Y n β k rep wX (Over.mk (𝟙 S)) t₀
  exact hstep.trans (hev_k.trans (degreeEvaluationOver_eq_markedMapMark Y n β (Over.mk (𝟙 S)) k ξ))

/-- Lifting a `ℂ`-point `mz` of the mixed quotient `a.mixed qZ` over `bpoint` along a lift `u`
in the torsor `a.pair.torsorObject.E` produces a `ℂ`-point `xk` of the principal cover whose
chart coordinates recover `u` and the target point `y`. -/
private theorem stage_pr_cover_lift_eq
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Ytarget : Over S) :
    let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
    let qZ := stackActionQuotientForget T Z.stack Z.action
    let PZ := stackActionQuotientSlicePresentation T Z.stack Z.action
    let H := quotientSlice (T).X (Over.mk (𝟙 S))
    let cM := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient qZ))
    let zM := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.principalProjection qZ))
    let WZ := cM ⋙ sliceExtensionTotalComparison PZ.1 ⋙ PZ.2.val.functor
    let R := WZ ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
    let χ := Functor.isoWhiskerLeft (zM ⋙ cM)
      (actionQuotientUnderlyingTestMarking T Z.stack Z.action).val
    ∀ (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ Ytarget)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (yr : StackOver.Hom (a.mixed qZ) (schemeOverStack Ytarget))
      (ρ : R ⟶ (Functor.const _).obj t)
      (sectionMap : (zM ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (zM ⋙ R) ⋙ Efunc)
      (_ : ∀ x,
        let w := WZ.obj (zM.obj x)
        let U := w.base.base
        let u' := sectionMap.app x ≫ Efunc.map (ρ.app (zM.obj x))
        let y' := coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj w.base) U
          (sectionMap.app x) w.fiber
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op U⟩) rep
        let f : U ⟶ Y.over := ((eqToHom h).toFunctor.obj y').down.as
        u'.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (CartesianMonoidalCategory.lift u' f ≫ cover).left =
          χ.hom.app x ≫ ((zM ⋙ Pseudofunctor.CoGrothendieck.map yr.left).obj x).fiber.down.as)
      (bpoint : ComplexPoint a.pair.quotient)
      (u : ComplexPoint a.pair.torsorObject.E)
      (hu_left : u.left ≫ a.pair.torsorObject.π.left = bpoint.left)
      (y : ComplexPoint Ytarget)
      (mz : (a.mixed qZ).X.toSchPseudofunctor.obj ⟨op S⟩)
      (_ : (a.mixed qZ).str mz = 𝟙 S)
      (_ : schemeStackObj (((StackOver.twoFibreProductSnd qZ a.classifying).left.app ⟨op S⟩).toFunctor.obj mz) =
        bpoint.left)
      (_ : ((yr.left.app ⟨op S⟩).toFunctor.obj mz).down.as = y.left),
      ∃ (xk : (a.principalCover qZ).X.toSchPseudofunctor.obj ⟨op S⟩)
        (hwbase : (WZ.obj (zM.obj ⟨S, xk⟩)).base.base = Over.mk (𝟙 S)),
        zM.obj ⟨S, xk⟩ = ⟨S, mz⟩ ∧
        (zM.obj ⟨S, xk⟩).fiber.snd.down.as = bpoint.left ∧
        (show Over.mk (𝟙 S) ⟶ a.pair.torsorObject.E from
          (eqToHom hwbase.symm ≫ sectionMap.app ⟨S, xk⟩) ≫ Efunc.map (ρ.app (zM.obj ⟨S, xk⟩))) = u ∧
        Point.map cover (CartesianMonoidalCategory.lift u
          (eqToHom hwbase.symm ≫
            ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
              K.obj ⟨op (WZ.obj (zM.obj ⟨S, xk⟩)).base.base⟩) rep)).toFunctor.obj
            (coherentEquivariantMap_at T Z.action
              ((torsorTotalSpace T).obj (WZ.obj (zM.obj ⟨S, xk⟩)).base)
              (WZ.obj (zM.obj ⟨S, xk⟩)).base.base
              (sectionMap.app ⟨S, xk⟩)
              (WZ.obj (zM.obj ⟨S, xk⟩)).fiber)).down.as)) = y := by
  intro Z qZ PZ H cM zM WZ R t Efunc χ cover rep yr ρ sectionMap hpoint bpoint u hu_left y
    mz hstr_mz hbzo hyr
  have hbase :
      schemeStackObj (((StackOver.twoFibreProductSnd qZ a.classifying).left.app ⟨op S⟩).toFunctor.obj mz) =
        u.left ≫ a.pair.torsorObject.π.left :=
    hbzo.trans hu_left.symm
  let xk : (a.principalCover qZ).X.toSchPseudofunctor.obj ⟨op S⟩ :=
    principalCoverPointObj a qZ mz u hbase
  let xkC : Pseudofunctor.CoGrothendieck (a.principalCover qZ).toOver.left.toSchPseudofunctor :=
    ⟨S, xk⟩
  let wZ := WZ.obj (zM.obj xkC)
  have hzM_eq : zM.obj xkC = ⟨S, mz⟩ := by
    refine Pseudofunctor.CoGrothendieck.ext rfl ?_
    exact heq_of_eq (principalCoverPointObj_mixed_obj a qZ mz u hbase)
  have hzsnd : (zM.obj xkC).fiber.snd.down.as = bpoint.left := by
    have hfib := principalCoverPointObj_mixed_obj a qZ mz u hbase
    exact (congrArg (fun o => o.snd.down.as) hfib).trans hbzo
  have hstr_xk : (a.principalCover qZ).str xk = 𝟙 S := by
    have h1 := StackOver.Hom.str_app (a.principalProjection qZ) S xk
    have h2 : ((Over.Hom.left (a.principalProjection qZ)).app ⟨op S⟩).toFunctor.obj xk = mz :=
      principalCoverPointObj_mixed_obj a qZ mz u hbase
    rw [h2] at h1
    exact h1.symm.trans hstr_mz
  have hstr_qz :
      (stackActionQuotient T Z.stack Z.action).str
        (((Over.Hom.left (a.toQuotient qZ)).app ⟨op S⟩).toFunctor.obj
          (((Over.Hom.left (a.principalProjection qZ)).app ⟨op S⟩).toFunctor.obj xk)) =
        𝟙 S := by
    have h1 := StackOver.Hom.str_app (a.toQuotient qZ) S
      (((Over.Hom.left (a.principalProjection qZ)).app ⟨op S⟩).toFunctor.obj xk)
    have h2 := StackOver.Hom.str_app (a.principalProjection qZ) S xk
    exact (h1.trans h2).trans hstr_xk
  have hwbase : wZ.base.base = Over.mk (𝟙 S) := by
    let xP := (sliceExtensionTotalComparison PZ.1).obj ((zM ⋙ cM).obj xkC)
    have hprop := Functor.congr_obj PZ.2.property xP
    have hstrP : wZ.base.base = (Pseudofunctor.CoGrothendieck.forget (F := PZ.1)).obj xP := hprop
    have hrhs : ((Pseudofunctor.CoGrothendieck.forget (F := PZ.1)).obj xP) =
        Over.mk ((stackActionQuotient T Z.stack Z.action).str
          (((Over.Hom.left (a.toQuotient qZ)).app ⟨op S⟩).toFunctor.obj
            (((Over.Hom.left (a.principalProjection qZ)).app ⟨op S⟩).toFunctor.obj xk))) := by
      let Aobj := (zM ⋙ cM).obj xkC
      have hbase' := HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq Aobj.fiber
      change Aobj.fiber.1.base = _
      rw [hbase']
      congr 1
    rw [hstrP, hrhs, hstr_qz]
  have hχ : χ.hom.app xkC = eqToHom (congrArg (fun V : Over S => V.left) hwbase) := by
    have h := (actionQuotientUnderlyingTestMarking T Z.stack Z.action).property ((zM ⋙ cM).obj xkC)
    dsimp only [χ]
    rw [Functor.isoWhiskerLeft_hom]
    change (actionQuotientUnderlyingTestMarking T Z.stack Z.action).val.hom.app
      ((zM ⋙ cM).obj xkC) = _
    rw [h]
  let uMix := sectionMap.app xkC ≫ Efunc.map (ρ.app (zM.obj xkC))
  have hσ_left : uMix.left =
      eqToHom (congrArg (fun V : Over S => V.left) hwbase) ≫ xkC.fiber.snd.down.as := by
    have h := (hpoint xkC).1
    rw [hχ] at h
    exact h
  have hxk_snd : xkC.fiber.snd.down.as = u.left :=
    principalCoverPointObj_fiber_snd_down_as a qZ mz u hbase
  have hy_yr : ((zM ⋙ Pseudofunctor.CoGrothendieck.map yr.left).obj xkC).fiber.down.as = y.left := by
    change ((yr.left.app ⟨op S⟩).toFunctor.obj
      (((Over.Hom.left (a.principalProjection qZ)).app ⟨op S⟩).toFunctor.obj xk)).down.as = y.left
    rw [principalCoverPointObj_mixed_obj a qZ mz u hbase]
    exact hyr
  let Uof : Over S := wZ.base.base
  let yC : Z.stack.val.obj ⟨op Uof⟩ :=
    coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj wZ.base) Uof
      (sectionMap.app xkC) wZ.fiber
  let fMix : Uof ⟶ Y.over :=
    ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
      K.obj ⟨op Uof⟩) rep)).toFunctor.obj yC).down.as
  let uC : ComplexPoint a.pair.torsorObject.E := eqToHom hwbase.symm ≫ uMix
  have huC : uC = u := by
    apply Over.OverMorphism.ext
    have hleft' : uMix.left =
        eqToHom (congrArg (fun V : Over S => V.left) hwbase) ≫ u.left := by
      rw [hσ_left, hxk_snd]
    change (eqToHom hwbase.symm ≫ uMix : Over.mk (𝟙 S) ⟶ a.pair.torsorObject.E).left = u.left
    rw [Over.comp_left]
    change (eqToHom hwbase.symm).left ≫ uMix.left = u.left
    rw [hleft', ← Category.assoc]
    exact over_eqToHom_left_symm_comp hwbase (Over.Hom.left u)
  let fC : ComplexPoint Y.over := eqToHom hwbase.symm ≫ fMix
  have hcover_y : (CartesianMonoidalCategory.lift uC fC ≫ cover).left = y.left := by
    have h : Over.Hom.left (CartesianMonoidalCategory.lift uMix fMix ≫ cover) =
        χ.hom.app xkC ≫ ((zM ⋙ Pseudofunctor.CoGrothendieck.map yr.left).obj xkC).fiber.down.as := by
      simpa only [fMix, yC, Uof, uMix] using (hpoint xkC).2
    rw [hχ, hy_yr] at h
    calc
      (CartesianMonoidalCategory.lift uC fC ≫ cover).left
          = (eqToHom hwbase.symm).left ≫
              (CartesianMonoidalCategory.lift uMix fMix ≫ cover).left := by
            rw [← CartesianMonoidalCategory.comp_lift]
            rfl
      _ = (eqToHom hwbase.symm).left ≫
              (eqToHom (congrArg (fun V : Over S => V.left) hwbase) ≫ y.left) := by
            rw [h]
      _ = y.left := over_eqToHom_left_symm_comp hwbase (Over.Hom.left y)
  have hpoint_cover : Point.map cover (CartesianMonoidalCategory.lift u fC) = y := by
    apply Over.OverMorphism.ext
    have hu_lift : CartesianMonoidalCategory.lift uC fC = CartesianMonoidalCategory.lift u fC := by
      rw [huC]
    have h := hcover_y
    rw [hu_lift] at h
    exact h
  exact ⟨xk, hwbase, hzM_eq, hzsnd, (Category.assoc _ _ _).trans huC, hpoint_cover⟩

/-- In a specified mixed evaluation chart the two marked values come from a
section of the torsor of the given mixed object. The vector represents its base point. -/
theorem bigJFixed_stage_mark
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s : ℕ}
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (i j : Fin n) :
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let Xs := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let Bbase := a.pair.quotient
  let U := a.pair.torsorObject.E
  let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
  let q := stackActionQuotientForget T Xs.stack Xs.action
  let qZ := stackActionQuotientForget T Z.stack Z.action
  letI := a.pair.action
  ∀ (Yb : Over Bbase.left) (eB : ComplexPoint Bbase ≃ₜ borelApproximation PUnit.{1} s)
    (eY : ComplexPoint ((Over.map Bbase.hom).obj Yb) ≃ₜ borelApproximation (ComplexPoint Y.over) s)
    (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))
    (cover : U ⊗ Y.over ⟶ (Over.map Bbase.hom).obj Yb)
    (rep : Z.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
    (yr : StackOver.Hom (a.mixed qZ) (schemeOverStack ((Over.map Bbase.hom).obj Yb)))
    (_ : BorelAssociatedBundleChart s U Y.over Bbase Yb a.pair.torsorObject.π cover coordinates eB eY)
    (_ : MixedAssociatedBundleQuotientChart a Z.stack Z.action Y.over _ rep cover yr),
  let P : Over S := (Over.map Bbase.hom).obj (∏ᶜ fun _ : Fin n => Yb)
  ∀ (hM : IsSeparatedDMFiniteType (a.mixed q)) (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (br : StackOver.Hom (schemeOverStack Bbase) (schemeOverStack Bbase))
    (ev : StackOver.Hom (a.mixed q) (schemeOverStack P))
    (_ : IsStableMapMixedEvaluationProduct Y T hT (𝟙 T) n β a Bbase Yb hM hP br yr ev)
    (m' : (a.mixed q).X.toSchPseudofunctor.obj ⟨op S⟩) (_ : (a.mixed q).str m' = 𝟙 S)
    (x' : ComplexPoint P) (_ : x'.left = (((ev.left.app ⟨op S⟩).toFunctor.obj m').down.as))
    (C : Set (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)))
    (_ : ∀ q : borelApproximation PUnit.{1} s, ∃ v ∈ C,
      q = TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit),
  let PX := stackActionQuotientSlicePresentation T Xs.stack Xs.action
  let cX := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient q))
  let WX := cX ⋙ sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
  let wX : StackActionQuotientTotal T Xs.action := WX.obj ⟨S, m'⟩
  let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
  letI := degreeStableMapProperty_isClosed Y n β
  ∃ u : ComplexPoint U, coordinates u ∈ C ∧
    u.left ≫ a.pair.torsorObject.π.left = schemeStackObj m'.snd ∧
    ∃ t₀ : Over.mk (𝟙 S) ⟶ Efunc.obj wX.base,
    let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩ :=
      coherentEquivariantMap_at T Xs.action ((torsorTotalSpace T).obj wX.base)
        (Over.mk (𝟙 S)) t₀ wX.fiber
    (geometricBorelEvaluationProjections s n Bbase Yb eB eY).2 i x' =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u) (show ComplexPoint Y.over from markedMapMark n i ξ.obj) ∧
    (geometricBorelEvaluationProjections s n Bbase Yb eB eY).2 j x' =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u) (show ComplexPoint Y.over from markedMapMark n j ξ.obj) := by
  classical
  intro hT Xs Bbase U Z q qZ
  let _ := a.pair.action
  intro Yb eB eY coordinates cover rep yr hchart_raw hmix_raw P hM hP br ev marks m' hm' x' hx C hC
  have hchart := (borelAssociatedBundleChart_iff s U Y.over Bbase Yb a.pair.torsorObject.π cover
    coordinates eB eY).mp hchart_raw
  have hmix := MixedAssociatedBundleQuotientChart.unfold a Z.stack Z.action Y.over _ rep cover yr
    hmix_raw
  rcases hmix with ⟨ρ, sectionMap, htotal, hsection, hpoint⟩
  let y (k : Fin n) : ComplexPoint ((Over.map Bbase.hom).obj Yb) :=
    Point.map ((Over.map Bbase.hom).map (Limits.Pi.π (fun _ : Fin n => Yb) k)) x'
  have hy_val (k : Fin n) :
      (geometricBorelEvaluationProjections s n Bbase Yb eB eY).2 k x' = eY (y k) :=
    geometricBorelEvaluationProjections_snd_apply s n Bbase Yb eB eY k x'
  let p0 : (stackActionQuotient T Xs.stack Xs.action).X.toSchPseudofunctor.obj ⟨op S⟩ := m'.fst
  let mb : (schemeStack Bbase.left).toSchPseudofunctor.obj ⟨op S⟩ := m'.snd
  let bz : S ⟶ Bbase.left := schemeStackObj mb
  have hbz : bz ≫ Bbase.hom = 𝟙 S := by
    have hstr := StackOver.Hom.str_app (StackOver.twoFibreProductSnd q a.classifying) S m'
    have htarget : (schemeOverStack Bbase).str mb = bz ≫ Bbase.hom := rfl
    change (schemeOverStack Bbase).str mb = (StackOver.twoFibreProduct q a.classifying).str m' at hstr
    rw [htarget] at hstr
    exact hstr.trans hm'
  let bpoint : ComplexPoint Bbase := Over.homMk bz hbz
  have hsurj : ∃ u : ComplexPoint U, coordinates u ∈ C ∧
      Point.map a.pair.torsorObject.π u = bpoint := by
    obtain ⟨v, hv, hz⟩ := hC (eB bpoint)
    let u : ComplexPoint U := coordinates.symm v
    have hcoord : coordinates u = v := coordinates.apply_symm_apply v
    refine ⟨u, hcoord.symm ▸ hv, eB.injective ?_⟩
    rw [(hchart.2 u).1, hcoord, hz]
  obtain ⟨u, huCmem, hu⟩ := hsurj
  let α (k : Fin n) := stableMapChowEvaluation Y T hT n β (𝟙 T) k
  let ε (k : Fin n) : StackOver.Hom (a.mixed q) (a.mixed qZ) :=
    stackActionMixedQuotientMapAlong T Xs.stack Xs.action a.classifying Z.stack Z.action (α k)
  let mz (k : Fin n) : (a.mixed qZ).X.toSchPseudofunctor.obj ⟨op S⟩ :=
    ((ε k).left.app ⟨op S⟩).toFunctor.obj m'
  let bzo (k : Fin n) : (schemeOverStack Bbase).X.toSchPseudofunctor.obj ⟨op S⟩ :=
    ((StackOver.twoFibreProductSnd qZ a.classifying).left.app ⟨op S⟩).toFunctor.obj (mz k)
  have hbzo (k : Fin n) : schemeStackObj (bzo k) = bz := by
    obtain ⟨emod, hem⟩ := stackActionMixedQuotientMapAlong_snd T Xs.stack Xs.action
      a.classifying Z.stack Z.action (α k)
    let ecomp := emod.app ⟨op S⟩
    have hnat : IsIso ecomp := hem ⟨op S⟩
    let eIso : _ ≅ _ := @asIso _ _ _ _ ecomp hnat
    let eobj := (CategoryTheory.Cat.Hom.toNatIso eIso).app m'
    exact Discrete.eq_of_hom eobj.hom
  have hu_left : u.left ≫ a.pair.torsorObject.π.left = bz := by
    have h := congrArg CategoryTheory.Over.Hom.left hu
    simpa [Point.map, bpoint] using h
  have hstr_mz (k : Fin n) : (a.mixed qZ).str (mz k) = 𝟙 S :=
    (StackOver.Hom.str_app (ε k) S m').trans hm'
  have hmarks := marks.2.2.2.2.2
  have hyr_k (k : Fin n) : ((yr.left.app ⟨op S⟩).toFunctor.obj (mz k)).down.as = (y k).left := by
    have hmk := congrArg (fun θ => (θ.app ⟨op S⟩).toFunctor.obj m') (hmarks k)
    change _ = x'.left ≫ _
    rw [hx]
    exact (congrArg (fun z => z.down.as) hmk).symm
  let PZ := stackActionQuotientSlicePresentation T Z.stack Z.action
  let cM := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient qZ))
  let zM := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.principalProjection qZ))
  let WZ := cM ⋙ sliceExtensionTotalComparison PZ.1 ⋙ PZ.2.val.functor
  let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
  have hlift (k : Fin n) := stage_pr_cover_lift_eq Y a ((Over.map Bbase.hom).obj Yb)
    cover rep yr ρ sectionMap hpoint bpoint u hu_left (y k) (mz k) (hstr_mz k) (hbzo k) (hyr_k k)
  choose xk hwbase hzM_eq hzsnd hsK_u hpoint_cover using hlift
  let xkC (k : Fin n) :
      Pseudofunctor.CoGrothendieck (a.principalCover qZ).toOver.left.toSchPseudofunctor :=
    ⟨S, xk k⟩
  let wZ (k : Fin n) := WZ.obj (zM.obj (xkC k))
  let fC (k : Fin n) : ComplexPoint Y.over :=
    eqToHom (hwbase k).symm ≫
      ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op (wZ k).base.base⟩) rep)).toFunctor.obj
      (coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj (wZ k).base)
        (wZ k).base.base (sectionMap.app (xkC k)) (wZ k).fiber)).down.as
  have heY_y (k : Fin n) :
      eY (y k) = TauCeti.BalancedProduct.mk ℂˣ (coordinates u) (fC k) := by
    rw [← hpoint_cover k]
    exact (hchart.2 u).2 (fC k)
  -- Compare `ρ` with `mixedCanonicalTorsorMap` via `stage_pr_torsor_section_eq`.
  let PX := stackActionQuotientSlicePresentation T Xs.stack Xs.action
  let cX := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (a.toQuotient q))
  let WX := cX ⋙ sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
  let wX : StackActionQuotientTotal T Xs.action := WX.obj ⟨S, m'⟩
  have hstr_p0 : (stackActionQuotient T Xs.stack Xs.action).str p0 = 𝟙 S :=
    (StackOver.Hom.str_app (a.toQuotient q) S m').trans hm'
  have hwXbase : wX.base.base = Over.mk (𝟙 S) := by
    let xP := (sliceExtensionTotalComparison PX.1).obj (cX.obj ⟨S, m'⟩)
    have hprop := Functor.congr_obj PX.2.property xP
    have hstrP : wX.base.base = (Pseudofunctor.CoGrothendieck.forget (F := PX.1)).obj xP := hprop
    have hrhs : ((Pseudofunctor.CoGrothendieck.forget (F := PX.1)).obj xP) =
        Over.mk ((stackActionQuotient T Xs.stack Xs.action).str p0) := by
      let Aobj := cX.obj ⟨S, m'⟩
      have hbase' := HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq Aobj.fiber
      change Aobj.fiber.1.base = _
      rw [hbase']
      congr 1
    rw [hstrP, hrhs, hstr_p0]
  let sK (k : Fin n) : Over.mk (𝟙 S) ⟶ Efunc.obj (wZ k).base :=
    eqToHom (hwbase k).symm ≫ sectionMap.app (xkC k)
  obtain ⟨eW, htij⟩ := stage_pr_torsor_section_eq Y a Xs.stack Xs.action α bpoint u hu_left rep ρ
    htotal m' hwXbase i j (fun k => zM.obj (xkC k)) (fun _ => rfl) hzM_eq
    (fun k => by rw [eqToHom_refl, Category.id_comp]; exact hzsnd k) sK hsK_u
  let t₀ : Over.mk (𝟙 S) ⟶ Efunc.obj wX.base := sK i ≫ Efunc.map (eW i).hom.base
  let _ := degreeStableMapProperty_isClosed Y n β
  let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩ :=
    coherentEquivariantMap_at T Xs.action ((torsorTotalSpace T).obj wX.base) (Over.mk (𝟙 S)) t₀
      wX.fiber
  have hfCi : fC i = markedMapMark n i ξ.obj :=
    stage_pr_fC_eq_mark Y i rep wX (wZ i) (eW i) (hwbase i) (sectionMap.app (xkC i)) t₀ rfl
  have hfCj : fC j = markedMapMark n j ξ.obj :=
    stage_pr_fC_eq_mark Y j rep wX (wZ j) (eW j) (hwbase j) (sectionMap.app (xkC j)) t₀ htij.symm
  refine ⟨u, huCmem, hu_left, t₀, ?_, ?_⟩
  · exact (hy_val i).trans ((heY_y i).trans (congrArg
      (TauCeti.BalancedProduct.mk ℂˣ (coordinates u)) hfCi))
  · exact (hy_val j).trans ((heY_y j).trans (congrArg
      (TauCeti.BalancedProduct.mk ℂˣ (coordinates u)) hfCj))

/-- Recover an ordinary family and a shared representative in any set covering the base. -/
theorem stage_pr_family_on_ev
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage)
    (C : Set (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)))
    (hC : ∀ q : borelApproximation PUnit.{1} s, ∃ v ∈ C,
      q = TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit)
    (i j : Fin n)
    (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hm : (stage.M PUnit.unit).str m = 𝟙 S) :
    let z : S ⟶ stage.P.left :=
      (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m).down.as
    let x : ComplexPoint stage.P :=
      Over.homMk z (by
        change z ≫ stage.P.hom = 𝟙 S
        have hstr := StackOver.Hom.str_app (stage.ev PUnit.unit) S m
        have hrep : (StackOver.str
            (StackOver.mk (schemeStack stage.P.left)
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map stage.P.hom)))
            (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m)) =
            z ≫ stage.P.hom := by
          rfl
        rw [← hrep]
        exact hstr.trans hm)
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ u ∈ C, ∃ F : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
      stage.pr i x = TauCeti.BalancedProduct.mk ℂˣ u (show ComplexPoint Y.over from markedMapMark n i F.obj) ∧
      stage.pr j x = TauCeti.BalancedProduct.mk ℂˣ u (show ComplexPoint Y.over from markedMapMark n j F.obj) := by
  classical
  let _ := stage.hausdorff
  let _ := stage.compact
  let _ := stage.charts
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let Xs := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let Ms : StackOver S := Xs.toStackOver
  let jj := Ms.chowDimension + 1
  let a := mkStandardStablePair (k := ℂ) (r := 1) jj Ms.chowDimension (s + 1)
    (by dsimp [jj]; omega)
  let Bbase := a.pair.quotient
  let U := a.pair.torsorObject.E
  let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
  let q := stackActionQuotientForget T Xs.stack Xs.action
  let qZ := stackActionQuotientForget T Z.stack Z.action
  obtain ⟨actS, hsmul, mM, E, r₁, r₀, A, H, hnat, hranks, hvirt, hdesc, hdim, hB, H', hHEq,
    hSA⟩ := IsGeometricStableMapBorelStage.unfold Y n β s stage h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart_raw, hassoc, hmix_raw,
    hInt, hNoeth, hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ :=
    IsStableMapAssociatedBorelStage.unfold Y T hT (𝟙 T) n β a s stage _ _ _ _ _ _ _ _ hSA
  intro z x
  let _ := hInt
  let _ := hNoeth
  let _ := hProj
  let _ := hFT
  let P : Over S := (Over.map Bbase.hom).obj (∏ᶜ fun _ : Fin n => Yb)
  obtain ⟨m', hm', hpr_eq⟩ := eq_stableMapFiniteBorelStage_point_pr Y T hT (𝟙 T) n β a s
    stage.orientation Bbase Yb eB eY hP _ _ hB _ _ r₁ r₀ H' br yr ev marks lines inv stage
    hstage_eq PUnit.unit m hm
  let zP : S ⟶ P.left := (((ev.left.app ⟨op S⟩).toFunctor.obj m').down.as)
  have hzm : zP ≫ P.hom = 𝟙 S := by
    have hstr := StackOver.Hom.str_app ev S m'
    have hrep : (StackOver.str
        (StackOver.mk (schemeStack P.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.hom)))
        (((ev.left.app ⟨op S⟩).toFunctor.obj m'))) = zP ≫ P.hom := rfl
    rw [← hrep]
    exact hstr.trans hm'
  let x' : ComplexPoint P := Over.homMk zP hzm
  rw [hpr_eq _ hzm i, hpr_eq _ hzm j]
  obtain ⟨u, hu, -, t, hi, hj⟩ := bigJFixed_stage_mark Y (β := β) (s := s) a i j
    Yb eB eY coordinates cover rep yr hchart_raw hmix_raw _ hP br ev marks m' hm' x' rfl C hC
  exact ⟨coordinates u, hu, _, hi, hj⟩

/-- At a geometric finite Borel stage of genus-zero stable maps, each pair of projected evaluations at a complex point of the mixed stack comes from two markings on one stable map of the prescribed homology class, with a common nonzero vector in the finite torus model. -/
theorem stage_pr_pair_on_ev
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage)
    (i j : Fin n)
    (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hm : (stage.M PUnit.unit).str m = 𝟙 S) :
    let z : S ⟶ stage.P.left :=
      (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m).down.as
    let x : ComplexPoint stage.P :=
      Over.homMk z (by
        change z ≫ stage.P.hom = 𝟙 S
        have hstr := StackOver.Hom.str_app (stage.ev PUnit.unit) S m
        have hrep : (StackOver.str
            (StackOver.mk (schemeStack stage.P.left)
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map stage.P.hom)))
            (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m)) =
            z ≫ stage.P.hom := by
          rfl
        rw [← hrep]
        exact hstr.trans hm)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∃ (u : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))
      (F : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S))),
      stage.pr i x = TauCeti.BalancedProduct.mk ℂˣ u (show ComplexPoint Y.over from markedMapMark n i F.toStableMap.obj) ∧
      stage.pr j x = TauCeti.BalancedProduct.mk ℂˣ u (show ComplexPoint Y.over from markedMapMark n j F.toStableMap.obj) := by
  intro z x
  let _ := degreeStableMapProperty_isClosed Y n β
  obtain ⟨u, -, ξ, hi, hj⟩ := stage_pr_family_on_ev Y h Set.univ
    (fun q => TauCeti.BalancedProduct.ind
      (fun v y => by cases y; exact ⟨v, Set.mem_univ _, rfl⟩) q) i j m hm
  let _ : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let _ : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  let _ : Smooth Y.structureMap := Y.smooth
  let _ : IsGrothendieckProjective Y.structureMap :=
    smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let Fξ : Stack.GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)) :=
    { toStableMap := ⟨ξ.obj, degreeStableMapProperty_stable ξ.property⟩
      fiber_class := markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n (Over.mk (𝟙 S))
        ξ.obj β (degreeStableMapProperty_degree ξ.property) }
  exact ⟨u, Fξ, hi, hj⟩

/-- At a geometrically marked finite Borel stage, on any point in the image of the evaluation
map, the two insertion projections after composition with `f` agree on a contracted class. -/
theorem stage_pr_contracted_on_ev
    (Y B : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    [ModObj (T).X B.over] [MulAction ℂˣ (ComplexPoint B.over)]
    [ContinuousSMul ℂˣ (ComplexPoint B.over)]
    (f : Y.over ⟶ B.over) [IsProper f.left]
    (hbase : f.left ≫ B.structureMap = Y.structureMap)
    (hf : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
      Point.continuousMap f (t • y) = t • Point.continuousMap f y)
    {n : ℕ} (d : effectiveNumericalCurveClasses Y.structureMap)
    (hd : properNumericalCurvePushforward f.left hbase d.val = 0)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d)
    {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage)
    (i j : Fin n)
    (m : (stage.M PUnit.unit).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hm : (stage.M PUnit.unit).str m = 𝟙 S) :
    let z : S ⟶ stage.P.left :=
      (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m).down.as
    let x : ComplexPoint stage.P :=
      Over.homMk z (by
        change z ≫ stage.P.hom = 𝟙 S
        have hstr := StackOver.Hom.str_app (stage.ev PUnit.unit) S m
        have hrep : (StackOver.str
            (StackOver.mk (schemeStack stage.P.left)
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map stage.P.hom)))
            (((stage.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj m)) =
            z ≫ stage.P.hom := by
          rfl
        rw [← hrep]
        exact hstr.trans hm)
    borelApproximationMap (Point.continuousMap f) hf s (stage.pr i x) =
      borelApproximationMap (Point.continuousMap f) hf s (stage.pr j x) := by
  intro z x
  let _ : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  obtain ⟨u, F, hi, hj⟩ := stage_pr_pair_on_ev Y h i j m hm
  obtain ⟨LB, hLB⟩ := exists_isAmple_of_smoothProjectiveComplexVariety B
  have he : Point.continuousMap f (markedMapMark n i F.toStableMap.obj) =
      Point.continuousMap f (markedMapMark n j F.toStableMap.obj) :=
    contracted_stable_map_markedMapMark_eq Y B f hbase LB hLB n d hd F hβ i j
  rw [hi, hj, borelApproximationMap_mk, borelApproximationMap_mk, he]

end HodgeAtoms
