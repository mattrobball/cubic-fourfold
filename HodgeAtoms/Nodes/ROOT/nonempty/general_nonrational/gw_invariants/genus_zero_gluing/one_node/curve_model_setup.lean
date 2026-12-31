module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.def.stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_comm_aux
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_base_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_ib_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_total_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ}

/-- The base and marking compatibilities for the total-space identification in a
prestable theory, from the heterogeneous equality of the slice lift with the stable
map. -/
theorem curveModelTotalBaseMarkAux
    [inst : (degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    (z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor)
    {g : z.base ⟶ Spec (.of ℂ)}
    {u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩}
    (hg : g = SliceExtension.g z.fiber)
    (h1 : HEq u₀ z.fiber.1.fiber)
    (hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z) :
    (eqToHom hcurve ≫
      (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
        eqToHom (stableMapFamily_base z) = u₀.obj.of.obj.curve.toBase) ∧
    ∀ j : Fin k, u₀.obj.of.obj.curve.marking j ≫ eqToHom hcurve =
      eqToHom (stableMapFamily_base z).symm ≫
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j) := by
  subst hg
  have key2 : ∀ (T' : Over (Spec (.of ℂ))) (h : T' = z.fiber.1.base)
      (w : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op T'⟩)
      (w' : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op z.fiber.1.base⟩),
      HEq w w' → HEq w.obj.of.obj.curve.toBase w'.obj.of.obj.curve.toBase := by
    intro T' h w w' hw
    subst h
    have hww : w = w' := eq_of_heq hw
    subst hww
    exact HEq.rfl
  have key3 : ∀ (T' : Over (Spec (.of ℂ))) (h : T' = z.fiber.1.base)
      (w : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op T'⟩)
      (w' : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op z.fiber.1.base⟩),
      HEq w w' → ∀ j : Fin k, HEq (w.obj.of.obj.curve.marking j)
        (w'.obj.of.obj.curve.marking j) := by
    intro T' h w w' hw j
    subst h
    have hww : w = w' := eq_of_heq hw
    subst hww
    exact HEq.rfl
  have e1 : HEq u₀.obj.of.obj.curve.toBase
      (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) :=
    key2 _ (SliceExtension.base_eq z.fiber).symm _ _ h1
  have hbase : eqToHom hcurve ≫
      (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
        eqToHom (stableMapFamily_base z) =
      u₀.obj.of.obj.curve.toBase := by
    have step1 : HEq (eqToHom hcurve ≫
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
          eqToHom (stableMapFamily_base z))
        ((((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
          eqToHom (stableMapFamily_base z)) :=
      eqToHom_comp_heq _ _
    have step2 : HEq ((((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
          eqToHom (stableMapFamily_base z))
        (u₀.obj.of.obj.curve.toBase ≫ eqToHom (stableMapFamily_base z).symm ≫
          eqToHom (stableMapFamily_base z)) :=
      heq_comp_eqToHom_comp _ _ _ _ hcurve (stableMapFamily_base z).symm rfl
        (stableMapFamily_base z).symm e1.symm HEq.rfl
    have step3 : HEq (u₀.obj.of.obj.curve.toBase ≫
          eqToHom (stableMapFamily_base z).symm ≫ eqToHom (stableMapFamily_base z))
        u₀.obj.of.obj.curve.toBase := by
      have hcancel : eqToHom (stableMapFamily_base z).symm ≫
          eqToHom (stableMapFamily_base z) = 𝟙 _ := by
        rw [eqToHom_trans, proof_irrel ((stableMapFamily_base z).symm.trans
          (stableMapFamily_base z)) (Eq.refl _), eqToHom_refl]
      rw [hcancel]
      exact comp_eqToHom_heq _ rfl
    exact eq_of_heq ((step1.trans step2).trans step3)
  have hmark : ∀ j : Fin k, u₀.obj.of.obj.curve.marking j ≫ eqToHom hcurve =
      eqToHom (stableMapFamily_base z).symm ≫
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j) := by
    intro j
    have e1' : HEq (u₀.obj.of.obj.curve.marking j)
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j) :=
      key3 _ (SliceExtension.base_eq z.fiber).symm _ _ h1 j
    have a1 : HEq (u₀.obj.of.obj.curve.marking j ≫ eqToHom hcurve)
        (u₀.obj.of.obj.curve.marking j) :=
      comp_eqToHom_heq _ _
    have a2 : HEq (eqToHom (stableMapFamily_base z).symm ≫
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j))
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j) :=
      eqToHom_comp_heq _ _
    exact eq_of_heq (a1.trans (e1'.trans a2.symm))
  exact ⟨hbase, hmark⟩

/-- The slice-lift object data for a stable map in a prestable theory: the base
morphism, the lift to the degree subcategory, and the object and family
identifications. -/
theorem curveModelTotalSetupObj (T : PrestableTheory Y k β)
    [inst : (degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    {p₀ : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      prestableCurveStack k (Spec (.of ℂ))}
    (mp : liftStrongTrans.{1} p₀ ≫
      markedCurveStackLiftToFamilies k (Spec (.of ℂ)) ≅ degreeForgetfulMorphism Y k β)
    {iM : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory))}
    {iB : prestableCurveStack k (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack k (Spec (.of ℂ))))}
    {p : sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      sliceExtension (prestableCurveStack k (Spec (.of ℂ)))}
    {b₂ : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) ⟶ markedCurveStack.{0} k}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    (hiM : IsSliceInclusion.{1, 0, 0, 1}
      ((degreeStableMapProperty Y k β).fullsubcategory) iM)
    (hp_heq : HEq p T.p) (hb_heq : HEq b₂ bT)
    (hBeq : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) =
      T.B.toSchPseudofunctor)
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (ib₂ : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft b₂ ≅
      𝟙 (prestableCurveStack k (Spec (.of ℂ))))
    (z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor) :
    ∃ (g : z.base ⟶ Spec (.of ℂ))
        (u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩)
        (e_obj : (bT.app ⟨op z.base⟩).toFunctor.obj
          ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≅
          ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
            (markedCurveStack k).obj ⟨op z.base⟩))
        (e_mp : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app
            ⟨op (Over.mk g)⟩).toFunctor.obj
            (ULiftHom.objUp.{1, 0} ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))) ≅
            ((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
              (ULiftHom.objUp.{1, 1} u₀))
        (hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z),
      HEq u₀ z.fiber.1.fiber ∧ g = SliceExtension.g z.fiber := by
  set g : z.base ⟶ Spec (.of ℂ) := SliceExtension.g z.fiber with hg
  set u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩ :=
    (SliceExtension.base_eq z.fiber).symm ▸ z.fiber.1.fiber with hu₀
  have hu : (iM.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ =
      (show (sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory)).obj
        ⟨op z.base⟩ from z.fiber) :=
    (Functor.congr_obj (hiM.1 (Over.mk g)) u₀).trans (SliceExtension.mk_eta z.fiber)
  have hx1 : HEq ((p.app ⟨op z.base⟩).toFunctor.obj
      (show (sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory)).obj
        ⟨op z.base⟩ from z.fiber))
      ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) :=
    app_obj_heq_aux rfl hBeq p T.p hp_heq _ z.fiber HEq.rfl
  have hx12 : (b₂.app ⟨op z.base⟩).toFunctor.obj
      ((p.app ⟨op z.base⟩).toFunctor.obj
        (show (sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory)).obj
          ⟨op z.base⟩ from z.fiber)) =
      (bT.app ⟨op z.base⟩).toFunctor.obj
        ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) :=
    eq_of_heq (app_obj_heq_aux hBeq rfl b₂ bT hb_heq _ _ hx1)
  have e_ip : (p.app ⟨op z.base⟩).toFunctor.obj
      ((iM.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀) ≅
      (iB.app ⟨op (Over.mk g)⟩).toFunctor.obj ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op (Over.mk g)⟩)).app u₀
  have e_ib : (b₂.app ⟨op z.base⟩).toFunctor.obj
      ((iB.app ⟨op (Over.mk g)⟩).toFunctor.obj ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀)) ≅
      ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
        (markedCurveStack k).obj ⟨op z.base⟩) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ib₂ ⟨op (Over.mk g)⟩)).app
      ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀)
  have e_obj : (bT.app ⟨op z.base⟩).toFunctor.obj
      ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≅
      ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
        (markedCurveStack k).obj ⟨op z.base⟩) :=
    eqToIso hx12.symm ≪≫ Functor.mapIso _
      (eqToIso (congrArg (fun w => (p.app ⟨op z.base⟩).toFunctor.obj w) hu.symm) ≪≫ e_ip) ≪≫
      e_ib
  have e_mp : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app
      ⟨op (Over.mk g)⟩).toFunctor.obj
      (ULiftHom.objUp.{1, 0} ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))) ≅
      ((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 1} u₀) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp ⟨op (Over.mk g)⟩)).app
      (ULiftHom.objUp.{1, 1} u₀)
  have h1 : HEq u₀ z.fiber.1.fiber := by
    rw [hu₀]
    exact Lean.Grind.eqRec_heq _ _
  have key : ∀ (T' : Over (Spec (.of ℂ))) (h : T' = z.fiber.1.base)
      (w : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op T'⟩)
      (w' : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op z.fiber.1.base⟩),
      HEq w w' → w.obj.of.obj.curve.total = w'.obj.of.obj.curve.total := by
    intro T' h w w' hw
    subst h
    rw [eq_of_heq hw]
  have htot : u₀.obj.of.obj.curve.total = (z.fiber.1.fiber).obj.of.obj.curve.total :=
    key _ (SliceExtension.base_eq z.fiber).symm _ _ h1
  have hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z := htot
  exact ⟨g, u₀, e_obj, e_mp, hcurve, h1, hg⟩

/-- The total-space identification data for a stable map `z` in a prestable theory:
the curve iso from the marking components, with its base and marking compatibilities. -/
theorem curveModelTotalSetup (T : PrestableTheory Y k β)
    [inst : (degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    {p₀ : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      prestableCurveStack k (Spec (.of ℂ))}
    (mp : liftStrongTrans.{1} p₀ ≫
      markedCurveStackLiftToFamilies k (Spec (.of ℂ)) ≅ degreeForgetfulMorphism Y k β)
    {iM : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory))}
    {iB : prestableCurveStack k (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack k (Spec (.of ℂ))))}
    {p : sliceExtension ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      sliceExtension (prestableCurveStack k (Spec (.of ℂ)))}
    {b₂ : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) ⟶ markedCurveStack.{0} k}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    (hiM : IsSliceInclusion.{1, 0, 0, 1}
      ((degreeStableMapProperty Y k β).fullsubcategory) iM)
    (hp_heq : HEq p T.p) (hb_heq : HEq b₂ bT)
    (hBeq : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) =
      T.B.toSchPseudofunctor)
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (ib₂ : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft b₂ ≅
      𝟙 (prestableCurveStack k (Spec (.of ℂ)))) :
    letI := degreeStableMapProperty_isClosed Y k β
    ∀ z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor,
      ∃ (g : z.base ⟶ Spec (.of ℂ))
        (u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩)
        (e_obj : (bT.app ⟨op z.base⟩).toFunctor.obj
          ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≅
          ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
            (markedCurveStack k).obj ⟨op z.base⟩))
        (e_mp : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app
            ⟨op (Over.mk g)⟩).toFunctor.obj
            (ULiftHom.objUp.{1, 0} ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))) ≅
            ((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
              (ULiftHom.objUp.{1, 1} u₀))
        (hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z),
        eqToHom hcurve ≫
            (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
              eqToHom (stableMapFamily_base z) =
            u₀.obj.of.obj.curve.toBase ∧
          ∀ j : Fin k, u₀.obj.of.obj.curve.marking j ≫ eqToHom hcurve =
            eqToHom (stableMapFamily_base z).symm ≫
              (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j) := by
  intro z
  obtain ⟨g, u₀, e_obj, e_mp, hcurve, h1, hg⟩ :=
    curveModelTotalSetupObj T mp hiM hp_heq hb_heq hBeq ip ib₂ z
  obtain ⟨hbase, hmark⟩ := curveModelTotalBaseMarkAux z hg h1 hcurve
  exact ⟨g, u₀, e_obj, e_mp, hcurve, hbase, hmark⟩

/-- The base compatibility for the total-space identification of a prestable
theory, from the object and family identifications and the base equation. -/
theorem curveModelTotalBaseAux (T : PrestableTheory Y k β)
    [inst : (degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    {p₀ : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      prestableCurveStack k (Spec (.of ℂ))}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    (z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor)
    {g : z.base ⟶ Spec (.of ℂ)}
    {u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩}
    (e_obj : (bT.app ⟨op z.base⟩).toFunctor.obj
      ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≅
      ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
        (markedCurveStack k).obj ⟨op z.base⟩))
    (e_mp : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app
        ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))) ≅
        ((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
          (ULiftHom.objUp.{1, 1} u₀))
    (hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z)
    (hbase : eqToHom hcurve ≫
      (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase) ≫
        eqToHom (stableMapFamily_base z) = u₀.obj.of.obj.curve.toBase) :
    ((curveModelSpaceIsoOfIso e_obj ≪≫
        (curveModelSpaceIsoOfFamiliesIso e_mp ≪≫
          eqToIso (congrArg yoneda.obj hcurve))).hom ≫
        yoneda.map (stableMapCurveBase z)) =
      (familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).space.hom.hom := by
    have hB : (((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp u₀)).obj.of.space.hom.hom = yoneda.map u₀.obj.of.obj.curve.toBase := rfl
    have hA : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))).obj.of.space.hom.hom =
        (familyOf ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
          (markedCurveStack k).obj ⟨op z.base⟩)).space.hom.hom := rfl
    have hinner : (curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
        eqToHom (congrArg yoneda.obj hcurve) ≫ yoneda.map (stableMapCurveBase z) =
        (curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
          yoneda.map u₀.obj.of.obj.curve.toBase := by
      rw [← eqToHom_map yoneda hcurve, ← yoneda.map_comp,
        show stableMapCurveBase z =
          (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.toBase ≫
            eqToHom (stableMapFamily_base z)) from rfl,
        hbase]
    calc ((curveModelSpaceIsoOfIso e_obj ≪≫ (curveModelSpaceIsoOfFamiliesIso e_mp ≪≫
          eqToIso (congrArg yoneda.obj hcurve))).hom ≫ yoneda.map (stableMapCurveBase z))
        = (curveModelSpaceIsoOfIso e_obj).hom ≫
            ((curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
              eqToHom (congrArg yoneda.obj hcurve) ≫ yoneda.map (stableMapCurveBase z)) := by
          simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
      _ = (curveModelSpaceIsoOfIso e_obj).hom ≫
            ((curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
              yoneda.map u₀.obj.of.obj.curve.toBase) := by
          rw [hinner]
      _ = (curveModelSpaceIsoOfIso e_obj).hom ≫
            ((familyOf ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
              (markedCurveStack k).obj ⟨op z.base⟩)).space.hom.hom) := by
          rw [← hB, curveModelSpaceHomCompOfFamiliesIso e_mp, hA]
      _ = (familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).space.hom.hom :=
          curveModelSpaceHomCompOfIso e_obj

/-- The marking compatibility for the total-space identification of a prestable
theory, from the object and family identifications and the marking equations. -/
theorem curveModelTotalMarkAux (T : PrestableTheory Y k β)
    [inst : (degreeStableMapProperty Y k β).IsClosedUnderMapObj]
    {p₀ : ((degreeStableMapProperty Y k β).fullsubcategory) ⟶
      prestableCurveStack k (Spec (.of ℂ))}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    (z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor)
    {g : z.base ⟶ Spec (.of ℂ)}
    {u₀ : ((degreeStableMapProperty Y k β).fullsubcategory).obj ⟨op (Over.mk g)⟩}
    (e_obj : (bT.app ⟨op z.base⟩).toFunctor.obj
      ((T.p.app ⟨op z.base⟩).toFunctor.obj z.fiber) ≅
      ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
        (markedCurveStack k).obj ⟨op z.base⟩))
    (e_mp : (((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app
        ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 0} ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))) ≅
        ((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
          (ULiftHom.objUp.{1, 1} u₀))
    (hcurve : u₀.obj.of.obj.curve.total = (stableMapCurve Y k β).obj z)
    (hmark : ∀ j : Fin k, u₀.obj.of.obj.curve.marking j ≫ eqToHom hcurve =
      eqToHom (stableMapFamily_base z).symm ≫
        (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j)) (j : Fin k) :
    (((familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).marking j).hom ≫
      ((curveModelSpaceIsoOfIso e_obj ≪≫
        (curveModelSpaceIsoOfFamiliesIso e_mp ≪≫
          eqToIso (congrArg yoneda.obj hcurve))).hom)) =
      yoneda.map (stableMapCurveMark j z).1 := by
    have hBmark : ((((degreeForgetfulMorphism Y k β).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp u₀)).obj.of.marking j).hom =
        yoneda.map (u₀.obj.of.obj.curve.marking j) := rfl
    have hAmark : ((((markedCurveStackLiftToFamilies k (Spec (.of ℂ))).app ⟨op (Over.mk g)⟩).toFunctor.obj
        (ULiftHom.objUp ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀))).obj.of.marking j).hom =
        ((familyOf ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
          (markedCurveStack k).obj ⟨op z.base⟩)).marking j).hom := rfl
    calc ((familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).marking j).hom ≫
          ((curveModelSpaceIsoOfIso e_obj ≪≫
            (curveModelSpaceIsoOfFamiliesIso e_mp ≪≫
              eqToIso (congrArg yoneda.obj hcurve))).hom)
        = ((familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).marking j).hom ≫
            ((curveModelSpaceIsoOfIso e_obj).hom ≫
              ((curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
                eqToHom (congrArg yoneda.obj hcurve))) := by
          simp only [Iso.trans_hom, eqToIso.hom]
      _ = ((familyOf ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj u₀ :
              (markedCurveStack k).obj ⟨op z.base⟩)).marking j).hom ≫
            ((curveModelSpaceIsoOfFamiliesIso e_mp).hom ≫
              eqToHom (congrArg yoneda.obj hcurve)) := by
          rw [← Category.assoc, curveModelMarkingCompOfIso e_obj j]; rfl
      _ = yoneda.map (u₀.obj.of.obj.curve.marking j) ≫
            eqToHom (congrArg yoneda.obj hcurve) := by
          rw [← hAmark, ← Category.assoc, curveModelMarkingCompOfFamiliesIso e_mp j, hBmark]
      _ = yoneda.map (eqToHom (stableMapFamily_base z).symm ≫
            (((stableMapFamily Y k β).obj z).fiber.of.obj.curve.marking j)) := by
          rw [← eqToHom_map yoneda hcurve, ← yoneda.map_comp, hmark j]
      _ = yoneda.map (stableMapCurveMark j z).1 := rfl

/-- The base equivalence for the curve model of a prestable theory, transported
from the canonical slice model along the slice identifications. -/
theorem curveModelBaseEquivAux (T : PrestableTheory Y k β)
    {hBG : ∀ T_1 : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack k (Spec (.of ℂ))).obj ⟨T_1⟩)}
    {hBS : (prestableCurveStack k (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {hCG : ∀ T_1 : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).obj ⟨T_1⟩)}
    {hCS : ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {iB : prestableCurveStack k (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack k (Spec (.of ℂ))))}
    {iC : ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))))}
    {q : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack k (Spec (.of ℂ)))}
    (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack k (Spec (.of ℂ))) iB)
    (hiC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) iC)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      ((universalPrestableCurve.{0} k).projectionOver (Spec (.of ℂ))) ≫ iB)
    (hBeq : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) =
      T.B.toSchPseudofunctor)
    (hCeq : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) =
      T.C.toSchPseudofunctor)
    (hB_eq : (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ))) hBG hBS).X = T.B)
    (hq_heq : HEq q T.q)
    {b₂ : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) ⟶ markedCurveStack.{0} k}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    (hb_heq : HEq b₂ bT)
    (hb₂ : ∀ Tt : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[b₂,Tt].prod' fib[sliceToBase (prestableCurveStack k (Spec (.of ℂ))),Tt]).IsEquivalence) :
    ∀ Tt : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[bT,Tt].prod' fib[T.theory.b,Tt]).IsEquivalence := by
  intro Tt
  obtain ⟨hmq⟩ := sliceInclusion_mapIso
    ((universalPrestableCurve.{0} k).projectionOver (Spec (.of ℂ))) hiC hiB
  obtain ⟨hqiso⟩ := nonempty_iso_of_sliceInclusion_restriction hiC
    (g₁ := q) (g₂ := sliceExtensionMap ((universalPrestableCurve.{0} k).projectionOver (Spec (.of ℂ))))
    ⟨iq ≪≫ hmq.symm⟩
  let sliceBT : T.B.toSchPseudofunctor ⟶
      (schemeStack (Spec (.of ℂ))).toSchPseudofunctor :=
    cast (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) hBeq)
      (sliceToBase (prestableCurveStack k (Spec (.of ℂ))))
  let sliceCT : T.C.toSchPseudofunctor ⟶
      (schemeStack (Spec (.of ℂ))).toSchPseudofunctor :=
    cast (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) hCeq)
      (sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))))
  have hcell := Classical.choice T.theory.valid.2.1
  obtain ⟨hC1, hh⟩ := T.theory.valid.1.eq_sliceToBase Y k β T.p T.q
    T.theory.h T.theory.F
  have hh' : T.theory.h = sliceCT := hh.trans (eqRec_cast_aux hC1 hCeq _)
  have eqC : (StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))
        hCG hCS).X.toSchPseudofunctor =
      sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) :=
    StackOver.ofSlice_toSchPseudofunctor hCG hCS
  have eqB : (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ)))
        hBG hBS).X.toSchPseudofunctor =
      sliceExtension (prestableCurveStack k (Spec (.of ℂ))) :=
    StackOver.ofSlice_toSchPseudofunctor hBG hBS
  have hq' : HEq q T.q := hq_heq
  let bcanon : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ)))
      hBG hBS).X (schemeStack (Spec (.of ℂ))) :=
    cast (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
      (congrArg StackInGroupoids.toSchPseudofunctor hB_eq).symm) T.theory.b
  let βcanon : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ)))
      hBG hBS).X (schemeStack (Spec (.of ℂ))) :=
    cast (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) eqB.symm)
      (sliceToBase (prestableCurveStack k (Spec (.of ℂ))))
  let qcanon : StackInGroupoids.Hom (StackOver.ofSlice
      ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) hCG hCS).X
      (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ))) hBG hBS).X := show _ from q
  have hbcanon_heq : HEq bcanon T.theory.b :=
    castHeq_hom₁_aux (congrArg StackInGroupoids.toSchPseudofunctor hB_eq).symm _
  have hβ_heq : HEq βcanon (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))) :=
    castHeq_hom₁_aux eqB.symm _
  have hqcanon_heq : HEq qcanon q := HEq.rfl
  have E1 : Pseudofunctor.StrongTrans.vcomp T.q T.theory.b = T.theory.h :=
    hom_schemeStack_eq_of_iso hcell
  have hcell2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))
        hCG hCS).X.toSchPseudofunctor)
      (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor))
      (show (StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))
          hCG hCS).X.toSchPseudofunctor ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor
        from Pseudofunctor.StrongTrans.vcomp q (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))))
      (show _ from sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))) :=
    Bicategory.whiskerRightIso hqiso _ ≪≫
      eqToIso (sliceExtensionMap_comp_sliceToBase _)
  have E2 : Pseudofunctor.StrongTrans.vcomp q (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))) =
      sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) :=
    hom_schemeStack_eq_of_iso hcell2
  have hL : HEq (Pseudofunctor.StrongTrans.vcomp qcanon bcanon)
      (sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))) :=
    ((vcomp_heq_aux (eqC.trans hCeq) (eqB.trans hBeq) qcanon T.q
      (hqcanon_heq.trans hq') bcanon T.theory.b hbcanon_heq).trans
      (by rw [E1, hh'])).trans (castHeq_hom₁_aux hCeq _)
  have hR : HEq (Pseudofunctor.StrongTrans.vcomp qcanon βcanon)
      (sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))) :=
    (vcomp_heq_aux eqC.symm eqB.symm qcanon q hqcanon_heq βcanon
      (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))) hβ_heq).trans (by rw [E2])
  have hE : Pseudofunctor.StrongTrans.vcomp qcanon bcanon =
      Pseudofunctor.StrongTrans.vcomp qcanon βcanon :=
    eq_of_heq (hL.trans hR.symm)
  have hcov := exists_flat_surjective_point_of_prestable (hBG := hBG) (hBS := hBS) (hCG := hCG) (hCS := hCS) hiB hiC iq
  have hb_eq : bcanon = βcanon :=
    schemeStackHom_eq_of_vcomp_eq_of_cover hcov hE
  have hbT : T.theory.b = sliceBT :=
    eq_of_heq_eq_aux (congrArg StackInGroupoids.toSchPseudofunctor hB_eq)
      bcanon βcanon T.theory.b sliceBT hbcanon_heq
      (hβ_heq.trans (castHeq_hom₁_aux hBeq _).symm) hb_eq
  rw [hbT]
  exact transportEquiv_aux hBeq b₂ bT hb_heq (sliceToBase (prestableCurveStack k (Spec (.of ℂ)))) sliceBT
    (castHeq_hom₁_aux hBeq _).symm Tt (hb₂ Tt)

/-- The curve equivalence for the curve model of a prestable theory, transported
from the canonical slice model along the slice identifications. -/
theorem curveModelCurveEquivAux (T : PrestableTheory Y k β)
    (hCeq : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) =
      T.C.toSchPseudofunctor)
    {c₂ : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) ⟶
      (universalPrestableCurve.{0} k).data.curve}
    {cT : T.C.toSchPseudofunctor ⟶ curvePseudofunctor.{0} k}
    (hc_heq : HEq c₂ cT)
    (hc₂ : ∀ Tt : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[c₂,Tt].prod'
        fib[sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))),Tt]).IsEquivalence) :
    ∀ Tt : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[cT,Tt].prod' fib[(Pseudofunctor.StrongTrans.vcomp T.q T.theory.b),Tt]).IsEquivalence := by
  intro Tt
  let sliceCT : T.C.toSchPseudofunctor ⟶
      (schemeStack (Spec (.of ℂ))).toSchPseudofunctor :=
    cast (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) hCeq)
      (sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))))
  have h1 := transportEquiv_aux hCeq c₂ cT hc_heq
    (sliceToBase ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))) sliceCT
    (castHeq_hom₁_aux hCeq _).symm Tt (hc₂ Tt)
  have hcell := Classical.choice T.theory.valid.2.1
  obtain ⟨hC1, hh⟩ := T.theory.valid.1.eq_sliceToBase Y k β T.p T.q
    T.theory.h T.theory.F
  have hh' : T.theory.h = sliceCT :=
    hh.trans (eqRec_cast_aux hC1 hCeq _)
  obtain ⟨efib⟩ := fibIsoOfCell_aux hcell Tt
  rw [hh'] at efib
  exact prod'_isEquivalence_of_iso _ efib.symm h1

end HodgeAtoms.Stack
