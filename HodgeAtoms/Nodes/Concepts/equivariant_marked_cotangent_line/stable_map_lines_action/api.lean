module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.fibre_values.api
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.UniversalPrestableCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.markingOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.torusStableMapDescendedActionMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Over

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "sCart[" F ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (F).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the inverse of `markedCurveStackLiftToFamiliesApp`. -/
abbrev familiesToMarkedLiftNaturality (n : ℕ) (S : Scheme.{0})
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') :
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map f ≫
        (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T')) ⋙ ULiftHom.up).toCatHom ≅
      (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T)) ⋙ ULiftHom.up).toCatHom ≫
        (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp
          catULift.{1}).map f) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (by
      intro X Y g
      simp only [Category.comp_id, Category.id_comp, Functor.comp_map]
      apply ULift.ext
      simp [catULift, StrictPseudofunctor.mk'', Pseudofunctor.comp, PrelaxFunctor.comp,
        Functor.toPseudofunctor_map, markedCurveStack, Pseudofunctor.shrinkHoms,
        ← ShrinkHoms.functor_map, shrinkHoms_inverse_map_functor_map]
      show (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T'))).map
        (((markedCurveFamilies.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.map g) =
        ((markedCurveStack.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.map
          ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
            ((Over.forget S).op.toPseudofunctor.obj T))).map g)
      simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Functor.toCatHom_toFunctor,
        Functor.comp_map, shrinkHoms_inverse_map_functor_map]))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `markedCurveStackLiftToFamilies`: from large marked-curve families
over schemes over `S` to the universe lift of the small marked-curve stack. -/
abbrev familiesToMarkedLift (n : ℕ) (S : Scheme.{0}) :
    ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)) ⟶
      (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp
        catULift.{1}) where
  app T := (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj T)) ⋙ ULiftHom.up).toCatHom
  naturality := familiesToMarkedLiftNaturality n S
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp [familiesToMarkedLiftNaturality]
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapId a).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (𝟙 a)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, familiesToMarkedLiftNaturality,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Iso.refl_hom, Pseudofunctor.comp_mapId, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, hp, PrelaxFunctor.map₂_id, Cat.Hom₂.id_app,
      Functor.toCatHom_toFunctor, Functor.comp_map, Functor.map_comp]
    simp only [Category.comp_id, Category.id_comp, catULift, StrictPseudofunctor.mk'',
      eqToIso.hom, eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    apply ULift.ext
    change 𝟙 _ ≫ 𝟙 _ ≫ (((markedCurveStack.{0} n).mapId
        ((Over.forget S).op.toPseudofunctor.obj a)).hom.toNatTrans.app
      ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).obj x)) =
      (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).map (𝟙 _) ≫ (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).map
        (((markedCurveFamilies.{0} n).mapId
          ((Over.forget S).op.toPseudofunctor.obj a)).hom.toNatTrans.app x)
    simp only [Category.id_comp, Category.comp_id, Functor.map_id]
    simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
      Cat.Hom.toNatIso_hom, Functor.map_id, Category.comp_id, Category.id_comp]
    rw [← Functor.map_comp, Category.id_comp]
    rfl
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapComp f g).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (f ≫ g)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, familiesToMarkedLiftNaturality,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Iso.refl_hom, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, hp, PrelaxFunctor.map₂_id, Cat.Hom₂.id_app,
      Functor.toCatHom_toFunctor, Functor.comp_map, Functor.map_comp]
    simp only [Category.comp_id, Category.id_comp, catULift, StrictPseudofunctor.mk'',
      eqToIso.hom, eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    apply ULift.ext
    change 𝟙 _ ≫ 𝟙 _ ≫ (((markedCurveStack.{0} n).mapComp
          ((Over.forget S).op.toPseudofunctor.map f)
          ((Over.forget S).op.toPseudofunctor.map g)).hom.toNatTrans.app
        ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).obj x)) =
      ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj c))).map (𝟙 _) ≫ (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj c))).map
        (((markedCurveFamilies.{0} n).mapComp
          ((Over.forget S).op.toPseudofunctor.map f)
          ((Over.forget S).op.toPseudofunctor.map g)).hom.toNatTrans.app x)) ≫ 𝟙 _ ≫
        (((markedCurveStack.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map g)).toFunctor.map
          (𝟙 ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj b))).obj
            (((markedCurveFamilies.{0} n).map
              ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.obj x))))
    simp only [Category.id_comp, Category.comp_id, Functor.map_id]
    simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
      Cat.Hom.toNatIso_hom, Functor.map_id, Category.comp_id, Category.id_comp]
    rw [← Functor.map_comp, Category.id_comp]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- `familiesToMarkedLift` followed by `markedCurveStackLiftToFamilies` is the identity:
the shrink-homs and ULift transports cancel componentwise. -/
abbrev familiesToMarkedLift_comp_marked (n : ℕ) (S : Scheme.{0}) :
    familiesToMarkedLift n S ≫ markedCurveStackLiftToFamilies n S ≅
      𝟙 ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y g
      simp only [Category.comp_id, Category.id_comp, Cat.Hom.comp_toFunctor,
        Functor.comp_map, Functor.id_map, Iso.refl_hom]
      dsimp only [familiesToMarkedLift, markedCurveStackLiftToFamilies,
        markedCurveStackLiftToFamiliesApp, Pseudofunctor.StrongTrans.toOplax,
        Oplax.StrongTrans.toOplax]
      simp only [Functor.toCatHom_toFunctor, Functor.comp_map]
      rw [show ULiftHom.down.map (ULiftHom.up.map
          ((ShrinkHoms.functor
            (((markedCurveFamilies.{0} n).obj
              ((Over.forget S).op.toPseudofunctor.obj t)))).map g)) =
          (ShrinkHoms.functor
            (((markedCurveFamilies.{0} n).obj
              ((Over.forget S).op.toPseudofunctor.obj t)))).map g from rfl]
      exact shrinkHoms_inverse_map_functor_map.{0}
        (C := ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj t))) g)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      simp [familiesToMarkedLift, markedCurveStackLiftToFamilies,
        familiesToMarkedLiftNaturality, markedCurveStackLiftToFamiliesNaturality]
      exact (Category.comp_id _).trans
        (CategoryTheory.Functor.map_id
          (((Over.forget S).op.toPseudofunctor.comp
            (markedCurveFamilies.{0} n)).map f).toFunctor _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit slice forgetful map on the degree-β stable-map stack. -/
abbrev stableMapExplicitForgetfulSlice
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ) : Scheme.{0}) :=
  let _ := degreeStableMapProperty_isClosed Y n β
  let S : Scheme.{0} := Spec (.of ℂ)
  HodgeAtoms.Stack.unliftStrongTrans
    (HodgeAtoms.Stack.degreeForgetfulMorphism Y n β ≫ familiesToMarkedLift n S)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit comparison of the slice forgetful map with the degree-β forgetful morphism. -/
abbrev stableMapExplicitForgetfulComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    liftStrongTrans.{1} (stableMapExplicitForgetfulSlice Y n β) ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β := by
  letI := degreeStableMapProperty_isClosed Y n β
  let S : Scheme.{0} := Spec (.of ℂ)
  let ζ := degreeForgetfulMorphism Y n β ≫ familiesToMarkedLift n S
  have hη : ζ ≅ liftStrongTrans (unliftStrongTrans ζ) :=
    Pseudofunctor.StrongTrans.isoMk (liftUnliftStrongTransAppIso ζ)
      (fun f => liftUnliftStrongTransAppIso_naturality _ f)
  exact (Bicategory.whiskerRightIso hη.symm (markedCurveStackLiftToFamilies n S)) ≪≫
    (Bicategory.associator _ _ _) ≪≫
    (Bicategory.whiskerLeftIso _ (familiesToMarkedLift_comp_marked n S)) ≪≫
    Bicategory.rightUnitor _

set_option backward.isDefEq.respectTransparency false in
/-- The tautological marking followed by the universal projection is the identity. -/
theorem markingOver_comp_projectionOver_eq_id {S : Scheme.{u}} (n : ℕ) (i : Fin n) :
    ((HodgeAtoms.Stack.universalPrestableCurve.{u} n).markingOver S i).vcomp
      ((HodgeAtoms.Stack.universalPrestableCurve.{u} n).projectionOver S) =
    Pseudofunctor.StrongTrans.id (HodgeAtoms.Stack.prestableCurveStack n S) := by
  have hscheme :
      (MarkedCurveSections.marking.{u} n i).vcomp (MarkedCurveSections.projection.{u} n) =
        Pseudofunctor.StrongTrans.id (markedCurveStack.{u} n) := by
    apply HodgeAtoms.strongTrans_ext_heq
    · intro V
      apply Cat.Hom.ext
      apply CategoryTheory.Functor.hext
      · intro X
        rfl
      · intro X Y f
        exact HEq.rfl
    · intro a b f
      apply heq_of_eq
      apply Iso.ext
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      simp only [MarkedCurveSections.projection, MarkedCurveSections.marking,
        Iso.refl_hom, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        NatIso.ofComponents_hom_app, Functor.Elements.isoMk_hom,
        Pseudofunctor.StrongTrans.id, Cat.Hom₂.id_app, Category.id_comp,
        Category.comp_id]
      rfl
  dsimp only [UniversalPrestableCurve.markingOver, UniversalPrestableCurve.projectionOver,
    UniversalPrestableCurve.restrictMorphism, universalPrestableCurve,
    markedCurveSectionData, prestableCurveStack]
  have hcompW : ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (MarkedCurveSections.marking.{u} n i)).vcomp
      ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (MarkedCurveSections.projection.{u} n)) =
      ((Over.forget S).op.toPseudofunctor.whiskerLeft
        ((MarkedCurveSections.marking.{u} n i).vcomp
          (MarkedCurveSections.projection.{u} n))) := rfl
  have hidW : Pseudofunctor.StrongTrans.id ((Over.forget S).op.toPseudofunctor.comp
        (markedCurveStack.{u} n)) =
      ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (Pseudofunctor.StrongTrans.id (markedCurveStack.{u} n))) := rfl
  rw [hcompW, hidW, hscheme]

/-- The slice extension of a section-retraction pair is an identity strong transformation. -/
theorem sliceExtensionMap_comp_eq_id {S : Scheme.{u}}
    {F G : CategoryTheory.Pseudofunctor (CategoryTheory.LocallyDiscrete (CategoryTheory.Over S)ᵒᵖ)
      CategoryTheory.Cat.{u, u + 1}}
    (α : F ⟶ G) (β : G ⟶ F)
    (h : α.vcomp β = CategoryTheory.Pseudofunctor.StrongTrans.id F) :
    (HodgeAtoms.Stack.sliceExtensionMap α).vcomp
        (HodgeAtoms.Stack.sliceExtensionMap β) =
      CategoryTheory.Pseudofunctor.StrongTrans.id (sliceExtension F) := by
  have hCG : Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β =
      𝟭 F.CoGrothendieck := by
    rw [← Pseudofunctor.CoGrothendieck.map_comp_eq α β]
    change Pseudofunctor.CoGrothendieck.map (α.vcomp β) = 𝟭 F.CoGrothendieck
    rw [h]
    change Pseudofunctor.CoGrothendieck.map (𝟙 F) = 𝟭 F.CoGrothendieck
    exact Pseudofunctor.CoGrothendieck.map_id_eq (F := F)
  have hObj : ∀ a : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β).obj a = a := by
    intro a
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq <| Functor.congr_obj
        (congrArg (fun t => (t.app ⟨op a.base⟩).toFunctor) h) a.fiber
  apply HodgeAtoms.cat_strongTrans_ext
  · intro V
    letI : CategoryStruct { x : F.CoGrothendieck // (totalProj F).obj x = V.as.unop } :=
      (CategoryTheory.Functor.Fiber.fiberCategory (p := totalProj F) (S := V.as.unop)).toCategoryStruct
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b φ => ?_)
    · exact Subtype.ext (hObj a.1)
    · let aF : (totalProj F).Fiber V.as.unop := a
      let bF : (totalProj F).Fiber V.as.unop := b
      let φF : aF ⟶ bF := φ
      change ((sliceMapFib β V.as.unop).map
          ((sliceMapFib α V.as.unop).map φF)) =
        eqToHom (show ((sliceMapFib β V.as.unop).obj
            ((sliceMapFib α V.as.unop).obj aF)) = aF from Subtype.ext (hObj aF.1)) ≫ φF ≫
          eqToHom (show ((sliceMapFib β V.as.unop).obj
            ((sliceMapFib α V.as.unop).obj bF)) = bF from Subtype.ext (hObj bF.1)).symm
      apply SliceExtension.hom_ext
      simp only [SliceExtension.comp_val, SliceExtension.eqToHom_val]
      have hα : ((sliceMapFib α V.as.unop).map φF).1 =
          (Pseudofunctor.CoGrothendieck.map α).map φF.1 :=
        eq_of_heq (HodgeAtoms.Stack.sliceMapFib_map_val α V.as.unop φF)
      have hβ : ((sliceMapFib β V.as.unop).map
          ((sliceMapFib α V.as.unop).map φF)).1 =
          (Pseudofunctor.CoGrothendieck.map β).map
            ((sliceMapFib α V.as.unop).map φF).1 :=
        eq_of_heq (HodgeAtoms.Stack.sliceMapFib_map_val β V.as.unop
          ((sliceMapFib α V.as.unop).map φF))
      rw [hβ, hα]
      change ((Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β).map
        φF.1) =
        eqToHom (hObj aF.1) ≫ φF.1 ≫ eqToHom (hObj bF.1).symm
      have hh := Functor.hcongr_hom hCG φF.1
      have hconj := (CategoryTheory.conj_eqToHom_iff_heq
        ((Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β).map φF.1)
        ((𝟭 F.CoGrothendieck).map φF.1)
        (hObj aF.1) (hObj bF.1)).mpr (by simpa using hh)
      simpa using hconj
  · intro V W v a
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    -- simplify the identity naturality component to the identity morphism
    erw [Pseudofunctor.StrongTrans.id_naturality_hom_app]
    -- Reduce to the comparison of `sliceMapPsi` on the canonical cartesian lift.
    let k : W.as.unop ⟶ V.as.unop := v.as.unop
    have hOuter : (sliceMapFib β W.as.unop).obj
        ((sliceMapFib α W.as.unop).obj ((SliceExtension.pull k).obj a)) =
        (SliceExtension.pull k).obj a := by
      apply Subtype.ext
      exact Functor.congr_obj hCG ((SliceExtension.pull k).obj a).1
    have hInner : (sliceMapFib β V.as.unop).obj
        ((sliceMapFib α V.as.unop).obj a) = a := by
      apply Subtype.ext
      exact Functor.congr_obj hCG a.1
    -- Both sides live in the strict fibre over `W.as.unop`.
    set inner : (totalProj F).Fiber V.as.unop :=
      (sliceMapFib β V.as.unop).obj ((sliceMapFib α V.as.unop).obj a)
    set lhs : (totalProj F).Fiber W.as.unop :=
      (sliceMapFib β W.as.unop).obj ((sliceMapFib α W.as.unop).obj ((SliceExtension.pull k).obj a)) with hlhs
    set rhs : (totalProj F).Fiber W.as.unop :=
      (SliceExtension.pull k).obj inner with hrhs
    -- transport the identity to the actual endpoints
    have hEqIso : lhs = (SliceExtension.pull k).obj a := hOuter
    have hEqIso2 : rhs = (SliceExtension.pull k).obj a := by
      rw [hrhs, hInner]
    let u : lhs ⟶ rhs :=
      (sliceMapFib β W.as.unop).map (sliceMapPsi α k a) ≫
        sliceMapPsi β k ((sliceMapFib α V.as.unop).obj a)
    let v : lhs ⟶ rhs :=
      eqToHom hEqIso ≫ 𝟙 ((SliceExtension.pull k).obj a) ≫
        eqToHom (congrArg (fun x => (SliceExtension.pull k).obj x) hInner).symm
    change u ≍ 𝟙 ((SliceExtension.pull k).obj a)
    refine (CategoryTheory.conj_eqToHom_iff_heq u (𝟙 ((SliceExtension.pull k).obj a))
      hEqIso hEqIso2).mp ?_
    change u = v
    apply SliceExtension.ext_of_cart k (sCart[F, k, inner])
    -- Compare the composites with the cartesian lift.
    have hslice : ∀ (R Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (γ : R ⟶ Q) {T' T : Scheme.{u}} (f : T' ⟶ T)
        (x : (totalProj R).Fiber T),
        (sliceMapPsi γ f x).1 ≫ sCart[Q, f, (sliceMapFib γ T).obj x] =
          (Pseudofunctor.CoGrothendieck.map γ).map sCart[R, f, x] := by
      intro R Q γ T' T f x
      exact @HasFibers.inducedMap_comp Scheme.{u} Q.CoGrothendieck _ _
        (totalProj Q) (HasFibers.canonical (totalProj Q)) T' T
        ((sliceMapFib γ T).obj x).1
        ((sliceMapFib γ T').obj ((SliceExtension.pull f).obj x))
        ((SliceExtension.pull f).obj ((sliceMapFib γ T).obj x)) f
        sCart[Q, f, (sliceMapFib γ T).obj x]
        (Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian (totalProj Q) f
          sCart[Q, f, (sliceMapFib γ T).obj x])
        ((Pseudofunctor.CoGrothendieck.map γ).map sCart[R, f, x])
        (sliceMap_isHomLift γ f sCart[R, f, x])
    have huRaw : u.1 ≫ sCart[F, k, inner] =
        (Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β).map
          sCart[F, k, a] := by
      change (((sliceMapFib β W.as.unop).map (sliceMapPsi α k a) ≫
        sliceMapPsi β k ((sliceMapFib α V.as.unop).obj a)).1) ≫ sCart[F, k, inner] = _
      rw [SliceExtension.comp_val, Category.assoc]
      have h2 := hslice G F β k ((sliceMapFib α V.as.unop).obj a)
      rw [h2]
      have h1 : ((sliceMapFib β W.as.unop).map (sliceMapPsi α k a)).1 =
          (Pseudofunctor.CoGrothendieck.map β).map (sliceMapPsi α k a).1 := by
        exact eq_of_heq (HodgeAtoms.Stack.sliceMapFib_map_val β W.as.unop (sliceMapPsi α k a))
      rw [h1]
      erw [← Functor.map_comp]
      have h3 := hslice F G α k a
      rw [h3]
      rfl
    have hcongr : HEq ((Pseudofunctor.CoGrothendieck.map α ⋙
          Pseudofunctor.CoGrothendieck.map β).map sCart[F, k, a]) (sCart[F, k, a]) := by
      have h := Functor.hcongr_hom hCG sCart[F, k, a]
      simpa [Functor.comp_map] using h
    have hu : u.1 ≫ sCart[F, k, inner] =
        eqToHom (congrArg Subtype.val hEqIso) ≫ sCart[F, k, a] ≫
          eqToHom (congrArg Subtype.val hInner).symm := by
      apply (CategoryTheory.conj_eqToHom_iff_heq
        (u.1 ≫ sCart[F, k, inner]) (sCart[F, k, a])
        (congrArg Subtype.val hEqIso) (congrArg Subtype.val hInner)).mpr
      rw [huRaw]
      exact hcongr
    have hcartEq : ∀ (x y : (totalProj F).Fiber V.as.unop) (e : x = y),
        eqToHom (congrArg Subtype.val
            (congrArg (fun z => (SliceExtension.pull k).obj z) e).symm) ≫
            sCart[F, k, x] =
          sCart[F, k, y] ≫ eqToHom (congrArg Subtype.val e.symm) := by
      intro x y e
      cases e
      simp
    have hv : v.1 ≫ sCart[F, k, inner] =
        eqToHom (congrArg Subtype.val hEqIso) ≫ sCart[F, k, a] ≫
          eqToHom (congrArg Subtype.val hInner).symm := by
      have hEqVal : ∀ {T : Scheme.{u}} {x y : (totalProj F).Fiber T} (e : x = y),
          (eqToHom e).1 = eqToHom (congrArg Subtype.val e) := by
        intro T x y e
        subst e
        rfl
      let e2 : rhs = (SliceExtension.pull k).obj a := hEqIso2
      change (eqToHom hEqIso ≫ 𝟙 ((SliceExtension.pull k).obj a) ≫
          eqToHom (congrArg (fun x => (SliceExtension.pull k).obj x) hInner).symm :
            lhs ⟶ rhs).1 ≫ sCart[F, k, inner] = _
      rw [SliceExtension.comp_val, SliceExtension.comp_val,
        SliceExtension.id_val, hEqVal, hEqVal, Category.id_comp, Category.assoc]
      rw [hcartEq inner a hInner]
    exact hu.trans hv.symm

end HodgeAtoms.Stack
