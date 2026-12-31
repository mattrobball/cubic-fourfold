module
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.def.stack_layer.trivial_torsor_functor
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
import all HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.comparison
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public section
open AlgebraicGeometry CategoryTheory
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option pp.maxSteps 450
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
open Bicategory in
private theorem fixedCellComponent {D C X Q : SchPseudofunctor.{0}}
    (m : D ⟶ C) (f g : C ⟶ X) (A : X ⟶ Q)
    {a b : D ⟶ X} (ha : m ≫ f = a) (hs : m ≫ g = b)
    (w : g ≫ A ≅ f ≫ A) (V : LocallyDiscrete Schemeᵒᵖ) (y : D.obj V) :
    let c := whiskerRightIso (eqToIso ha.symm) A ≪≫ α_ m f A ≪≫
      whiskerLeftIso m w.symm ≪≫ (α_ m g A).symm ≪≫ whiskerRightIso (eqToIso hs) A
    HEq (cellAt c.hom V y) (cellAt w.inv V ((m.app V).toFunctor.obj y)) := by
  subst a b
  intro c
  apply heq_of_eq
  change (A.app V).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ cellAt w.inv V ((m.app V).toFunctor.obj y) ≫
    𝟙 _ ≫ (A.app V).toFunctor.map (𝟙 _) = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.comp_id _

attribute [local irreducible] quotientSlice
private theorem fixedNeutralConjugation {S : Scheme.{0}} (T : Grp (Over S))
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {X Q : SchPseudofunctor.{0}} (A : X ⟶ Q) (p : X ⟶ (schemeStack S).toSchPseudofunctor) :
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    ∀ (q : Q ⟶ sliceExtension F) (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ u, ∃ h, (totalProj F).map (E.hom.app u) = eqToHom h)
      (β : A ≫ q ≅ p ≫ n) (V : Scheme.{0}) (x : X.obj ⟨op V⟩),
    let W := LocallyDiscrete.mk (op V)
    let u := (map p).obj ⟨V,x⟩
    let I := Pseudofunctor.CoGrothendieck.ι Q V
    let a := (A.app W).toFunctor.obj x
    ∃ l : (trivialTorsorFunctor T).obj ((schemeStackTotalFunctor S).obj u) ≅
      (map q ⋙ J).obj ((map A).obj ⟨V,x⟩),
      (∃ h, l.hom.base.left = eqToHom h) ∧
      ∀ t : a ⟶ a,
        E.inv.app u ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map
          (cellAt β.inv W x ≫ (q.app W).toFunctor.map t ≫ cellAt β.hom W x)) ≫ E.hom.app u =
        l.hom ≫ (map q ⋙ J).map (I.map t) ≫ l.inv := by
  intro F J q n E hE β V x W u I a
  let b := totalModificationComponent β ⟨V,x⟩
  let l := (E.app u).symm ≪≫ (J.mapIso b).symm
  refine ⟨l, ?_, ?_⟩
  · change ∃ h, (totalProj F).map l.hom = eqToHom h
    refine eqToHom_of_comp_left (f := (totalProj F).map l.inv) ?_ ?_
    · rw [show l.inv = J.map b.hom ≫ E.hom.app u from rfl, Functor.map_comp]
      exact eqToHom_comp_of (totalProj_map_comparison F b.hom ⟨rfl,rfl⟩) (hE u)
    · rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact ⟨rfl,rfl⟩
  · intro t
    dsimp only [W]
    rw [(Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map_comp, (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map_comp, ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Functor.map_comp, Functor.map_comp]
    dsimp only [l, Iso.trans_hom]
    simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv]
    simp only [b, totalModificationComponent, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Functor.comp_map, cellAt]
    dsimp only [I]

private theorem fixedGroupCoordinate {S : Scheme.{0}} (X : FppfSliceStack S)
    {T T' : Grp (Over S)} (eG : T' ≅ T) (V : Scheme.{0})
    (y : (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let W := LocallyDiscrete.mk (op V)
    let M := OnBase X
    let z := ((groupSchemeActionProductChangeGroup eG.inv.hom.hom M).app W).toFunctor.obj y
    let g : z.snd.1.base ⟶ T.X := ((yonedaGrp.map eG.hom).app (op z.snd.1.base)).hom
      (sliceExtensionActionGroupPoint (T := T') X.property.1 X.property.2 V z)
    ∀ (B : Over S) (h : B.left = V) (p : B = z.snd.1.base),
      (eqToHom p ≫ g).left = eqToHom h ≫ y.fst.down.as := by
  intro W M z g B h p
  change (eqToHom p).left ≫ (eqToHom z.snd.2 ≫ z.fst.down.as) ≫ eG.hom.hom.hom.left = _
  have hz : z.fst.down.as = y.fst.down.as ≫ eG.inv.hom.hom.left :=
    congrArg (fun t => ((t.app W).toFunctor.obj y).down.as)
      (groupSchemeActionProductChangeGroup_fst eG.inv.hom.hom M)
  have hG : eG.inv.hom.hom.left ≫ eG.hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun t => t.hom.hom.left) eG.inv_hom_id
  rw [hz, Category.assoc, Category.assoc, hG, Category.comp_id, over_eqToHom_left_congr,
    ← Category.assoc, eqToHom_trans]

private theorem fixedChangeComponent {S : Scheme.{0}} (X : FppfSliceStack S)
    {T T' : Grp (Over S)} (eG : T' ≅ T) {Q : SchPseudofunctor.{0}}
    (atlas : (OnBase X).X.toSchPseudofunctor ⟶ Q) :
    let M := OnBase X
    let act := trivialDmStackGroupAction T' X
    let proj := groupSchemeActionProjectionPseudofunctor T'.X M
    let m := groupSchemeActionProductChangeGroup eG.inv.hom.hom M
    let a := trivialDmStackGroupAction T X
    let pr := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (hs : m.vcomp proj = pr) (ha : m.vcomp act.smul = a.smul)
      (w : (proj ≫ atlas : (groupSchemeActionProduct T'.X M).X.toSchPseudofunctor ⟶ Q) ≅ act.smul ≫ atlas),
    let c := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso ha.symm) atlas ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) m act.smul atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m proj atlas).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hs) atlas
    ∀ V y, cellAt c.hom V y = cellAt w.inv V ((m.app V).toFunctor.obj y) := by
  intro M act proj m a pr hs ha w c V y
  have hc := fixedCellComponent m act.smul proj atlas ha hs w V y
  exact eq_of_heq hc

/-- A pointwise right translation in every neutral trivialization gives the
atlas label after transport along an isomorphism of group schemes. -/
theorem fixedLabelCriterion {S : Scheme.{0}} (X : FppfSliceStack S)
    {T T' : Grp (Over S)} [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (eG : T' ≅ T) {Q : StackInGroupoids.{0}}
    (atlas : StackInGroupoids.Hom (OnBase X).X Q) :
    let M := OnBase X
    let act := trivialDmStackGroupAction T' X
    let proj := groupSchemeActionProjectionPseudofunctor T'.X M
    let m := groupSchemeActionProductChangeGroup eG.inv.hom.hom M
    let a := trivialDmStackGroupAction T X
    let pr := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (hs : m.vcomp proj = pr) (ha : m.vcomp act.smul = a.smul)
      (w : (proj ≫ atlas : (groupSchemeActionProduct T'.X M).X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ act.smul ≫ atlas),
    let c := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso ha.symm) atlas ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) m act.smul atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m proj atlas).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hs) atlas
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    ∀ (q : Q.toSchPseudofunctor ⟶ sliceExtension F)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h)
      (β : (atlas ≫ q : M.X.toSchPseudofunctor ⟶ sliceExtension F) ≅ M.toBase ≫ n),
    let J := map q ⋙ sliceExtensionTotalComparison F
    (∀ (V : Scheme.{0}) (z : (groupSchemeActionProduct T'.X M).X.toSchPseudofunctor.obj ⟨op V⟩)
       (B : Over S) (l : (trivialTorsorFunctor T).obj B ≅ J.obj ((map atlas).obj ⟨V,z.snd⟩))
       (_ : ∃ h, l.hom.base.left = eqToHom h),
       let g : z.snd.1.base ⟶ T.X := ((yonedaGrp.map eG.hom).app (op z.snd.1.base)).hom
         (sliceExtensionActionGroupPoint (T := T') X.property.1 X.property.2 V z)
       ∃ p : B = z.snd.1.base, l.hom ≫ J.map ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map
         ((Pseudofunctor.StrongTrans.isoApp w ⟨op V⟩).inv.toNatTrans.app z)) ≫ l.inv =
         trivialTorsorRightTranslation T (eqToHom p ≫ g)) →
      AtlasGroupLabel T M a atlas q n E β c := by
  intro M act proj m a pr hs ha w c F q n E hE β J point
  unfold AtlasGroupLabel
  intro V y W x₁ x₂ u v R f
  let z := (m.app W).toFunctor.obj y
  refine (fixedNeutralConjugation T atlas M.toBase q n E hE β V z.snd).elim fun l hl => ?_
  refine (point V z ((schemeStackTotalFunctor S).obj ((map M.toBase).obj ⟨V,z.snd⟩)) l hl.1).elim fun p hp => ?_
  let g : z.snd.1.base ⟶ T.X := ((yonedaGrp.map eG.hom).app (op z.snd.1.base)).hom
    (sliceExtensionActionGroupPoint (T := T') X.property.1 X.property.2 V z)
  refine ⟨rfl,rfl,eqToHom p ≫ g,?_,?_⟩
  · exact fixedGroupCoordinate X eG V y _ rfl p
  · have hcell := fixedChangeComponent X eG atlas hs ha w W y
    rw [Pseudofunctor.StrongTrans.isoApp_inv] at hp
    have hr := (hl.2 (cellAt w.inv W z)).trans hp
    dsimp only [f]
    rw [hcell]
    rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hr

end HodgeAtoms
