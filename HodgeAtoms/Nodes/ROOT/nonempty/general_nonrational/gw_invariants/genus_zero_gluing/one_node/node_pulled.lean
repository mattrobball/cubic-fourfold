module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_stack_hom_descent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The square of a pulled-back piece of curves over the original piece is 2-cartesian. -/
private theorem pulledCurvePiece_isTwoCartesian {D C L Q : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom L D} (q : StackInGroupoids.Hom Q D)
    (l : StackInGroupoids.Hom L C) (c : Cell(L, D; πL, l.vcomp π)) :
    IsTwoCartesian (pulledCurvePiece q l c) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) l := by
  classical
  apply isTwoCartesian_of_lift_isEquivalence (pulledCurvePiece q l c)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) l
    (twoFibreProductLift_sndIso q π _ _ _)
  intro b
  have hc1 : ∀ y : L.toSchPseudofunctor.obj ⟨b⟩,
      (c.hom.as.app ⟨b⟩).toNatTrans.app y ≫ (c.inv.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ := by
    intro y
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) c.hom_inv_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
    exact h
  have hc2 : ∀ y : L.toSchPseudofunctor.obj ⟨b⟩,
      (c.inv.as.app ⟨b⟩).toNatTrans.app y ≫ (c.hom.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ := by
    intro y
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) c.inv_hom_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
    exact h
  have hc1' : ∀ (y : L.toSchPseudofunctor.obj ⟨b⟩)
      {Y : ↑(D.toSchPseudofunctor.obj ⟨b⟩)} (f : (πL.app ⟨b⟩).toFunctor.obj y ⟶ Y),
      (c.hom.as.app ⟨b⟩).toNatTrans.app y ≫ (c.inv.as.app ⟨b⟩).toNatTrans.app y ≫ f = f := by
    intro y Y f
    rw [← CategoryTheory.Category.assoc, hc1, CategoryTheory.Category.id_comp]
  have hc2' : ∀ (y : L.toSchPseudofunctor.obj ⟨b⟩)
      {Y : ↑(D.toSchPseudofunctor.obj ⟨b⟩)}
      (f : (π.app ⟨b⟩).toFunctor.obj ((l.app ⟨b⟩).toFunctor.obj y) ⟶ Y),
      (c.inv.as.app ⟨b⟩).toNatTrans.app y ≫ (c.hom.as.app ⟨b⟩).toNatTrans.app y ≫ f = f := by
    intro y Y f
    rw [← CategoryTheory.Category.assoc, hc2, CategoryTheory.Category.id_comp]
  have hθ : ∀ qq : (twoFibreProductStack q πL).toSchPseudofunctor.obj ⟨b⟩,
      ((twoFibreProductComm.{0, 1} q πL ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) c ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0})
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) l π).symm).hom.as.app ⟨b⟩).toNatTrans.app qq =
        qq.iso.hom ≫ (c.hom.as.app ⟨b⟩).toNatTrans.app qq.snd := by
    intro qq
    simp only [Iso.trans_hom, Iso.symm_hom, twoFibreProductComm,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    simp
    try erw [CategoryTheory.Category.comp_id]
    rfl
  let G : Limits.CategoricalPullback (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π |>.app ⟨b⟩).toFunctor
        (l.app ⟨b⟩).toFunctor ⥤
      (twoFibreProductStack q πL).toSchPseudofunctor.obj ⟨b⟩ := {
    obj z := ⟨z.fst.fst, z.snd,
      z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
        (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd,
      (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
        (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv,
      by
        calc (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd) ≫
              ((c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv)
            = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                ((c.inv.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                  (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd) ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv := by
              simp only [CategoryTheory.Category.assoc]
          _ = 𝟙 _ := by
              rw [hc2]
              try erw [CategoryTheory.Category.id_comp]
              rw [← CategoryTheory.Category.assoc ((π.app ⟨b⟩).toFunctor.map z.iso.hom)
                    ((π.app ⟨b⟩).toFunctor.map z.iso.inv) z.fst.iso.inv,
                  ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
                  Iso.hom_inv_id],
      by
        calc ((c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
              (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv) ≫
              (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd)
            = (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫
                ((z.fst.iso.inv ≫ z.fst.iso.hom) ≫
                  (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                    (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd) := by
              simp only [CategoryTheory.Category.assoc]
          _ = 𝟙 _ := by
              rw [show z.fst.iso.inv ≫ z.fst.iso.hom = 𝟙 _ from Iso.inv_hom_id _]
              try erw [CategoryTheory.Category.id_comp]
              rw [← CategoryTheory.Category.assoc ((π.app ⟨b⟩).toFunctor.map z.iso.inv)
                    ((π.app ⟨b⟩).toFunctor.map z.iso.hom) ((c.inv.as.app ⟨b⟩).toNatTrans.app z.snd),
                  ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp, hc1]⟩
    map {z z'} k := ⟨k.fst.fst, k.snd, by
      have hnat : (π.app ⟨b⟩).toFunctor.map ((l.app ⟨b⟩).toFunctor.map k.snd) ≫
            (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd =
          (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd ≫ (πL.app ⟨b⟩).toFunctor.map k.snd :=
        (c.inv.as.app ⟨b⟩).toNatTrans.naturality k.snd
      have kw : k.fst.snd ≫ z'.iso.hom = z.iso.hom ≫ (l.app ⟨b⟩).toFunctor.map k.snd := k.w
      calc (q.app ⟨b⟩).toFunctor.map k.fst.fst ≫
            (z'.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z'.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd)
          = ((q.app ⟨b⟩).toFunctor.map k.fst.fst ≫ z'.fst.iso.hom) ≫
              (π.app ⟨b⟩).toFunctor.map z'.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd := by
            simp only [CategoryTheory.Category.assoc]
        _ = (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map k.fst.snd) ≫
              (π.app ⟨b⟩).toFunctor.map z'.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd := by rw [k.fst.w]
        _ = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map k.fst.snd ≫
              (π.app ⟨b⟩).toFunctor.map z'.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd := by
            simp only [CategoryTheory.Category.assoc]
        _ = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map (k.fst.snd ≫ z'.iso.hom) ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd := by
            rw [← CategoryTheory.Category.assoc ((π.app ⟨b⟩).toFunctor.map k.fst.snd)
                  ((π.app ⟨b⟩).toFunctor.map z'.iso.hom)
                  ((c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd),
                ← CategoryTheory.Functor.map_comp]
        _ = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map (z.iso.hom ≫
              (l.app ⟨b⟩).toFunctor.map k.snd) ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z'.snd := by rw [kw]
        _ = (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd) ≫
              (πL.app ⟨b⟩).toFunctor.map k.snd := by
            simp only [CategoryTheory.Category.assoc, CategoryTheory.Functor.map_comp, hnat]⟩
    map_id z := by
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> rfl
    map_comp f g := by
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> rfl }
  have hGobj : ∀ z, G.obj z = ⟨z.fst.fst, z.snd,
      z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
        (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd,
      (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
        (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv,
      by
        calc (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
              (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd) ≫
              ((c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv)
            = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                ((c.inv.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                  (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd) ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv := by
              simp only [CategoryTheory.Category.assoc]
          _ = 𝟙 _ := by
              rw [hc2]
              try erw [CategoryTheory.Category.id_comp]
              rw [← CategoryTheory.Category.assoc ((π.app ⟨b⟩).toFunctor.map z.iso.hom)
                    ((π.app ⟨b⟩).toFunctor.map z.iso.inv) z.fst.iso.inv,
                  ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                  CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
                  Iso.hom_inv_id],
      by
        calc ((c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
              (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫ z.fst.iso.inv) ≫
              (z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd)
            = (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
                (π.app ⟨b⟩).toFunctor.map z.iso.inv ≫
                ((z.fst.iso.inv ≫ z.fst.iso.hom) ≫
                  (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
                    (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd) := by
              simp only [CategoryTheory.Category.assoc]
          _ = 𝟙 _ := by
              rw [show z.fst.iso.inv ≫ z.fst.iso.hom = 𝟙 _ from Iso.inv_hom_id _]
              try erw [CategoryTheory.Category.id_comp]
              rw [← CategoryTheory.Category.assoc ((π.app ⟨b⟩).toFunctor.map z.iso.inv)
                    ((π.app ⟨b⟩).toFunctor.map z.iso.hom) ((c.inv.as.app ⟨b⟩).toNatTrans.app z.snd),
                  ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp, hc1]⟩ :=
    fun _ => rfl
  have hGmap_fst : ∀ {z z'} (k : z ⟶ z'), (G.map k).fst = k.fst.fst := fun k => rfl
  have hGmap_snd : ∀ {z z'} (k : z ⟶ z'), (G.map k).snd = k.snd := fun k => rfl
  have hGobj2 : ∀ z, (G.obj z).iso.hom =
      z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
        (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd := fun _ => rfl
  have hsndcomp : ∀ {z z'} (k : z ⟶ z'),
      ((TauCeti.Stack.twoFiberProduct.liftApp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) l
          (pulledCurvePiece q l c) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL)
          (twoFibreProductLift_sndIso q π _ _ _) ⟨b⟩).map (G.map k)).fst.snd =
        (l.app ⟨b⟩).toFunctor.map k.snd := by
    intro z z' k
    rfl
  refine (CategoryTheory.Equivalence.mk _ G ?_ ?_).isEquivalence_functor
  · exact NatIso.ofComponents (fun qq => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
      (by
        simp [hGobj2, TauCeti.Stack.twoFiberProduct.liftApp, twoFibreProductLift_app_obj_iso_hom, twoFibreProductComm, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_app, CategoryTheory.Oplax.StrongTrans.vcomp_app, CategoryTheory.Oplax.LaxTrans.comp_app, hθ qq, hc1, twoFibreProductLift_sndIso_hom_app, TauCeti.Stack.twoFiberProduct.snd_app_toFunctor, TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
        change qq.iso.hom ≫ (c.hom.as.app ⟨b⟩).toNatTrans.app qq.snd ≫ 𝟙 _ ≫
            (π.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (c.inv.as.app ⟨b⟩).toNatTrans.app qq.snd = qq.iso.hom
        simp only [CategoryTheory.Functor.map_id]
        try erw [CategoryTheory.Category.id_comp]
        try erw [CategoryTheory.Category.id_comp]
        simp only [hc1, CategoryTheory.Category.comp_id]))
      (fun f => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, hGmap_fst]
          rfl
        · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
          simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, hGmap_snd]
          rfl)
  · exact NatIso.ofComponents (fun z => CategoryTheory.Limits.CategoricalPullback.mkIso
      (CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) z.iso.symm (by
        simp [hGobj2, TauCeti.Stack.twoFiberProduct.liftApp, twoFibreProductLift_app_obj_iso_hom, twoFibreProductComm, hθ, hc2', ← CategoryTheory.Functor.map_comp, TauCeti.Stack.twoFiberProduct.snd_app_toFunctor, TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
        change z.fst.iso.hom = z.fst.iso.hom ≫ (π.app ⟨b⟩).toFunctor.map z.iso.hom ≫
            (c.inv.as.app ⟨b⟩).toNatTrans.app z.snd ≫ (c.hom.as.app ⟨b⟩).toNatTrans.app z.snd ≫
              𝟙 _ ≫ (π.app ⟨b⟩).toFunctor.map z.iso.inv
        simp only [hc2', ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id]))
      (Iso.refl _) (by
        simp [TauCeti.Stack.twoFiberProduct.liftApp, twoFibreProductLift_sndIso_hom_app,
          TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
        change z.iso.inv ≫ z.iso.hom = 𝟙 _
        simp [Iso.inv_hom_id]))
      (fun {X Y} f => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · change (G.map f).fst ≫ 𝟙 _ = 𝟙 _ ≫ f.fst.fst
            simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, hGmap_fst]
          · change (l.app ⟨b⟩).toFunctor.map f.snd ≫ Y.iso.inv = X.iso.inv ≫ f.fst.snd
            rw [show X.iso.inv ≫ f.fst.snd =
                X.iso.inv ≫ (f.fst.snd ≫ Y.iso.hom) ≫ Y.iso.inv by
                  simp [CategoryTheory.Category.assoc]]
            have kw : f.fst.snd ≫ Y.iso.hom =
                X.iso.hom ≫ (l.app ⟨b⟩).toFunctor.map f.snd := f.w
            rw [kw]
            simp [CategoryTheory.Category.assoc]
        · change (G.map f).snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
          simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, hGmap_snd])

/-- Curves glued at one node, pulled back to a Deligne–Mumford stack: the two sections meet, the
pieces and the node are closed in the curves, and the
functions on the curves are the pairs of functions on the pieces that agree at the node. -/
theorem OneNodeFamily.pulled {D C L R Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} {πR : StackInGroupoids.Hom R D} (N : OneNodeFamily π πL πR)
    (q : StackInGroupoids.Hom Q D) (hQ : IsDeligneMumford Q)
    (hU : IsDeligneMumford (twoFibreProductStack q π))
    (hL : IsDeligneMumford (twoFibreProductStack q πL))
    (hR : IsDeligneMumford (twoFibreProductStack q πR)) :
    let l := pulledCurvePiece q N.l N.overL
    let r := pulledCurvePiece q N.r N.overR
    let s := pulledCurveSection q N.s N.sectionL
    let t := pulledCurveSection q N.t N.sectionR
    (∃ ν : Cell(Q, twoFibreProductStack q π; t.vcomp r, s.vcomp l),
      pulledCurveSection_over q N.t N.sectionR ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t (pulledCurvePiece_over q N.r N.overR) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) t r _).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ν _ =
        pulledCurveSection_over q N.s N.sectionL ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s (pulledCurvePiece_over q N.l N.overL) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s l _).symm) ∧
      HodgeAtoms.Stack.IsClosedImmersion l ∧ HodgeAtoms.Stack.IsClosedImmersion r ∧
      HodgeAtoms.Stack.IsClosedImmersion (s.vcomp l) ∧ FunctionsGlue hU hL hR hQ l r (s.vcomp l) := by
  classical
  obtain ⟨T, aT, haT_E, haT_S⟩ := hQ.exists_etale_atlas
  set d : StackInGroupoids.Hom (schemeStack T) D := aT.vcomp q with hd
  obtain ⟨V, VL, VR, VZ, v, jL, jR, iL, iR, vL, vR, vZ, hgl⟩ := N.glued T d
  obtain ⟨hv_E, hv_S, hjL, hjR, hiL, hiR, hpush, hchartL, hchartR, hchartZ⟩ := hgl
  haveI : AlgebraicGeometry.IsClosedImmersion jL := hjL
  haveI : AlgebraicGeometry.IsClosedImmersion jR := hjR
  haveI : AlgebraicGeometry.IsClosedImmersion iL := hiL
  haveI : AlgebraicGeometry.IsClosedImmersion iR := hiR
  haveI : AlgebraicGeometry.IsClosedImmersion (jL ≫ iL) :=
    AlgebraicGeometry.IsClosedImmersion.comp jL iL
  have hCartC : IsTwoCartesian (pulledCurveBaseMap π aT (Iso.refl _))
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} d π)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q π) aT :=
    twoFibreProduct_changeOfFirstFactor_isTwoCartesian d q π aT (Iso.refl _)
      (pulledCurveBaseMap π aT (Iso.refl _)) (pulledCurveBaseMap_over π aT (Iso.refl _))
      (twoFibreProductLift_sndIso q π _ _ _) (by
        ext t x
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app,
          Pseudofunctor.StrongTrans.isoMk_inv_as_app,
          CategoryTheory.Functor.map_id,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp [pulledCurveBaseMap_over, twoFibreProductComm,
          TauCeti.Stack.twoFiberProduct.liftCompFst,
          TauCeti.Stack.twoFiberProduct.liftCompSnd,
          TauCeti.Stack.twoFiberProduct.liftIso_hom,
          TauCeti.Stack.twoFiberProduct.liftIso_inv,
          twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app,
          twoFibreProductLift_app_obj_iso_hom, twoFibreProductLift_app_obj_fst,
          twoFibreProductLift_app_obj_snd,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id]
        try erw [CategoryTheory.Functor.map_id]
        try erw [CategoryTheory.Functor.map_id]
        simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        show x.iso.hom = 𝟙 ((d.app t).toFunctor.obj x.fst) ≫ x.iso.hom
        exact (CategoryTheory.Category.id_comp _).symm)
  have hBC_E := isRepresentableWith_fst_of_isTwoCartesian hCartC haT_E
  have hBC_S := isRepresentableWith_fst_of_isTwoCartesian hCartC haT_S
  let swapHom : StackInGroupoids.Hom (twoFibreProductStack π d) (twoFibreProductStack d π) :=
    TauCeti.Stack.twoFiberProduct.swap.{1, 0} π d
  have hswapEquiv : swapHom.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro b
    show ((TauCeti.Stack.twoFiberProduct.swap.{1, 0} π d).app ⟨Opposite.op b⟩).toFunctor.IsEquivalence
    rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
    exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_swap _ _
  have hswap_E := IsRepresentableWith.of_fiberwiseEquiv swapHom hswapEquiv
    (HoldsViaSome @Etale) (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
      have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
      rw [hid]; infer_instance⟩)
  have hswap_S := IsRepresentableWith.of_fiberwiseEquiv swapHom hswapEquiv
    (HoldsViaSome @Surjective) (fun S => ⟨⟨S, 𝟙 (yoneda.obj S), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, by
      have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by simp
      rw [hid]; infer_instance⟩)
  have hw'_E := IsRepresentableWith.etale_comp _ _
    (IsRepresentableWith.etale_comp _ _ hv_E hswap_E) hBC_E
  have hw'_S := IsRepresentableWith.surjective_comp _ _
    (IsRepresentableWith.surjective_comp _ _ hv_S hswap_S) hBC_S
  let z : StackInGroupoids.Hom (twoFibreProductStack d π) (twoFibreProductStack q π) :=
    pulledCurveBaseMap π aT (Iso.refl _)
  let w : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack q π) :=
    (v.vcomp swapHom).vcomp z
  have hwE : IsRepresentableWith (HoldsViaSome @Etale) w := hw'_E
  have hwS : IsRepresentableWith (HoldsViaSome @Surjective) w := hw'_S
  let ε : Cell(schemeStack V, C;
      w.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} q π),
      v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π d)) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) (v.vcomp swapHom) z _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (v.vcomp swapHom)
        (twoFibreProductLift_sndIso q π _ _ _) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) v swapHom _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{1,0} π d)
  have hLegL := pulledCurvePiece_isTwoCartesian q N.l N.overL
  have hLegR := pulledCurvePiece_isTwoCartesian q N.r N.overR
  have hZ := isTwoCartesian_paste_left hLegL (nodePulledSection q N.s N.sectionL) rfl rfl
  obtain ⟨kL,hLsq⟩ := nodePulledChart hLegL hchartL w ε
  obtain ⟨kR,hRsq⟩ := nodePulledChart hLegR hchartR w ε
  obtain ⟨kZ,hZsq⟩ := nodePulledChart hZ hchartZ w ε
  refine ⟨⟨TauCeti.Stack.twoFiberProduct.isoMk _ _
    ((pulledCurveSection_over q N.t N.sectionR ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q N.t N.sectionR)
          (pulledCurvePiece_over q N.r N.overR) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q N.t N.sectionR)
          (pulledCurvePiece q N.r N.overR) _).symm).symm ≪≫
      (pulledCurveSection_over q N.s N.sectionL ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q N.s N.sectionL)
          (pulledCurvePiece_over q N.l N.overL) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q N.s N.sectionL)
          (pulledCurvePiece q N.l N.overL) _).symm))
    (((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
          (twoFibreProductLift_sndIso q π _ _ _) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          (twoFibreProductLift_sndIso q πR _ _ _) _ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _)) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.node) ≪≫
      ((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
          (twoFibreProductLift_sndIso q π _ _ _) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          (twoFibreProductLift_sndIso q πL _ _ _) _ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm)) (by
      have hfstinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
          (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
          (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
          ((twoFibreProductLift_fstIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
        intro F G H K f g A B θ t k
        have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
          (twoFibreProductLift_fstIso f g A B θ).hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          twoFibreProductLift_fstIso_hom_app, CategoryTheory.Category.id_comp] at h
        exact h
      have hsndinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
          (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
          (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
          ((twoFibreProductLift_sndIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
        intro F G H K f g A B θ t k
        have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
          (twoFibreProductLift_sndIso f g A B θ).hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          twoFibreProductLift_sndIso_hom_app, CategoryTheory.Category.id_comp] at h
        exact h
      ext t x
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        Iso.trans_hom, Iso.symm_hom,
        twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app,
        TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
        TauCeti.Stack.twoFiberProduct.liftIso_hom, Iso.symm_inv,
        hfstinv, hsndinv]
      simp only [pulledCurveBaseMap_over, pulledCurveSection_over, pulledCurveSection,
        pulledCurvePiece, pulledCurvePiece_over,
        Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Functor.comp_obj,
        twoFibreProductLift_app_obj_iso_hom]
      simp [TauCeti.Stack.twoFiberProduct.liftCompFst,
        TauCeti.Stack.twoFiberProduct.liftCompSnd,
        twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app,
        hfstinv, hsndinv]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      have hSiso : (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.s)
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm)).app t).toFunctor.obj
          x).iso.hom =
        (N.sectionL.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) := by
        change (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm).hom.as.app t).toNatTrans.app
            x) = _
        simp only [Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
          Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      have hTiso : (((twoFibreProductLift q πR (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.t)
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm)).app t).toFunctor.obj
          x).iso.hom =
        (N.sectionR.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) := by
        change (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm).hom.as.app t).toNatTrans.app
            x) = _
        simp only [Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
          Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      have hLiso : (((twoFibreProductLift q π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL)
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL ≫ N.l)
              (twoFibreProductComm.{0, 1} q πL ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.overL ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.l π).symm)).app t).toFunctor.obj
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm)).app t).toFunctor.obj
              x)).iso.hom =
          (N.sectionL.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) ≫
            (N.overL.hom.as.app t).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL).app t).toFunctor.obj
                (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.s)
                  (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
                    (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm)).app t).toFunctor.obj
                  x)) := by
        change (((twoFibreProductComm.{0, 1} q πL ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.overL ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0})
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.l π).symm).hom.as.app t).toNatTrans.app
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm)).app t).toFunctor.obj
              x)) = _
        simp only [Iso.trans_hom, Iso.symm_hom, twoFibreProductComm,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        rw [hSiso]
        simp
        try erw [CategoryTheory.Category.comp_id]
      have hRiso : (((twoFibreProductLift q π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πR)
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR ≫ N.r)
              (twoFibreProductComm.{0, 1} q πR ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.overR ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.r π).symm)).app t).toFunctor.obj
            (((twoFibreProductLift q πR (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.t)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm)).app t).toFunctor.obj
              x)).iso.hom =
          (N.sectionR.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) ≫
            (N.overR.hom.as.app t).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR).app t).toFunctor.obj
                (((twoFibreProductLift q πR (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.t)
                  (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
                    (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm)).app t).toFunctor.obj
                  x)) := by
        change (((twoFibreProductComm.{0, 1} q πR ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.overR ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0})
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.r π).symm).hom.as.app t).toNatTrans.app
            (((twoFibreProductLift q πR (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.t)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm)).app t).toFunctor.obj
              x)) = _
        simp only [Iso.trans_hom, Iso.symm_hom, twoFibreProductComm,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        rw [hTiso]
        simp
        try erw [CategoryTheory.Category.comp_id]
      have hnode : (N.sectionR.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) ≫
            (N.overR.hom.as.app t).toNatTrans.app ((N.t.app t).toFunctor.obj ((q.app t).toFunctor.obj x)) ≫
            (π.app t).toFunctor.map ((N.node.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x)) =
          (N.sectionL.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) ≫
            (N.overL.hom.as.app t).toNatTrans.app ((N.s.app t).toFunctor.obj ((q.app t).toFunctor.obj x)) := by
        have h := congrArg (fun η => (η.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x)) N.node_over
        simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] at h
        simp at h
        try erw [CategoryTheory.Category.id_comp] at h
        try erw [CategoryTheory.Category.comp_id] at h
        try erw [CategoryTheory.Category.id_comp] at h
        try erw [CategoryTheory.Category.comp_id] at h
        exact h
      change (((twoFibreProductLift q π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL)
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL ≫ N.l)
              (twoFibreProductComm.{0, 1} q πL ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.overL ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) N.l π).symm)).app t).toFunctor.obj
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionL ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.s πL).symm)).app t).toFunctor.obj
              x)).iso.hom =
          (((twoFibreProductLift q π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πR)
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR ≫ N.r)
              (twoFibreProductComm.{0, 1} q πR ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.overR ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πR) N.r π).symm)).app t).toFunctor.obj
            (((twoFibreProductLift q πR (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ N.t)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q N.sectionR ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q N.t πR).symm)).app t).toFunctor.obj
              x)).iso.hom ≫
            (π.app t).toFunctor.map ((N.node.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x))
      rw [hLiso, hRiso, CategoryTheory.Category.assoc]
      exact hnode.symm), ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply Iso.ext
    simp
  · exact isClosedImmersion_of_isTwoCartesian_of_locallyLiftable hLsq
      (locallyLiftable_of_isRepresentableWith w hwE hwS)
      (schemeStackMap_isClosedImmersion iL)
  · exact isClosedImmersion_of_isTwoCartesian_of_locallyLiftable hRsq
      (locallyLiftable_of_isRepresentableWith w hwE hwS)
      (schemeStackMap_isClosedImmersion iR)
  · exact isClosedImmersion_of_isTwoCartesian_of_locallyLiftable hZsq
      (locallyLiftable_of_isRepresentableWith w hwE hwS)
      (schemeStackMap_isClosedImmersion (jL ≫ iL))
  · exact structureSheaf_glued_square hU hL hR hQ _ _ _ w hwE hwS hpush
      ⟨kL, hLsq⟩ ⟨kR, hRsq⟩ ⟨kZ, hZsq⟩

/-- The square of pulled-back curves over `g : Q ⟶ W` is cartesian. -/
theorem pulledCurveBaseMap_cartesian {D L W Q : StackInGroupoids.{0}} (πL : StackInGroupoids.Hom L D)
    {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} (g : StackInGroupoids.Hom Q W)
    (e : Cell(Q, D; g.vcomp p, q)) :
    ∃ sq : TwoCartesianSquareAt (Y := (twoFibreProductStack q πL).toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) g (pulledCurveBaseMap πL g e)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL),
      cartesianSquareCell sq = pulledCurveBaseMap_over πL g e := by
  classical
  have hlift : ∀ b : Scheme.{0}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{1, 0}
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) g (pulledCurveBaseMap πL g e)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL)
        (pulledCurveBaseMap_over πL g e)).app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have h2 := twoFibreProduct_changeOfFirstFactor_lift_isEquivalence q p πL g e
      (pulledCurveBaseMap πL g e) (pulledCurveBaseMap_over πL g e)
      (twoFibreProductLift_sndIso p πL _ _ _) (by
        have h := twoFibreProductLift_comm p πL
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL ≫ g)
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL)
          (Bicategory.associator (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) g p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) e ≪≫
            twoFibreProductComm.{0, 1} q πL)
        simpa only [Iso.trans_hom] using h) b
    have hiso : (TauCeti.Stack.twoFiberProduct.lift.{1, 0} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) g (pulledCurveBaseMap πL g e) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) (pulledCurveBaseMap_over πL g e)) ≅ (TauCeti.Stack.twoFiberProduct.lift.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) (pulledCurveBaseMap πL g e) (pulledCurveBaseMap_over πL g e).symm) ≫ (TauCeti.Stack.twoFiberProduct.swap.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL)) :=
      TauCeti.Stack.twoFiberProduct.isoMk _ _ (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _ ≪≫
        ((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
            (TauCeti.Stack.twoFiberProduct.swapCompFst _ _) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _).symm) (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _ ≪≫
        ((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
            (TauCeti.Stack.twoFiberProduct.swapCompSnd _ _) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _).symm) (by
        ext t k
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app,
          Pseudofunctor.StrongTrans.isoMk_inv_as_app,
          TauCeti.Stack.twoFiberProduct.swap_app_toFunctor,
          CategoryTheory.Limits.CategoricalPullback.swap_obj,
          TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
          TauCeti.Stack.twoFiberProduct.liftIso_hom,
          Iso.symm_inv, CategoryTheory.Functor.map_id,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp [TauCeti.Stack.twoFiberProduct.liftCompFst,
          TauCeti.Stack.twoFiberProduct.liftCompSnd,
          TauCeti.Stack.twoFiberProduct.swapCompFst,
          TauCeti.Stack.twoFiberProduct.swapCompSnd,
          TauCeti.Stack.twoFiberProduct.liftIso_hom,
          TauCeti.Stack.twoFiberProduct.liftIso_inv,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.comp_id]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        rfl)
    have hψ : (((TauCeti.Stack.twoFiberProduct.lift.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) (pulledCurveBaseMap πL g e) (pulledCurveBaseMap_over πL g e).symm) ≫ (TauCeti.Stack.twoFiberProduct.swap.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL))).app ⟨b⟩).toFunctor.IsEquivalence := by
      haveI := h2
      have hcomp : (((TauCeti.Stack.twoFiberProduct.lift.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) (pulledCurveBaseMap πL g e) (pulledCurveBaseMap_over πL g e).symm) ≫ (TauCeti.Stack.twoFiberProduct.swap.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL))).app ⟨b⟩).toFunctor =
          ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) (pulledCurveBaseMap πL g e) (pulledCurveBaseMap_over πL g e).symm).app ⟨b⟩).toFunctor ⋙ ((TauCeti.Stack.twoFiberProduct.swap.{1, 0} g (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p πL)).app ⟨b⟩).toFunctor := rfl
      rw [hcomp]
      infer_instance
    haveI := hψ
    exact Functor.isEquivalence_of_iso (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp hiso.symm ⟨b⟩))
  refine ⟨TwoCartesianSquareAt.mk {
    isGroupoidValued_source := fun T => inferInstance
    isGroupoidValued_target := fun T => StackInGroupoids.isGroupoid W T
    isGroupoidValued_base := fun T => StackInGroupoids.isGroupoid Q T
    apex := (twoFibreProductStack q πL).toSchPseudofunctor
    fst := pulledCurveBaseMap πL g e
    snd := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL
    comm := pulledCurveBaseMap_over πL g e
    isEquivalence := fun b => by
      have hi : Pseudofunctor.StrongTrans.isoApp (pulledCurveBaseMap_over πL g e) ⟨b⟩ =
          Iso.mk ((pulledCurveBaseMap_over πL g e).hom.as.app ⟨b⟩)
            ((pulledCurveBaseMap_over πL g e).inv.as.app ⟨b⟩)
            (congrArg (fun m => m.as.app ⟨b⟩) (pulledCurveBaseMap_over πL g e).hom_inv_id)
            (congrArg (fun m => m.as.app ⟨b⟩) (pulledCurveBaseMap_over πL g e).inv_hom_id) := by
        apply Iso.ext
        exact Pseudofunctor.StrongTrans.isoApp_hom _ _
      rw [hi]
      exact hlift b } rfl HEq.rfl HEq.rfl, by
    rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]⟩

/-- The pulled-back section over `Q` maps to the one over `W`. -/
theorem pulledCurveSection_baseChange {D L W Q : StackInGroupoids.{0}} {πL : StackInGroupoids.Hom L D}
    {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} (g : StackInGroupoids.Hom Q W)
    (e : Cell(Q, D; g.vcomp p, q)) (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL)) :
    let s' := pulledCurveSection q s c
    let k := pulledCurveBaseMap πL g e
    ∃ κ : Cell(Q, twoFibreProductStack p πL; s'.vcomp k, g.vcomp (pulledCurveSection p s c)),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (pulledCurveSection_over q s c) g ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s' _ g ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' (pulledCurveBaseMap_over πL g e).symm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s' k _).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ _ =
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g (pulledCurveSection_over p s c) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) g (pulledCurveSection p s c) _).symm := by
  classical
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk _ _
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (pulledCurveSection_over q s c) g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q s c) _ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
          (pulledCurveBaseMap_over πL g e).symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
          (pulledCurveBaseMap πL g e) _).symm).symm ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g
          (pulledCurveSection_over p s c) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g (pulledCurveSection p s c) _).symm))
    ((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
          (twoFibreProductLift_sndIso p πL _ _ _) ≪≫
        twoFibreProductLift_sndIso q πL _ _ _) ≪≫
      ((Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _
          (twoFibreProductLift_sndIso p πL _ _ _) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e _).symm)) (by
      have hfstinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
          (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
          (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
          ((twoFibreProductLift_fstIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
        intro F G H K f g A B θ t k
        have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
          (twoFibreProductLift_fstIso f g A B θ).hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          twoFibreProductLift_fstIso_hom_app, CategoryTheory.Category.id_comp] at h
        exact h
      have hsndinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
          (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
          (t : LocallyDiscrete Scheme.{0}ᵒᵖ) (k : K.obj t),
          ((twoFibreProductLift_sndIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
        intro F G H K f g A B θ t k
        have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
          (twoFibreProductLift_sndIso f g A B θ).hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          twoFibreProductLift_sndIso_hom_app, CategoryTheory.Category.id_comp] at h
        exact h
      ext t x
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        Iso.trans_hom, Iso.symm_hom,
        twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app,
        TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
        TauCeti.Stack.twoFiberProduct.liftIso_hom, Iso.symm_inv,
        hfstinv, hsndinv]
      simp only [pulledCurveBaseMap_over, pulledCurveSection_over, pulledCurveSection,
        pulledCurveBaseMap,
        Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Functor.comp_obj,
        twoFibreProductLift_app_obj_iso_hom]
      simp [TauCeti.Stack.twoFiberProduct.liftCompFst,
        TauCeti.Stack.twoFiberProduct.liftCompSnd,
        twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app,
        hfstinv, hsndinv]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      try erw [CategoryTheory.Functor.map_id]
      try erw [CategoryTheory.Category.id_comp]
      try erw [CategoryTheory.Category.comp_id]
      have hL : (((g.vcomp (twoFibreProductLift p πL (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) (p ≫ s)
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p c ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) p s πL).symm))).app t).toFunctor.obj
          x).iso.hom =
        (c.hom.as.app t).toNatTrans.app ((p.app t).toFunctor.obj ((g.app t).toFunctor.obj x)) := by
        change (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p c ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) p s πL).symm).hom.as.app t).toNatTrans.app
            ((g.app t).toFunctor.obj x)) = _
        simp only [Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
          Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      have hθq : (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ s)
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm)).app t).toFunctor.obj
          x).iso.hom =
        (c.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) := by
        change (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
              (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm).hom.as.app t).toNatTrans.app
            x) = _
        simp only [Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
          Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
          CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
        simp
        erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      have hθk : ((Bicategory.associator (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) g p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) e ≪≫
            twoFibreProductComm.{0, 1} q πL).hom.as.app t).toNatTrans.app
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm)).app t).toFunctor.obj
              x) =
          (e.hom.as.app t).toNatTrans.app x ≫
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm)).app t).toFunctor.obj
              x).iso.hom := by
        simp only [Iso.trans_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          twoFibreProductLift_app_obj_fst]
        simp [twoFibreProductComm, twoFibreProductLift_app_obj_fst]
        rfl
      have hR : ((((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm)).vcomp
            (twoFibreProductLift p πL (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL ≫ g)
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL)
              (Bicategory.associator (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) g p ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) e ≪≫
                twoFibreProductComm.{0, 1} q πL))).app t).toFunctor.obj x).iso.hom =
          (e.hom.as.app t).toNatTrans.app x ≫
            (c.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) := by
        change ((Bicategory.associator (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) g p ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q πL) e ≪≫
            twoFibreProductComm.{0, 1} q πL).hom.as.app t).toNatTrans.app
            (((twoFibreProductLift q πL (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor) (q ≫ s)
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
                (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q c ≪≫
                (Bicategory.associator (B := SchPseudofunctor.{0}) q s πL).symm)).app t).toFunctor.obj
              x) = _
        rw [hθk, hθq]
      rw [hL, hR]
      have hnat : (e.hom.as.app t).toNatTrans.app x ≫
            (c.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x) =
          (c.hom.as.app t).toNatTrans.app ((p.app t).toFunctor.obj ((g.app t).toFunctor.obj x)) ≫
            (πL.app t).toFunctor.map ((s.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app x)) :=
        (c.hom.as.app t).toNatTrans.naturality ((e.hom.as.app t).toNatTrans.app x)
      have heinv : (e.hom.as.app t).toNatTrans.app x ≫ (e.inv.as.app t).toNatTrans.app x = 𝟙 _ := by
        have h := congrArg (fun m => (m.as.app t).toNatTrans.app x) e.hom_inv_id
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
        exact h
      calc (c.hom.as.app t).toNatTrans.app ((p.app t).toFunctor.obj ((g.app t).toFunctor.obj x))
          = (c.hom.as.app t).toNatTrans.app ((p.app t).toFunctor.obj ((g.app t).toFunctor.obj x)) ≫
              (πL.app t).toFunctor.map ((s.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app x)) ≫
              (πL.app t).toFunctor.map ((s.app t).toFunctor.map ((e.inv.as.app t).toNatTrans.app x)) := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, heinv]
            simp
            try erw [CategoryTheory.Functor.map_id]
            try erw [CategoryTheory.Functor.map_id]
            try erw [CategoryTheory.Category.comp_id]
        _ = ((e.hom.as.app t).toNatTrans.app x ≫
              (c.hom.as.app t).toNatTrans.app ((q.app t).toFunctor.obj x)) ≫
              (πL.app t).toFunctor.map ((s.app t).toFunctor.map ((e.inv.as.app t).toNatTrans.app x)) := by
            rw [hnat, CategoryTheory.Category.assoc]), ?_⟩
  apply Iso.ext
  simp

end HodgeAtoms.Stack
