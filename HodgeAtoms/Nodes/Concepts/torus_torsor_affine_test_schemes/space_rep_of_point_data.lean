module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.yoneda_unit_pullback_component

/-!
# A space representation from point data

Public copy of the point-data construction of a space representation: a fibrewise morphism
assignment with injectivity, surjectivity and pullback compatibility presents the
2-fibre product by its scheme of parameters.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

lemma strongTrans_pull_nat {G_st : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (t : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans G_st)
    (a₀ : G_st.obj ⟨op T⟩)
    (hmka : a₀ = (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (w : W₁ ⟶ T) :
    let ht (W : Scheme.{u}) (w' : W ⟶ T) :
        (G_st.map w'.op.toLoc).toFunctor.obj a₀ ≅
          (t.app ⟨op W⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) :=
      eqToIso (congrArg ((G_st.map w'.op.toLoc).toFunctor.obj) hmka) ≪≫
        eqToIso (show (G_st.map w'.op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          (Pseudofunctor.yonedaPullbackApp G_st T
            ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) by
              have hobj : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W)
                  (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) = w' := rfl
              rw [← hobj]
              exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G_st T
                ((t.app ⟨op T⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩
                (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩)).symm) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st T t ⟨op W⟩)).symm.app
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩)
    (G_st.map s.op.toLoc).toFunctor.map (ht W₁ w).hom ≫
      ((t.naturality s.op.toLoc).inv.toNatTrans.app
        (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w⟩⟩)) ≫
      (ht W₂ (s ≫ w)).inv =
    ((G_st.mapComp' w.op.toLoc s.op.toLoc (s ≫ w).op.toLoc rfl).inv.toNatTrans.app a₀) := by
  intro ht
  let ht_old (W : Scheme.{u}) (w' : W ⟶ T) :
      (G_st.map w'.op.toLoc).toFunctor.obj a₀ ≅
        (t.app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) :=
    eqToIso (congrArg ((G_st.map w'.op.toLoc).toFunctor.obj) hmka) ≪≫
      (Cat.Hom.toNatIso (t.naturality w'.op.toLoc)).symm.app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≪≫
      (t.app ⟨op W⟩).toFunctor.mapIso
        (eqToIso (show (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w' ≫ 𝟙 T⟩⟩) = ⟨⟨w'⟩⟩ by simp))
  have hht : ht = ht_old := by
    funext W w'
    exact yonedaUnitPullbackComponent_eq t a₀ hmka W w'
  rw [hht]
  let a_T := (t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have hmc : G_st.mapComp' w.op.toLoc s.op.toLoc (s ≫ w).op.toLoc rfl =
      G_st.mapComp w.op.toLoc s.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp G_st w.op.toLoc s.op.toLoc
  rw [hmc]
  have hcomp_inv := Pseudofunctor.StrongTrans.naturality_comp_inv_app t w.op.toLoc s.op.toLoc
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have hEqW : (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w ≫ 𝟙 T⟩⟩) = ⟨⟨w⟩⟩ := by simp
  have hEqSW : (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from ⟨⟨(s ≫ w) ≫ 𝟙 T⟩⟩) = ⟨⟨s ≫ w⟩⟩ := by
    simp
  have hnat_s := ((Cat.Hom.toNatIso (t.naturality s.op.toLoc)).inv.naturality (eqToHom hEqW))
  have hnat_mc := ((Cat.Hom.toNatIso (G_st.mapComp w.op.toLoc s.op.toLoc)).inv.naturality
    (eqToHom hmka))
  have hsub : ∀ {X Y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op W₂⟩} (f₁ f₂ : X ⟶ Y),
      f₁ = f₂ := fun {X Y} f₁ f₂ => by
    have : Subsingleton (X ⟶ Y) :=
      inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from X).down ⟶
          (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from Y).down))
    exact Subsingleton.elim f₁ f₂
  change ((G_st.map s.op.toLoc).toFunctor.map
      (eqToHom (congrArg ((G_st.map w.op.toLoc).toFunctor.obj) hmka) ≫
        (((t.naturality w.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
          (t.app ⟨op W₁⟩).toFunctor.map (eqToHom hEqW)))) ≫
      ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w⟩⟩) ≫
      (((t.app ⟨op W₂⟩).toFunctor.map (eqToHom hEqSW.symm) ≫
        ((t.naturality (s ≫ w).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩)) ≫
        eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm) = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  have hnat_s_assoc : ∀ {Z : G_st.obj ⟨op W₂⟩}
      (k : (t.app ⟨op W₂⟩).toFunctor.obj ⟨⟨s ≫ w⟩⟩ ⟶ Z),
      ((G_st.map s.op.toLoc).toFunctor.map ((t.app ⟨op W₁⟩).toFunctor.map (eqToHom hEqW))) ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w⟩⟩) ≫ k =
      ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w ≫ 𝟙 T⟩⟩) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map s.op.toLoc).toFunctor.map (eqToHom hEqW))) ≫ k :=
    fun k =>
      (Category.assoc _ _ k).symm.trans ((congrArg (· ≫ k) hnat_s).trans (Category.assoc _ _ k))
  erw [hnat_s_assoc]
  have hmap_comp_eq :
      ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map s.op.toLoc).toFunctor.map (eqToHom hEqW))) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map (eqToHom hEqSW.symm)) =
      (t.app ⟨op W₂⟩).toFunctor.map
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app
          ⟨⟨𝟙 T⟩⟩) :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ (hsub _ _))
  have hmap_comp_assoc : ∀ {Z : G_st.obj ⟨op W₂⟩}
      (k : (t.app ⟨op W₂⟩).toFunctor.obj ⟨⟨(s ≫ w) ≫ 𝟙 T⟩⟩ ⟶ Z),
      ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map s.op.toLoc).toFunctor.map (eqToHom hEqW))) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map (eqToHom hEqSW.symm)) ≫ k =
      ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app
            ⟨⟨𝟙 T⟩⟩)) ≫ k := fun k =>
    (Category.assoc _ _ k).symm.trans (congrArg (· ≫ k) hmap_comp_eq)
  erw [Category.assoc ((t.app ⟨op W₂⟩).toFunctor.map (eqToHom hEqSW.symm)), hmap_comp_assoc]
  have hcomp_rearr :
      ((G_st.map s.op.toLoc).toFunctor.map
          ((t.naturality w.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩)) ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w ≫ 𝟙 T⟩⟩) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app
            ⟨⟨𝟙 T⟩⟩)) ≫
        ((t.naturality (s ≫ w).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩) =
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T) := by
    have h1 : ((G_st.mapComp w.op.toLoc s.op.toLoc).hom.toNatTrans.app a_T) ≫
        ((G_st.map s.op.toLoc).toFunctor.map
          ((t.naturality w.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩)) ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w ≫ 𝟙 T⟩⟩) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app
            ⟨⟨𝟙 T⟩⟩)) =
        ((t.naturality (s ≫ w).op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩) := hcomp_inv.symm
    have h2 := congrArg (fun k =>
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T) ≫
      k ≫ ((t.naturality (s ≫ w).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩)) h1
    have hinv_t : ((t.naturality (s ≫ w).op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
        ((t.naturality (s ≫ w).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩) = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality (w.op.toLoc ≫ s.op.toLoc)) ⟨⟨𝟙 T⟩⟩
    have hinv_mc : ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T) ≫
        ((G_st.mapComp w.op.toLoc s.op.toLoc).hom.toNatTrans.app a_T) = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app (G_st.mapComp w.op.toLoc s.op.toLoc) a_T
    erw [hinv_t] at h2
    erw [Category.comp_id ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T)] at h2
    erw [← Category.assoc, ← Category.assoc, hinv_mc, Category.id_comp,
      Category.assoc, Category.assoc] at h2
    exact h2
  have hrearr' :
      ((G_st.map s.op.toLoc).toFunctor.map
          ((t.naturality w.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩)) ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app ⟨⟨w ≫ 𝟙 T⟩⟩) ≫
        ((t.app ⟨op W₂⟩).toFunctor.map
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app
            ⟨⟨𝟙 T⟩⟩)) ≫
        ((t.naturality (s ≫ w).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
        eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm =
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T) ≫
        eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm := by
    have h := congrArg
      (· ≫ eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm) hcomp_rearr
    erw [Category.assoc, Category.assoc, Category.assoc] at h
    exact h
  erw [hrearr']
  have hnat_mc' : ((G_st.map s.op.toLoc).toFunctor.map
        (eqToHom (congrArg ((G_st.map w.op.toLoc).toFunctor.obj) hmka))) ≫
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T) ≫
      eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm =
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a₀) := by
    have h1 := congrArg
      (· ≫ eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm) hnat_mc
    change ((G_st.map s.op.toLoc).toFunctor.map ((G_st.map w.op.toLoc).toFunctor.map (eqToHom hmka)) ≫
        ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a_T)) ≫
        eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm =
      ((G_st.mapComp w.op.toLoc s.op.toLoc).inv.toNatTrans.app a₀ ≫
        (G_st.map (s ≫ w).op.toLoc).toFunctor.map (eqToHom hmka)) ≫
        eqToHom (congrArg ((G_st.map (s ≫ w).op.toLoc).toFunctor.obj) hmka).symm at h1
    rw [eqToHom_map (G_st.map w.op.toLoc).toFunctor,
      eqToHom_map (G_st.map (s ≫ w).op.toLoc).toFunctor] at h1
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id] at h1
    exact h1
  exact hnat_mc'

/-- A fibrewise morphism assignment with the stated injectivity, surjectivity, and pullback
compatibility presents the 2-fibre product by its scheme of parameters. -/
theorem spaceRep_of_point_data {G_st : SchPseudofunctor.{u}}
    {P_left T E_left : Scheme.{u}} (eps_left : E_left ⟶ P_left) (pi_left : E_left ⟶ T)
    (β₀ : G_st.obj ⟨op P_left⟩)
    (t : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans G_st)
    (a₀ : G_st.obj ⟨op T⟩)
    (hmka : a₀ = (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    (lamIsoOf : ∀ {W : Scheme.{u}} (eW : W ⟶ E_left),
      (G_st.map (eW ≫ eps_left).op.toLoc).toFunctor.obj β₀ ≅
        (G_st.map (eW ≫ pi_left).op.toLoc).toFunctor.obj a₀)
    (hFull : ∀ {W : Scheme.{u}} (e₁ e₂ : W ⟶ E_left),
      e₁ ≫ eps_left = e₂ ≫ eps_left → e₁ ≫ pi_left = e₂ ≫ pi_left →
      HEq (lamIsoOf e₁).hom (lamIsoOf e₂).hom → e₁ = e₂)
    (hSurj : ∀ {W : Scheme.{u}} (p : W ⟶ P_left) (w : W ⟶ T)
      (φ : (G_st.map p.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w.op.toLoc).toFunctor.obj a₀),
      ∃ (eW : W ⟶ E_left) (_ : eW ≫ eps_left = p) (_ : eW ≫ pi_left = w),
        HEq (lamIsoOf eW).hom φ)
    (hPull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (eW : W₁ ⟶ E_left),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G_st) (lamIsoOf eW).hom s
        ((s ≫ eW) ≫ eps_left) ((s ≫ eW) ≫ pi_left)
        (Category.assoc s eW eps_left).symm (Category.assoc s eW pi_left).symm =
      (lamIsoOf (s ≫ eW)).hom) :
    let πP : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P_left)).StrongTrans G_st := pointTrans G_st P_left β₀
    ∃ R : SpaceRep πP t,
      ∃ e : R.space ≅ yoneda.obj E_left,
        e.inv ≫ R.toSource = yoneda.map eps_left ∧
        e.inv ≫ R.toBase = yoneda.map pi_left := by
  classical
  let πP : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P_left)).StrongTrans G_st := pointTrans G_st P_left β₀
  let ht_pull (W : Scheme.{u}) (w : W ⟶ T) :
      (G_st.map w.op.toLoc).toFunctor.obj a₀ ≅
        (t.app ⟨op W⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) :=
    eqToIso (congrArg ((G_st.map w.op.toLoc).toFunctor.obj) hmka) ≪≫
      eqToIso (show (G_st.map w.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          (Pseudofunctor.yonedaPullbackApp G_st T
            ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) by
              have hobj : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W)
                  (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) = w := rfl
              rw [← hobj]
              exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G_st T
                ((t.app ⟨op T⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩
                (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩)).symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st T t ⟨op W⟩)).symm.app
        (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩)
  have ht_pull_nat : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (w : W₁ ⟶ T),
      (G_st.map s.op.toLoc).toFunctor.map (ht_pull W₁ w).hom ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w⟩⟩)) ≫
        (ht_pull W₂ (s ≫ w)).inv =
      ((G_st.mapComp' w.op.toLoc s.op.toLoc (s ≫ w).op.toLoc rfl).inv.toNatTrans.app a₀) :=
    fun s w => strongTrans_pull_nat t a₀ hmka s w
  let isoOf {W : Scheme.{u}} (eW : W ⟶ E_left) :
      (πP.app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩) ≅
        (t.app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩) :=
    lamIsoOf eW ≪≫ ht_pull W (eW ≫ pi_left)
  let eqF (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj E_left)).obj ⟨b⟩ ⥤
        CategoricalPullback (πP.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        let eW : b.unop ⟶ E_left := pt (yoneda.obj E_left) x
        CategoricalPullback.mk
          (show ULift.{u + 1} (Discrete (b.unop ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩)
          (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩)
          (isoOf eW)
      map := fun {x y} k =>
        eqToHom (congrArg
          (fun eW : b.unop ⟶ E_left =>
            CategoricalPullback.mk
              (show ULift.{u + 1} (Discrete (b.unop ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩)
              (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩)
              (isoOf eW))
          (hom_eq (yoneda.obj E_left) k))
      map_id := by intro; exact eqToHom_refl _ _
      map_comp := by intros; exact (eqToHom_trans _ _).symm }
  have hdisc_sub : ∀ {α : Type u} {X Y : ULift.{u + 1} (Discrete α)} (f₁ f₂ : X ⟶ Y), f₁ = f₂ :=
    fun {α} {X} {Y} f₁ f₂ => by
      rcases X with ⟨⟨x⟩⟩; rcases Y with ⟨⟨y⟩⟩; rcases f₁ with ⟨⟨h₁⟩⟩; rcases f₂ with ⟨⟨h₂⟩⟩; rfl
  have heqF_equiv : ∀ b : Scheme.{u}ᵒᵖ, (eqF b).IsEquivalence := fun b => by
    let W := b.unop
    have : (eqF b).Faithful := ⟨fun {x y} f₁ f₂ _ => hdisc_sub f₁ f₂⟩
    have : (eqF b).Full := ⟨fun {x y} f => by
      let e₁ : W ⟶ E_left := pt (yoneda.obj E_left) x
      let e₂ : W ⟶ E_left := pt (yoneda.obj E_left) y
      have hp : e₁ ≫ eps_left = e₂ ≫ eps_left := hom_eq (yoneda.obj P_left) f.fst
      have hw : e₁ ≫ pi_left = e₂ ≫ pi_left := hom_eq (yoneda.obj T) f.snd
      have hcomm : (πP.app ⟨b⟩).toFunctor.map f.fst ≫ (isoOf e₂).hom =
          (isoOf e₁).hom ≫ (t.app ⟨b⟩).toFunctor.map f.snd := f.w
      have hlam_eq : (lamIsoOf e₁).hom =
          eqToHom (by rw [hp]) ≫ (lamIsoOf e₂).hom ≫ eqToHom (by rw [hw]) := by
        have hf1 : (πP.app ⟨b⟩).toFunctor.map f.fst =
            eqToHom (congrArg (fun p : W ⟶ P_left =>
              (G_st.map p.op.toLoc).toFunctor.obj β₀) hp) := rfl
        have hf2 : (t.app ⟨b⟩).toFunctor.map f.snd =
            (t.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨e₁ ≫ pi_left⟩⟩ :
              ULift.{u + 1} (Discrete (W ⟶ T))) = ⟨⟨e₂ ≫ pi_left⟩⟩ by rw [hw])) := by
          congr 1
          exact hdisc_sub _ _
        have hht_gen : ∀ (w₁ w₂ : W ⟶ T) (h : w₁ = w₂),
            (ht_pull W w₁).hom ≫ (t.app ⟨b⟩).toFunctor.map
              (eqToHom (show (⟨⟨w₁⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) = ⟨⟨w₂⟩⟩ by rw [h])) =
            eqToHom (congrArg (fun w : W ⟶ T => (G_st.map w.op.toLoc).toFunctor.obj a₀) h) ≫
              (ht_pull W w₂).hom := by
          intro w₁ w₂ h; subst h
          erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
            Category.id_comp]
        have hht : (ht_pull W (e₁ ≫ pi_left)).hom ≫ (t.app ⟨b⟩).toFunctor.map f.snd =
            eqToHom (congrArg (fun w : W ⟶ T => (G_st.map w.op.toLoc).toFunctor.obj a₀) hw) ≫
              (ht_pull W (e₂ ≫ pi_left)).hom := by
          rw [hf2]
          exact hht_gen (e₁ ≫ pi_left) (e₂ ≫ pi_left) hw
        rw [hf1] at hcomm
        change eqToHom _ ≫ (lamIsoOf e₂).hom ≫ (ht_pull W (e₂ ≫ pi_left)).hom =
          ((lamIsoOf e₁).hom ≫ (ht_pull W (e₁ ≫ pi_left)).hom) ≫
            (t.app ⟨b⟩).toFunctor.map f.snd at hcomm
        rw [Category.assoc (lamIsoOf e₁).hom, hht] at hcomm
        have h2 := congrArg (· ≫ (ht_pull W (e₂ ≫ pi_left)).inv) hcomm
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
        have h3 := congrArg (· ≫ eqToHom (congrArg
          (fun w : W ⟶ T => (G_st.map w.op.toLoc).toFunctor.obj a₀) hw.symm)) h2.symm
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h3
        exact h3
      have hheq_of_eqToHom : ∀ {p₁ p₂ : W ⟶ P_left} {w₁ w₂ : W ⟶ T}
          (hp' : p₁ = p₂) (hw' : w₁ = w₂)
          (f₁ : (G_st.map p₁.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₁.op.toLoc).toFunctor.obj a₀)
          (f₂ : (G_st.map p₂.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₂.op.toLoc).toFunctor.obj a₀),
          f₁ = eqToHom (by rw [hp']) ≫ f₂ ≫ eqToHom (by rw [hw']) → HEq f₁ f₂ := by
        intro p₁ p₂ w₁ w₂ hp' hw' f₁ f₂ h
        subst hp' hw'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
        exact heq_of_eq h
      have he_eq : e₁ = e₂ := hFull e₁ e₂ hp hw (hheq_of_eqToHom hp hw _ _ hlam_eq)
      have hxy : x = y := by
        rcases x with ⟨⟨x'⟩⟩; rcases y with ⟨⟨y'⟩⟩
        change x' = y' at he_eq
        subst he_eq; rfl
      refine ⟨eqToHom hxy, ?_⟩
      apply CategoricalPullback.hom_ext
      · exact hdisc_sub _ _
      · exact hdisc_sub _ _⟩
    have : (eqF b).EssSurj := ⟨fun c => by
      let p : W ⟶ P_left := pt (yoneda.obj P_left) c.fst
      let w : W ⟶ T := pt (yoneda.obj T) c.snd
      let φ : (G_st.map p.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w.op.toLoc).toFunctor.obj a₀ :=
        c.iso.hom ≫ (ht_pull W w).inv
      obtain ⟨eW, heW_eps, heW_π, hlam_heq⟩ := hSurj p w φ
      have hlam_match : (lamIsoOf eW).hom ≫ eqToHom (by rw [heW_π]) =
          eqToHom (by rw [heW_eps]) ≫ φ := by
        have hgen : ∀ {p₁ p₂ : W ⟶ P_left} {w₁ w₂ : W ⟶ T} (hp' : p₁ = p₂) (hw' : w₁ = w₂)
            (f₁ : (G_st.map p₁.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₁.op.toLoc).toFunctor.obj a₀)
            (f₂ : (G_st.map p₂.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₂.op.toLoc).toFunctor.obj a₀),
            HEq f₁ f₂ → f₁ ≫ eqToHom (by rw [hw']) = eqToHom (by rw [hp']) ≫ f₂ := by
          intro p₁ p₂ w₁ w₂ hp' hw' f₁ f₂ h
          subst hp' hw'
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
          exact eq_of_heq h
        exact hgen heW_eps heW_π _ _ hlam_heq
      refine ⟨(show ULift.{u + 1} (Discrete (W ⟶ E_left)) from ⟨⟨eW⟩⟩), ⟨?_⟩⟩
      have hfst_eq : (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩) = c.fst := by
        rw [heW_eps]; rfl
      have hsnd_eq : (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩) = c.snd := by
        rw [heW_π]; rfl
      refine CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_
      change (πP.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c.iso.hom =
        ((lamIsoOf eW).hom ≫ (ht_pull W (eW ≫ pi_left)).hom) ≫
          (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq)
      have h1 : (πP.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) =
          eqToHom (congrArg (fun p' : W ⟶ P_left =>
            (G_st.map p'.op.toLoc).toFunctor.obj β₀) heW_eps) := rfl
      have hht_eq : ∀ (w' : W ⟶ T) (h : w' = w),
          (ht_pull W w').hom ≫
            (t.app ⟨b⟩).toFunctor.map (eqToHom (show (⟨⟨w'⟩⟩ :
              ULift.{u + 1} (Discrete (W ⟶ T))) = c.snd by rw [h]; rfl)) =
          eqToHom (by rw [h]) ≫ (ht_pull W w).hom := by
        intro w' h; subst h
        erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
          Category.id_comp]
      rw [h1, Category.assoc (lamIsoOf eW).hom, hht_eq (eW ≫ pi_left) heW_π]
      erw [← Category.assoc (lamIsoOf eW).hom, hlam_match, Category.assoc]
      dsimp only [φ]
      erw [Category.assoc c.iso.hom, Iso.inv_hom_id, Category.comp_id]
      rfl⟩
    exact {}
  have heqF_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj E_left)).map u.toLoc).toFunctor ⋙ eqF b' ≅
        eqF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP t u := by
    intro b b' u
    let W₁ := b.unop
    let W₂ := b'.unop
    let s : W₂ ⟶ W₁ := u.unop
    refine NatIso.ofComponents (fun x => ?_) (fun {x y} k => by
      have hxy : x = y := by
        rcases x with ⟨⟨x'⟩⟩; rcases y with ⟨⟨y'⟩⟩
        have h := hom_eq (yoneda.obj E_left) k
        change x' = y' at h
        subst h; rfl
      subst hxy
      have hk : k = 𝟙 x := hdisc_sub k (𝟙 x)
      subst hk
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])
    let eW : W₁ ⟶ E_left := pt (yoneda.obj E_left) x
    let p₁ := eW ≫ eps_left
    let w₁ := eW ≫ pi_left
    let p₂ := (s ≫ eW) ≫ eps_left
    let w₂ := (s ≫ eW) ≫ pi_left
    have hsp : p₂ = s ≫ p₁ := Category.assoc s eW eps_left
    have hsw : w₂ = s ≫ w₁ := Category.assoc s eW pi_left
    refine CategoricalPullback.mkIso
      (eqToIso (show (show ULift.{u + 1} (Discrete (W₂ ⟶ P_left)) from ⟨⟨p₂⟩⟩) = ⟨⟨s ≫ p₁⟩⟩ by
        rw [hsp]))
      (eqToIso (show (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from ⟨⟨w₂⟩⟩) = ⟨⟨s ≫ w₁⟩⟩ by
        rw [hsw])) ?_
    have htfp_iso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP t u).obj ((eqF b).obj x)).iso.hom =
        ((G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl).hom.toNatTrans.app β₀) ≫
          (G_st.map s.op.toLoc).toFunctor.map (isoOf eW).hom ≫
          ((t.naturality s.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w₁⟩⟩)) :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} πP t u ((eqF b).obj x)
    let hp_eq : (show ULift.{u + 1} (Discrete (W₂ ⟶ P_left)) from ⟨⟨p₂⟩⟩) = ⟨⟨s ≫ p₁⟩⟩ := by
      rw [hsp]
    let hw_eq : (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from ⟨⟨w₂⟩⟩) = ⟨⟨s ≫ w₁⟩⟩ := by
      rw [hsw]
    change (πP.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP t u).obj ((eqF b).obj x)).iso.hom =
      (isoOf (s ≫ eW)).hom ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq)
    rw [htfp_iso]
    have hht_sw : (ht_pull W₂ w₂).hom ≫
        (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq) =
        eqToHom (by rw [hsw]) ≫ (ht_pull W₂ (s ≫ w₁)).hom := by
      have hgen : ∀ (q : W₂ ⟶ T) (hq : w₂ = q),
          (ht_pull W₂ w₂).hom ≫
            (t.app ⟨b'⟩).toFunctor.map (eqToHom (show (⟨⟨w₂⟩⟩ :
              ULift.{u + 1} (Discrete (W₂ ⟶ T))) = ⟨⟨q⟩⟩ by rw [hq])) =
          eqToHom (by rw [hq]) ≫ (ht_pull W₂ q).hom := by
        intro q hq; subst hq
        erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
          Category.id_comp]
      exact hgen (s ≫ w₁) hsw
    change (πP.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) ≫
        ((G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl).hom.toNatTrans.app β₀) ≫
          (G_st.map s.op.toLoc).toFunctor.map ((lamIsoOf eW).hom ≫ (ht_pull W₁ w₁).hom) ≫
            ((t.naturality s.op.toLoc).inv.toNatTrans.app
              (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w₁⟩⟩)) =
      ((lamIsoOf (s ≫ eW)).hom ≫ (ht_pull W₂ w₂).hom) ≫
        (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq)
    rw [Category.assoc (lamIsoOf (s ≫ eW)).hom, hht_sw,
      ← Category.assoc (lamIsoOf (s ≫ eW)).hom]
    apply (cancel_mono (ht_pull W₂ (s ≫ w₁)).inv).1
    rw [CategoryTheory.Functor.map_comp]
    erw [Category.assoc ((πP.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq)),
      Category.assoc ((G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl).hom.toNatTrans.app β₀),
      Category.assoc ((G_st.map s.op.toLoc).toFunctor.map (lamIsoOf eW).hom),
      Category.assoc ((G_st.map s.op.toLoc).toFunctor.map (lamIsoOf eW).hom),
      Category.assoc ((G_st.map s.op.toLoc).toFunctor.map (ht_pull W₁ w₁).hom),
      Category.assoc ((lamIsoOf (s ≫ eW)).hom ≫ eqToHom (by rw [hsw] :
        (G_st.map w₂.op.toLoc).toFunctor.obj a₀ = (G_st.map (s ≫ w₁).op.toLoc).toFunctor.obj a₀)),
      Iso.hom_inv_id, Category.comp_id]
    erw [ht_pull_nat s w₁]
    have hmc_left :
        (πP.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) ≫
          ((G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl).hom.toNatTrans.app β₀) =
        ((G_st.mapComp' p₁.op.toLoc s.op.toLoc p₂.op.toLoc (by rw [hsp]; rfl)).hom.toNatTrans.app
          β₀) := by
      have hgen : ∀ (q : W₂ ⟶ P_left) (hq : p₂ = q),
          (πP.app ⟨b'⟩).toFunctor.map (eqToHom (show (⟨⟨p₂⟩⟩ :
              ULift.{u + 1} (Discrete (W₂ ⟶ P_left))) = ⟨⟨q⟩⟩ by rw [hq])) ≫
            ((G_st.mapComp' p₁.op.toLoc s.op.toLoc q.op.toLoc
              (by rw [← hq, hsp]; rfl)).hom.toNatTrans.app β₀) =
          ((G_st.mapComp' p₁.op.toLoc s.op.toLoc p₂.op.toLoc
            (by rw [hsp]; rfl)).hom.toNatTrans.app β₀) := by
        intro q hq; subst hq
        erw [eqToHom_refl, (πP.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
      exact hgen (s ≫ p₁) hsp
    have hmc_right :
        ((G_st.mapComp' w₁.op.toLoc s.op.toLoc (s ≫ w₁).op.toLoc rfl).inv.toNatTrans.app a₀) =
        ((G_st.mapComp' w₁.op.toLoc s.op.toLoc w₂.op.toLoc (by rw [hsw]; rfl)).inv.toNatTrans.app
            a₀) ≫
          eqToHom (by rw [hsw]) := by
      have hgen : ∀ (q : W₂ ⟶ T) (hq : w₂ = q),
          ((G_st.mapComp' w₁.op.toLoc s.op.toLoc q.op.toLoc
              (by rw [← hq, hsw]; rfl)).inv.toNatTrans.app a₀) =
          ((G_st.mapComp' w₁.op.toLoc s.op.toLoc w₂.op.toLoc
              (by rw [hsw]; rfl)).inv.toNatTrans.app a₀) ≫
            eqToHom (by rw [hq]) := by
        intro q hq; subst hq
        erw [eqToHom_refl, Category.comp_id]
      exact hgen (s ≫ w₁) hsw
    erw [← Category.assoc ((πP.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq)), hmc_left,
      hmc_right, ← Category.assoc ((G_st.map s.op.toLoc).toFunctor.map (lamIsoOf eW).hom),
      ← Category.assoc ((G_st.mapComp' p₁.op.toLoc s.op.toLoc p₂.op.toLoc _).hom.toNatTrans.app β₀)]
    congr 1
    exact hPull s eW
  let R : SpaceRep πP t :=
    { space := yoneda.obj E_left
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj E_left
      equiv := eqF
      isEquivalence := heqF_equiv
      naturality := heqF_nat }
  refine ⟨R, Iso.refl (yoneda.obj E_left), ?_, ?_⟩
  · ext b x; rfl
  · ext b x; rfl


/-- Inverting both sides of an equation between composites of isomorphisms. -/
private theorem pull_naturality_inverse {D : Type*} [Category D] {A B C E : D}
    (k : A ≅ B) (n : C ≅ B) (h : E ≅ C) (c : E ≅ A)
    (w : k.hom ≫ n.inv ≫ h.inv = c.inv) : h.hom ≫ n.hom ≫ k.inv = c.hom := by
  have h' : k ≪≫ n.symm ≪≫ h.symm = c.symm := Iso.ext w
  simpa using congrArg Iso.inv h'

/-- The diagram chase behind naturality of the comparison with a fibre product, in any category. -/
private theorem pull_naturality_chase {D : Type*} [Category D]
    {A₂ X₂ X₁ Z₁ Z₂ Z₃ Z₄ Y₁ B₂ Y₂ A₁ B₁ : D}
    (H₂ : A₂ ≅ X₂) {m₁ : X₂ ⟶ X₁} {n₁ : X₁ ⟶ Z₁} {f : Z₁ ⟶ Z₄} {n₂ : Z₄ ⟶ Y₁}
    {k₁ : Z₁ ⟶ Z₂} {l : Z₂ ⟶ Z₃} {k₂ : Z₃ ⟶ Z₄} {e₁ : A₂ ⟶ A₁} {h₁ : A₁ ⟶ X₁}
    {c : A₁ ⟶ Z₂} {c' : Z₃ ⟶ B₁} {h₂ : B₁ ⟶ Y₁} {d : A₂ ⟶ Z₂} {d' : Z₃ ⟶ B₂}
    {e₂ : B₂ ⟶ B₁} {l₂ : A₂ ⟶ B₂} {t₂ : B₂ ⟶ Y₂} {m₂ : Y₂ ⟶ Y₁}
    (hf : f = k₁ ≫ l ≫ k₂) (hm₁ : H₂.hom ≫ m₁ = e₁ ≫ h₁) (hn₁ : h₁ ≫ n₁ ≫ k₁ = c)
    (hn₂ : k₂ ≫ n₂ = c' ≫ h₂) (hm₂ : t₂ ≫ m₂ = e₂ ≫ h₂) (hc : e₁ ≫ c = d)
    (hc' : d' ≫ e₂ = c') (hl : (d ≫ l) ≫ d' = l₂) :
    m₁ ≫ n₁ ≫ f ≫ n₂ = (H₂.inv ≫ l₂ ≫ t₂) ≫ m₂ := by
  subst hf hc hc' hl hn₁
  rw [← cancel_epi H₂.hom, reassoc_of% hm₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hn₂, hm₂]

/-- Transporting a pseudofunctor pullback comparison along an equality of the composite
morphism: the comparison for the composite equals the comparison for the factored composite,
precomposed with the equality transport. -/
theorem mapComp'_eqToHom_hom_congr {F : SchPseudofunctor.{u}} {X₁ Y Z : Scheme.{u}}
    (f₁ : Y ⟶ X₁) (s : Z ⟶ Y) (sf₁ : Z ⟶ X₁) (h : sf₁ = s ≫ f₁) (x : F.obj ⟨op X₁⟩) :
    eqToHom (congrArg (fun k => (F.map k.op.toLoc).toFunctor.obj x) h) ≫
        (F.mapComp' f₁.op.toLoc s.op.toLoc (s ≫ f₁).op.toLoc rfl).hom.toNatTrans.app x =
      (F.mapComp' f₁.op.toLoc s.op.toLoc sf₁.op.toLoc (by simp only [h, ← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app x := by
  subst h
  exact Category.id_comp _

/-- Transporting a pseudofunctor pullback comparison along an equality of the composite
morphism: the inverse comparison for the factored composite equals the inverse comparison for
the composite followed by the equality transport. -/
theorem mapComp'_eqToHom_inv_congr {F : SchPseudofunctor.{u}} {X₂ Y Z : Scheme.{u}}
    (f₂ : Y ⟶ X₂) (s : Z ⟶ Y) (sf₂ : Z ⟶ X₂) (h : sf₂ = s ≫ f₂) (y : F.obj ⟨op X₂⟩) :
    (F.mapComp' f₂.op.toLoc s.op.toLoc sf₂.op.toLoc (by simp only [h, ← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app y ≫
        eqToHom (congrArg (fun k => (F.map k.op.toLoc).toFunctor.obj y) h) =
      (F.mapComp' f₂.op.toLoc s.op.toLoc (s ≫ f₂).op.toLoc rfl).inv.toNatTrans.app y := by
  subst h
  exact Category.comp_id _

/-- A fibrewise morphism assignment with the stated injectivity, surjectivity, and pullback
compatibility presents the 2-fibre product by its scheme of parameters, for an arbitrary first
strong transformation from a representable presheaf with the given value at the identity. -/
theorem spaceRep_of_point_data' {G_st : SchPseudofunctor.{u}}
    {P_left T E_left : Scheme.{u}} (eps_left : E_left ⟶ P_left) (pi_left : E_left ⟶ T)
    (β₀ : G_st.obj ⟨op P_left⟩)
    (t₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P_left)).StrongTrans G_st)
    (hmka₁ : β₀ = (t₁.app ⟨op P_left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (P_left ⟶ P_left)) from ⟨⟨𝟙 P_left⟩⟩))
    (t : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans G_st)
    (a₀ : G_st.obj ⟨op T⟩)
    (hmka : a₀ = (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    (lamIsoOf : ∀ {W : Scheme.{u}} (eW : W ⟶ E_left),
      (G_st.map (eW ≫ eps_left).op.toLoc).toFunctor.obj β₀ ≅
        (G_st.map (eW ≫ pi_left).op.toLoc).toFunctor.obj a₀)
    (hFull : ∀ {W : Scheme.{u}} (e₁ e₂ : W ⟶ E_left),
      e₁ ≫ eps_left = e₂ ≫ eps_left → e₁ ≫ pi_left = e₂ ≫ pi_left →
      HEq (lamIsoOf e₁).hom (lamIsoOf e₂).hom → e₁ = e₂)
    (hSurj : ∀ {W : Scheme.{u}} (p : W ⟶ P_left) (w : W ⟶ T)
      (φ : (G_st.map p.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w.op.toLoc).toFunctor.obj a₀),
      ∃ (eW : W ⟶ E_left) (_ : eW ≫ eps_left = p) (_ : eW ≫ pi_left = w),
        HEq (lamIsoOf eW).hom φ)
    (hPull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (eW : W₁ ⟶ E_left),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G_st) (lamIsoOf eW).hom s
        ((s ≫ eW) ≫ eps_left) ((s ≫ eW) ≫ pi_left)
        (Category.assoc s eW eps_left).symm (Category.assoc s eW pi_left).symm =
      (lamIsoOf (s ≫ eW)).hom) :
    ∃ R : SpaceRep t₁ t,
      ∃ e : R.space ≅ yoneda.obj E_left,
        e.inv ≫ R.toSource = yoneda.map eps_left ∧
        e.inv ≫ R.toBase = yoneda.map pi_left := by
  classical
  let ht_pull (W : Scheme.{u}) (w : W ⟶ T) :
      (G_st.map w.op.toLoc).toFunctor.obj a₀ ≅
        (t.app ⟨op W⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) :=
    eqToIso (congrArg ((G_st.map w.op.toLoc).toFunctor.obj) hmka) ≪≫
      eqToIso (show (G_st.map w.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          (Pseudofunctor.yonedaPullbackApp G_st T
            ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) by
              have hobj : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W)
                  (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩) = w := rfl
              rw [← hobj]
              exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G_st T
                ((t.app ⟨op T⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩
                (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩)).symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st T t ⟨op W⟩)).symm.app
        (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨w⟩⟩)
  have ht_pull_nat : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (w : W₁ ⟶ T),
      (G_st.map s.op.toLoc).toFunctor.map (ht_pull W₁ w).hom ≫
        ((t.naturality s.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w⟩⟩)) ≫
        (ht_pull W₂ (s ≫ w)).inv =
      ((G_st.mapComp' w.op.toLoc s.op.toLoc (s ≫ w).op.toLoc rfl).inv.toNatTrans.app a₀) :=
    fun s w => strongTrans_pull_nat t a₀ hmka s w
  let ht₁_pull (W : Scheme.{u}) (w : W ⟶ P_left) :
      (G_st.map w.op.toLoc).toFunctor.obj β₀ ≅
        (t₁.app ⟨op W⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨w⟩⟩) :=
    eqToIso (congrArg ((G_st.map w.op.toLoc).toFunctor.obj) hmka₁) ≪≫
      eqToIso (show (G_st.map w.op.toLoc).toFunctor.obj
          ((t₁.app ⟨op P_left⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (P_left ⟶ P_left)) from ⟨⟨𝟙 P_left⟩⟩)) =
          (Pseudofunctor.yonedaPullbackApp G_st P_left
            ((t₁.app ⟨op P_left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (P_left ⟶ P_left)) from ⟨⟨𝟙 P_left⟩⟩)) ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨w⟩⟩) by
              have hobj : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P_left) (op W)
                  (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨w⟩⟩) = w := rfl
              rw [← hobj]
              exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G_st P_left
                ((t₁.app ⟨op P_left⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (P_left ⟶ P_left)) from ⟨⟨𝟙 P_left⟩⟩)) ⟨op W⟩
                (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨w⟩⟩)).symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st P_left t₁ ⟨op W⟩)).symm.app
        (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨w⟩⟩)
  have ht₁_pull_nat : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (w : W₁ ⟶ P_left),
      (G_st.map s.op.toLoc).toFunctor.map (ht₁_pull W₁ w).hom ≫
        ((t₁.naturality s.op.toLoc).inv.toNatTrans.app
          (show ULift.{u + 1} (Discrete (W₁ ⟶ P_left)) from ⟨⟨w⟩⟩)) ≫
        (ht₁_pull W₂ (s ≫ w)).inv =
      ((G_st.mapComp' w.op.toLoc s.op.toLoc (s ≫ w).op.toLoc rfl).inv.toNatTrans.app β₀) :=
    fun s w => strongTrans_pull_nat t₁ β₀ hmka₁ s w
  let isoOf {W : Scheme.{u}} (eW : W ⟶ E_left) :
      (t₁.app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩) ≅
        (t.app ⟨op W⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩) :=
    (ht₁_pull W (eW ≫ eps_left)).symm ≪≫ lamIsoOf eW ≪≫ ht_pull W (eW ≫ pi_left)
  let eqF (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj E_left)).obj ⟨b⟩ ⥤
        CategoricalPullback (t₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        let eW : b.unop ⟶ E_left := pt (yoneda.obj E_left) x
        CategoricalPullback.mk
          (show ULift.{u + 1} (Discrete (b.unop ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩)
          (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩)
          (isoOf eW)
      map := fun {x y} k =>
        eqToHom (congrArg
          (fun eW : b.unop ⟶ E_left =>
            CategoricalPullback.mk
              (show ULift.{u + 1} (Discrete (b.unop ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩)
              (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩)
              (isoOf eW))
          (hom_eq (yoneda.obj E_left) k))
      map_id := by intro; exact eqToHom_refl _ _
      map_comp := by intros; exact (eqToHom_trans _ _).symm }
  have hdisc_sub : ∀ {α : Type u} {X Y : ULift.{u + 1} (Discrete α)} (f₁ f₂ : X ⟶ Y), f₁ = f₂ :=
    fun {α} {X} {Y} f₁ f₂ => by
      rcases X with ⟨⟨x⟩⟩; rcases Y with ⟨⟨y⟩⟩; rcases f₁ with ⟨⟨h₁⟩⟩; rcases f₂ with ⟨⟨h₂⟩⟩; rfl
  have heqF_equiv : ∀ b : Scheme.{u}ᵒᵖ, (eqF b).IsEquivalence := fun b => by
    let W := b.unop
    have : (eqF b).Faithful := ⟨fun {x y} f₁ f₂ _ => hdisc_sub f₁ f₂⟩
    have : (eqF b).Full := ⟨fun {x y} f => by
      let e₁ : W ⟶ E_left := pt (yoneda.obj E_left) x
      let e₂ : W ⟶ E_left := pt (yoneda.obj E_left) y
      have hp : e₁ ≫ eps_left = e₂ ≫ eps_left := hom_eq (yoneda.obj P_left) f.fst
      have hw : e₁ ≫ pi_left = e₂ ≫ pi_left := hom_eq (yoneda.obj T) f.snd
      have hcomm : (t₁.app ⟨b⟩).toFunctor.map f.fst ≫ (isoOf e₂).hom =
          (isoOf e₁).hom ≫ (t.app ⟨b⟩).toFunctor.map f.snd := f.w
      have hlam_eq : (lamIsoOf e₁).hom =
          eqToHom (by rw [hp]) ≫ (lamIsoOf e₂).hom ≫ eqToHom (by rw [hw]) := by
        have hisoOf_hom : ∀ (eW : W ⟶ E_left), (isoOf eW).hom =
            (ht₁_pull W (eW ≫ eps_left)).inv ≫ (lamIsoOf eW).hom ≫
              (ht_pull W (eW ≫ pi_left)).hom := fun eW => rfl
        have hht₁_gen : ∀ (p₁ p₂ : W ⟶ P_left) (h : p₁ = p₂),
            (ht₁_pull W p₁).hom ≫ (t₁.app ⟨b⟩).toFunctor.map
                (eqToHom (show (⟨⟨p₁⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ P_left))) =
                  ⟨⟨p₂⟩⟩ by rw [h])) =
              eqToHom (congrArg (fun p : W ⟶ P_left =>
                (G_st.map p.op.toLoc).toFunctor.obj β₀) h) ≫ (ht₁_pull W p₂).hom := by
          intro p₁ p₂ h; subst h
          erw [eqToHom_refl, eqToHom_refl, (t₁.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
            Category.id_comp]
        have hht_gen : ∀ (w₁ w₂ : W ⟶ T) (h : w₁ = w₂),
            (ht_pull W w₁).hom ≫ (t.app ⟨b⟩).toFunctor.map
                (eqToHom (show (⟨⟨w₁⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) =
                  ⟨⟨w₂⟩⟩ by rw [h])) =
              eqToHom (congrArg (fun w : W ⟶ T =>
                (G_st.map w.op.toLoc).toFunctor.obj a₀) h) ≫ (ht_pull W w₂).hom := by
          intro w₁ w₂ h; subst h
          erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
            Category.id_comp]
        have hf1 : (ht₁_pull W (e₁ ≫ eps_left)).hom ≫ (t₁.app ⟨b⟩).toFunctor.map f.fst =
            eqToHom (congrArg (fun p : W ⟶ P_left =>
              (G_st.map p.op.toLoc).toFunctor.obj β₀) hp) ≫
              (ht₁_pull W (e₂ ≫ eps_left)).hom := by
          have hmap : (t₁.app ⟨b⟩).toFunctor.map f.fst =
              (t₁.app ⟨b⟩).toFunctor.map
                (eqToHom (show (⟨⟨e₁ ≫ eps_left⟩⟩ :
                    ULift.{u + 1} (Discrete (W ⟶ P_left))) =
                  ⟨⟨e₂ ≫ eps_left⟩⟩ by rw [hp])) := by
            congr 1
            exact hdisc_sub _ _
          rw [hmap]
          exact hht₁_gen (e₁ ≫ eps_left) (e₂ ≫ eps_left) hp
        have hf2 : (t.app ⟨b⟩).toFunctor.map f.snd =
            (t.app ⟨b⟩).toFunctor.map
              (eqToHom (show (⟨⟨e₁ ≫ pi_left⟩⟩ :
                  ULift.{u + 1} (Discrete (W ⟶ T))) =
                ⟨⟨e₂ ≫ pi_left⟩⟩ by rw [hw])) := by
          congr 1
          exact hdisc_sub _ _
        have hf2' : (ht_pull W (e₁ ≫ pi_left)).hom ≫ (t.app ⟨b⟩).toFunctor.map f.snd =
            eqToHom (congrArg (fun w : W ⟶ T =>
              (G_st.map w.op.toLoc).toFunctor.obj a₀) hw) ≫
              (ht_pull W (e₂ ≫ pi_left)).hom := by
          rw [hf2]
          exact hht_gen (e₁ ≫ pi_left) (e₂ ≫ pi_left) hw
        have key : eqToHom (congrArg (fun p : W ⟶ P_left =>
              (G_st.map p.op.toLoc).toFunctor.obj β₀) hp) ≫ (lamIsoOf e₂).hom =
            (lamIsoOf e₁).hom ≫ eqToHom (congrArg (fun w : W ⟶ T =>
              (G_st.map w.op.toLoc).toFunctor.obj a₀) hw) := by
          have step1 : ((ht₁_pull W (e₁ ≫ eps_left)).hom ≫
                (t₁.app ⟨b⟩).toFunctor.map f.fst) ≫ (ht₁_pull W (e₂ ≫ eps_left)).inv =
              eqToHom (congrArg (fun p : W ⟶ P_left =>
                (G_st.map p.op.toLoc).toFunctor.obj β₀) hp) := by
            rw [hf1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have step2 : ((ht_pull W (e₁ ≫ pi_left)).hom ≫ (t.app ⟨b⟩).toFunctor.map f.snd) ≫
                (ht_pull W (e₂ ≫ pi_left)).inv =
              eqToHom (congrArg (fun w : W ⟶ T =>
                (G_st.map w.op.toLoc).toFunctor.obj a₀) hw) := by
            rw [hf2', Category.assoc, Iso.hom_inv_id, Category.comp_id]
          calc eqToHom (congrArg (fun p : W ⟶ P_left =>
                    (G_st.map p.op.toLoc).toFunctor.obj β₀) hp) ≫ (lamIsoOf e₂).hom
              = (ht₁_pull W (e₁ ≫ eps_left)).hom ≫ (t₁.app ⟨b⟩).toFunctor.map f.fst ≫
                  (ht₁_pull W (e₂ ≫ eps_left)).inv ≫ (lamIsoOf e₂).hom := by
                rw [← Category.assoc ((ht₁_pull W (e₁ ≫ eps_left)).hom)
                    ((t₁.app ⟨b⟩).toFunctor.map f.fst)
                    ((ht₁_pull W (e₂ ≫ eps_left)).inv ≫ (lamIsoOf e₂).hom),
                  ← Category.assoc ((ht₁_pull W (e₁ ≫ eps_left)).hom ≫
                      (t₁.app ⟨b⟩).toFunctor.map f.fst) (ht₁_pull W (e₂ ≫ eps_left)).inv
                    (lamIsoOf e₂).hom, step1]
            _ = (ht₁_pull W (e₁ ≫ eps_left)).hom ≫ ((t₁.app ⟨b⟩).toFunctor.map f.fst ≫
                  (isoOf e₂).hom) ≫ (ht_pull W (e₂ ≫ pi_left)).inv := by
                rw [hisoOf_hom e₂]
                simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = (ht₁_pull W (e₁ ≫ eps_left)).hom ≫ ((isoOf e₁).hom ≫
                  (t.app ⟨b⟩).toFunctor.map f.snd) ≫ (ht_pull W (e₂ ≫ pi_left)).inv := by
                rw [hcomm]
            _ = (lamIsoOf e₁).hom ≫ ((ht_pull W (e₁ ≫ pi_left)).hom ≫
                  (t.app ⟨b⟩).toFunctor.map f.snd ≫ (ht_pull W (e₂ ≫ pi_left)).inv) := by
                rw [hisoOf_hom e₁]
                simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
            _ = (lamIsoOf e₁).hom ≫ eqToHom (congrArg (fun w : W ⟶ T =>
                  (G_st.map w.op.toLoc).toFunctor.obj a₀) hw) := by
                rw [← Category.assoc (ht_pull W (e₁ ≫ pi_left)).hom
                    ((t.app ⟨b⟩).toFunctor.map f.snd) (ht_pull W (e₂ ≫ pi_left)).inv, step2]
        have h3 := congrArg (fun k => k ≫ eqToHom (congrArg (fun w : W ⟶ T =>
            (G_st.map w.op.toLoc).toFunctor.obj a₀) hw.symm)) key.symm
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h3
      have hheq_of_eqToHom : ∀ {p₁ p₂ : W ⟶ P_left} {w₁ w₂ : W ⟶ T}
          (hp' : p₁ = p₂) (hw' : w₁ = w₂)
          (f₁ : (G_st.map p₁.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₁.op.toLoc).toFunctor.obj a₀)
          (f₂ : (G_st.map p₂.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₂.op.toLoc).toFunctor.obj a₀),
          f₁ = eqToHom (by rw [hp']) ≫ f₂ ≫ eqToHom (by rw [hw']) → HEq f₁ f₂ := by
        intro p₁ p₂ w₁ w₂ hp' hw' f₁ f₂ h
        subst hp' hw'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
        exact heq_of_eq h
      have he_eq : e₁ = e₂ := hFull e₁ e₂ hp hw (hheq_of_eqToHom hp hw _ _ hlam_eq)
      have hxy : x = y := by
        rcases x with ⟨⟨x'⟩⟩; rcases y with ⟨⟨y'⟩⟩
        change x' = y' at he_eq
        subst he_eq; rfl
      refine ⟨eqToHom hxy, ?_⟩
      apply CategoricalPullback.hom_ext
      · exact hdisc_sub _ _
      · exact hdisc_sub _ _⟩
    have : (eqF b).EssSurj := ⟨fun c => by
      let p : W ⟶ P_left := pt (yoneda.obj P_left) c.fst
      let w : W ⟶ T := pt (yoneda.obj T) c.snd
      let φ : (G_st.map p.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w.op.toLoc).toFunctor.obj a₀ :=
        (ht₁_pull W p).hom ≫ c.iso.hom ≫ (ht_pull W w).inv
      obtain ⟨eW, heW_eps, heW_π, hlam_heq⟩ := hSurj p w φ
      have hlam_match : (lamIsoOf eW).hom ≫ eqToHom (by rw [heW_π]) =
          eqToHom (by rw [heW_eps]) ≫ φ := by
        have hgen : ∀ {p₁ p₂ : W ⟶ P_left} {w₁ w₂ : W ⟶ T} (hp' : p₁ = p₂) (hw' : w₁ = w₂)
            (f₁ : (G_st.map p₁.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₁.op.toLoc).toFunctor.obj a₀)
            (f₂ : (G_st.map p₂.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w₂.op.toLoc).toFunctor.obj a₀),
            HEq f₁ f₂ → f₁ ≫ eqToHom (by rw [hw']) = eqToHom (by rw [hp']) ≫ f₂ := by
          intro p₁ p₂ w₁ w₂ hp' hw' f₁ f₂ h
          subst hp' hw'
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
          exact eq_of_heq h
        exact hgen heW_eps heW_π _ _ hlam_heq
      refine ⟨(show ULift.{u + 1} (Discrete (W ⟶ E_left)) from ⟨⟨eW⟩⟩), ⟨?_⟩⟩
      have hfst_eq : (show ULift.{u + 1} (Discrete (W ⟶ P_left)) from ⟨⟨eW ≫ eps_left⟩⟩) = c.fst := by
        rw [heW_eps]; rfl
      have hsnd_eq : (show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨eW ≫ pi_left⟩⟩) = c.snd := by
        rw [heW_π]; rfl
      refine CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_
      change (t₁.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c.iso.hom =
        (isoOf eW).hom ≫ (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq)
      have hisoOf_hom : (isoOf eW).hom =
          (ht₁_pull W (eW ≫ eps_left)).inv ≫ (lamIsoOf eW).hom ≫
            (ht_pull W (eW ≫ pi_left)).hom := rfl
      have hht₁_gen : ∀ (p' : W ⟶ P_left) (h : p' = p),
          (ht₁_pull W p').hom ≫ (t₁.app ⟨b⟩).toFunctor.map
              (eqToHom (show (⟨⟨p'⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ P_left))) =
                c.fst by rw [h]; rfl)) =
            eqToHom (congrArg (fun q : W ⟶ P_left =>
              (G_st.map q.op.toLoc).toFunctor.obj β₀) h) ≫ (ht₁_pull W p).hom := by
        intro p' h; subst h
        erw [eqToHom_refl, eqToHom_refl, (t₁.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
          Category.id_comp]
      have hf1 : (ht₁_pull W (eW ≫ eps_left)).hom ≫
            (t₁.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) =
          eqToHom (congrArg (fun q : W ⟶ P_left =>
            (G_st.map q.op.toLoc).toFunctor.obj β₀) heW_eps) ≫ (ht₁_pull W p).hom := by
        have hmap : (t₁.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) =
            (t₁.app ⟨b⟩).toFunctor.map
              (eqToHom (show (⟨⟨eW ≫ eps_left⟩⟩ :
                  ULift.{u + 1} (Discrete (W ⟶ P_left))) =
                c.fst by rw [heW_eps]; rfl)) := by
          congr 1
        rw [hmap]
        exact hht₁_gen (eW ≫ eps_left) heW_eps
      have hht_eq : ∀ (w' : W ⟶ T) (h : w' = w),
          (ht_pull W w').hom ≫ (t.app ⟨b⟩).toFunctor.map
              (eqToHom (show (⟨⟨w'⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) =
                c.snd by rw [h]; rfl)) =
            eqToHom (by rw [h]) ≫ (ht_pull W w).hom := by
        intro w' h; subst h
        erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b⟩).toFunctor.map_id, Category.comp_id,
          Category.id_comp]
      have hmap2 : (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) =
          (t.app ⟨b⟩).toFunctor.map
            (eqToHom (show (⟨⟨eW ≫ pi_left⟩⟩ :
                ULift.{u + 1} (Discrete (W ⟶ T))) =
              c.snd by rw [heW_π]; rfl)) := by
        congr 1
      have hHT : (ht_pull W (eW ≫ pi_left)).hom ≫
            (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) =
          eqToHom (by rw [heW_π]) ≫ (ht_pull W w).hom := by
        rw [hmap2]
        exact hht_eq (eW ≫ pi_left) heW_π
      have hlam_match' : (lamIsoOf eW).hom ≫ eqToHom (by rw [heW_π]) =
          eqToHom (congrArg (fun q : W ⟶ P_left =>
            (G_st.map q.op.toLoc).toFunctor.obj β₀) heW_eps) ≫ φ := hlam_match
      have hφ : (ht₁_pull W p).hom ≫ c.iso.hom = φ ≫ (ht_pull W w).hom := by
        have hφdef : φ = (ht₁_pull W p).hom ≫ c.iso.hom ≫ (ht_pull W w).inv := rfl
        rw [hφdef]
        exact (congrArg (fun k => (ht₁_pull W p).hom ≫ k)
          ((by erw [Iso.inv_hom_id, Category.comp_id] :
              c.iso.hom ≫ ((ht_pull W w).inv ≫ (ht_pull W w).hom) = c.iso.hom).symm.trans
            (Category.assoc c.iso.hom (ht_pull W w).inv (ht_pull W w).hom).symm)).trans
          (Category.assoc ((ht₁_pull W p).hom) (c.iso.hom ≫ (ht_pull W w).inv)
            (ht_pull W w).hom).symm
      apply (cancel_epi (ht₁_pull W (eW ≫ eps_left)).hom).1
      erw [hisoOf_hom, ← Category.assoc ((ht₁_pull W (eW ≫ eps_left)).hom)
          ((t₁.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq)) c.iso.hom, hf1,
        Category.assoc (eqToHom (congrArg (fun q : W ⟶ P_left =>
            (G_st.map q.op.toLoc).toFunctor.obj β₀) heW_eps)) ((ht₁_pull W p).hom) c.iso.hom,
        hφ, ← Category.assoc (eqToHom (congrArg (fun q : W ⟶ P_left =>
            (G_st.map q.op.toLoc).toFunctor.obj β₀) heW_eps)) φ (ht_pull W w).hom,
        ← hlam_match']
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      erw [Category.assoc (lamIsoOf eW).hom (ht_pull W (eW ≫ pi_left)).hom
          ((t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq)), hHT, Category.assoc]
      rfl⟩
    exact {}
  have heqF_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj E_left)).map u.toLoc).toFunctor ⋙ eqF b' ≅
        eqF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t u := by
    intro b b' u
    let W₁ := b.unop
    let W₂ := b'.unop
    let s : W₂ ⟶ W₁ := u.unop
    refine NatIso.ofComponents (fun x => ?_) (fun {x y} k => by
      have hxy : x = y := by
        rcases x with ⟨⟨x'⟩⟩; rcases y with ⟨⟨y'⟩⟩
        have h := hom_eq (yoneda.obj E_left) k
        change x' = y' at h
        subst h; rfl
      subst hxy
      have hk : k = 𝟙 x := hdisc_sub k (𝟙 x)
      subst hk
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])
    let eW : W₁ ⟶ E_left := pt (yoneda.obj E_left) x
    let p₁ := eW ≫ eps_left
    let w₁ := eW ≫ pi_left
    let p₂ := (s ≫ eW) ≫ eps_left
    let w₂ := (s ≫ eW) ≫ pi_left
    have hsp : p₂ = s ≫ p₁ := Category.assoc s eW eps_left
    have hsw : w₂ = s ≫ w₁ := Category.assoc s eW pi_left
    refine CategoricalPullback.mkIso
      (eqToIso (show (show ULift.{u + 1} (Discrete (W₂ ⟶ P_left)) from ⟨⟨p₂⟩⟩) = ⟨⟨s ≫ p₁⟩⟩ by
        rw [hsp]))
      (eqToIso (show (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from ⟨⟨w₂⟩⟩) = ⟨⟨s ≫ w₁⟩⟩ by
        rw [hsw])) ?_
    let hp_eq : (show ULift.{u + 1} (Discrete (W₂ ⟶ P_left)) from ⟨⟨p₂⟩⟩) = ⟨⟨s ≫ p₁⟩⟩ := by
      rw [hsp]
    let hw_eq : (show ULift.{u + 1} (Discrete (W₂ ⟶ T)) from ⟨⟨w₂⟩⟩) = ⟨⟨s ≫ w₁⟩⟩ := by
      rw [hsw]
    change (t₁.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t u).obj ((eqF b).obj x)).iso.hom =
      (isoOf (s ≫ eW)).hom ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq)
    have hisoOf_hom₁ : (isoOf eW).hom =
        (ht₁_pull W₁ p₁).inv ≫ (lamIsoOf eW).hom ≫ (ht_pull W₁ w₁).hom := rfl
    have hisoOf_hom₂ : (isoOf (s ≫ eW)).hom =
        (ht₁_pull W₂ p₂).inv ≫ (lamIsoOf (s ≫ eW)).hom ≫ (ht_pull W₂ w₂).hom := rfl
    have htfp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t u).obj
          ((eqF b).obj x)).iso.hom =
        (t₁.naturality s.op.toLoc).hom.toNatTrans.app (show ULift.{u + 1} (Discrete (W₁ ⟶ P_left)) from ⟨⟨p₁⟩⟩) ≫
          (G_st.map s.op.toLoc).toFunctor.map (isoOf eW).hom ≫
            (t.naturality s.op.toLoc).inv.toNatTrans.app (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w₁⟩⟩) :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} t₁ t u ((eqF b).obj x)
    have key1 : (ht₁_pull W₂ (s ≫ p₁)).hom ≫
          (t₁.naturality s.op.toLoc).hom.toNatTrans.app (show ULift.{u + 1} (Discrete (W₁ ⟶ P_left)) from ⟨⟨p₁⟩⟩) ≫
            (G_st.map s.op.toLoc).toFunctor.map ((ht₁_pull W₁ p₁).inv) =
        (G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl).hom.toNatTrans.app β₀ := by
      exact pull_naturality_inverse ((G_st.map s.op.toLoc).toFunctor.mapIso (ht₁_pull W₁ p₁))
        ((Cat.Hom.toNatIso (t₁.naturality s.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (W₁ ⟶ P_left)) from ⟨⟨p₁⟩⟩))
        (ht₁_pull W₂ (s ≫ p₁))
        ((Cat.Hom.toNatIso (G_st.mapComp' p₁.op.toLoc s.op.toLoc (s ≫ p₁).op.toLoc rfl)).app β₀)
        (ht₁_pull_nat s p₁)
    have h2 : (G_st.map s.op.toLoc).toFunctor.map (ht_pull W₁ w₁).hom ≫
          (t.naturality s.op.toLoc).inv.toNatTrans.app (show ULift.{u + 1} (Discrete (W₁ ⟶ T)) from ⟨⟨w₁⟩⟩) =
        (G_st.mapComp' w₁.op.toLoc s.op.toLoc (s≫w₁).op.toLoc rfl).inv.toNatTrans.app a₀ ≫
          (ht_pull W₂ (s≫w₁)).hom := by
      apply (cancel_mono (ht_pull W₂ (s≫w₁)).inv).1
      exact ((Category.assoc _ _ _).trans (ht_pull_nat s w₁)).trans
        (((Category.assoc _ _ _).trans
          (congrArg (fun k => (G_st.mapComp' w₁.op.toLoc s.op.toLoc (s≫w₁).op.toLoc rfl).inv.toNatTrans.app a₀ ≫ k)
            (Iso.hom_inv_id (ht_pull W₂ (s≫w₁))))).trans (Category.comp_id _)).symm
    have ht₁_gen2 : ∀ (p' : W₂ ⟶ P_left) (h : p' = s ≫ p₁),
        (ht₁_pull W₂ p').hom ≫ (t₁.app ⟨b'⟩).toFunctor.map
            (eqToHom (show (⟨⟨p'⟩⟩ : ULift.{u + 1} (Discrete (W₂ ⟶ P_left))) =
              ⟨⟨s ≫ p₁⟩⟩ by rw [h])) =
          eqToHom (congrArg (fun q : W₂ ⟶ P_left =>
            (G_st.map q.op.toLoc).toFunctor.obj β₀) h) ≫ (ht₁_pull W₂ (s ≫ p₁)).hom := by
      intro p' h; subst h
      erw [eqToHom_refl, eqToHom_refl, (t₁.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
        Category.id_comp]
    have hf1e : (ht₁_pull W₂ p₂).hom ≫ (t₁.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) =
        eqToHom (congrArg (fun q : W₂ ⟶ P_left =>
          (G_st.map q.op.toLoc).toFunctor.obj β₀) hsp) ≫ (ht₁_pull W₂ (s ≫ p₁)).hom := by
      have hmap : (t₁.app ⟨b'⟩).toFunctor.map (eqToHom hp_eq) =
          (t₁.app ⟨b'⟩).toFunctor.map
            (eqToHom (show (⟨⟨p₂⟩⟩ : ULift.{u + 1} (Discrete (W₂ ⟶ P_left))) =
              ⟨⟨s ≫ p₁⟩⟩ by rw [hsp])) := by
        congr 1
      rw [hmap]
      exact ht₁_gen2 p₂ hsp
    have ht_gen2 : ∀ (w' : W₂ ⟶ T) (h : w' = s ≫ w₁),
        (ht_pull W₂ w').hom ≫ (t.app ⟨b'⟩).toFunctor.map
            (eqToHom (show (⟨⟨w'⟩⟩ : ULift.{u + 1} (Discrete (W₂ ⟶ T))) =
              ⟨⟨s ≫ w₁⟩⟩ by rw [h])) =
          eqToHom (congrArg (fun q : W₂ ⟶ T =>
            (G_st.map q.op.toLoc).toFunctor.obj a₀) h) ≫ (ht_pull W₂ (s ≫ w₁)).hom := by
      intro w' h; subst h
      erw [eqToHom_refl, eqToHom_refl, (t.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
        Category.id_comp]
    have hHT : (ht_pull W₂ w₂).hom ≫ (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq) =
        eqToHom (congrArg (fun q : W₂ ⟶ T =>
          (G_st.map q.op.toLoc).toFunctor.obj a₀) hsw) ≫ (ht_pull W₂ (s ≫ w₁)).hom := by
      have hmap : (t.app ⟨b'⟩).toFunctor.map (eqToHom hw_eq) =
          (t.app ⟨b'⟩).toFunctor.map
            (eqToHom (show (⟨⟨w₂⟩⟩ : ULift.{u + 1} (Discrete (W₂ ⟶ T))) =
              ⟨⟨s ≫ w₁⟩⟩ by rw [hsw])) := by
        congr 1
      rw [hmap]
      exact ht_gen2 w₂ hsw
    have hChom : eqToHom (congrArg (fun q : W₂ ⟶ P_left =>
          (G_st.map q.op.toLoc).toFunctor.obj β₀) hsp) ≫
        (G_st.mapComp' p₁.op.toLoc s.op.toLoc (s≫p₁).op.toLoc rfl).hom.toNatTrans.app β₀ =
        (G_st.mapComp' p₁.op.toLoc s.op.toLoc p₂.op.toLoc (by simp only [hsp, ← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app β₀ :=
      mapComp'_eqToHom_hom_congr p₁ s p₂ hsp β₀
    have hCinv : (G_st.mapComp' w₁.op.toLoc s.op.toLoc w₂.op.toLoc (by simp only [hsw, ← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app a₀ ≫
          eqToHom (congrArg (fun q : W₂ ⟶ T =>
            (G_st.map q.op.toLoc).toFunctor.obj a₀) hsw) =
        (G_st.mapComp' w₁.op.toLoc s.op.toLoc (s≫w₁).op.toLoc rfl).inv.toNatTrans.app a₀ :=
      mapComp'_eqToHom_inv_congr w₁ s w₂ hsw a₀
    have hpull' : ((G_st.mapComp' p₁.op.toLoc s.op.toLoc p₂.op.toLoc (by simp only [hsp, ← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app β₀ ≫
          (G_st.map s.op.toLoc).toFunctor.map (lamIsoOf eW).hom) ≫
        (G_st.mapComp' w₁.op.toLoc s.op.toLoc w₂.op.toLoc (by simp only [hsw, ← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app a₀ =
        (lamIsoOf (s≫eW)).hom :=
      (Category.assoc _ _ _).trans (hPull s eW)
    have hmid : (G_st.map s.op.toLoc).toFunctor.map (isoOf eW).hom =
        (G_st.map s.op.toLoc).toFunctor.map (ht₁_pull W₁ p₁).inv ≫
          (G_st.map s.op.toLoc).toFunctor.map (lamIsoOf eW).hom ≫
            (G_st.map s.op.toLoc).toFunctor.map (ht_pull W₁ w₁).hom := by
      rw [hisoOf_hom₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rw [htfp, hisoOf_hom₂]
    exact pull_naturality_chase (ht₁_pull W₂ p₂) hmid hf1e key1 h2 hHT hChom hCinv hpull'
  let R : SpaceRep t₁ t :=
    { space := yoneda.obj E_left
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj E_left
      equiv := eqF
      isEquivalence := heqF_equiv
      naturality := heqF_nat }
  refine ⟨R, Iso.refl (yoneda.obj E_left), ?_, ?_⟩
  · ext b x; rfl
  · ext b x; rfl

end HodgeAtoms.Stack
