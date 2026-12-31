module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.alg_space_separated_of_diagonal_closed_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.finite_type_atlas_of_space_quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.yoneda_unit_pullback_component
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.is_finite_space_quotient_public.IsFiniteSpaceQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

private lemma strongTrans_pull_nat {G_st : SchPseudofunctor.{u}} {T : Scheme.{u}}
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
private lemma spaceRep_of_point_data {G_st : SchPseudofunctor.{u}}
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

private lemma lam_heq_of_eqToHom {C : Type v} [Category.{w} C] {S : C}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1})
    {X₁ X₂ W : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}
    {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    {p₁ p₂ : W ⟶ X₁} {q₁ q₂ : W ⟶ X₂}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h₁ : q₁ ≫ w₂ = p₁ ≫ w₁) (h₂ : q₂ ≫ w₂ = p₂ ≫ w₁)
    (u₁ : (F.map (Over.homMk (U := Over.mk (p₁ ≫ w₁)) (V := Over.mk w₁) p₁ rfl).op.toLoc).toFunctor.obj x₁ ⟶
      (F.map (Over.homMk (U := Over.mk (p₁ ≫ w₁)) (V := Over.mk w₂) q₁ h₁).op.toLoc).toFunctor.obj x₂)
    (u₂ : (F.map (Over.homMk (U := Over.mk (p₂ ≫ w₁)) (V := Over.mk w₁) p₂ rfl).op.toLoc).toFunctor.obj x₁ ⟶
      (F.map (Over.homMk (U := Over.mk (p₂ ≫ w₁)) (V := Over.mk w₂) q₂ h₂).op.toLoc).toFunctor.obj x₂)
    (hEq : HEq
      (lam (F := F) (Over.homMk (U := Over.mk (p₁ ≫ w₁)) (V := Over.mk w₁) p₁ rfl)
        (Over.homMk (U := Over.mk (p₁ ≫ w₁)) (V := Over.mk w₂) q₁ h₁) u₁)
      (lam (F := F) (Over.homMk (U := Over.mk (p₂ ≫ w₁)) (V := Over.mk w₁) p₂ rfl)
        (Over.homMk (U := Over.mk (p₂ ≫ w₁)) (V := Over.mk w₂) q₂ h₂) u₂)) :
    HEq u₁ u₂ := by
  subst hp hq
  have hEq' := eq_of_heq hEq
  have hmap : (inclFibre (F := F) W (p₁ ≫ w₁)).map u₁ =
      (inclFibre (F := F) W (p₁ ≫ w₁)).map u₂ := by
    let pO : Over.mk (p₁ ≫ w₁) ⟶ Over.mk w₁ := Over.homMk p₁ rfl
    let qO : Over.mk (p₁ ≫ w₁) ⟶ Over.mk w₂ := Over.homMk q₁ h₁
    have h1 := congrArg (fun k => (isoP (F := F) pO x₁).hom ≫ k ≫ (isoP (F := F) qO x₂).inv) hEq'
    change (isoP (F := F) pO x₁).hom ≫
        ((isoP (F := F) pO x₁).inv ≫ (inclFibre (F := F) W (p₁ ≫ w₁)).map u₁ ≫
          (isoP (F := F) qO x₂).hom) ≫ (isoP (F := F) qO x₂).inv =
      (isoP (F := F) pO x₁).hom ≫
        ((isoP (F := F) pO x₁).inv ≫ (inclFibre (F := F) W (p₁ ≫ w₁)).map u₂ ≫
          (isoP (F := F) qO x₂).hom) ≫ (isoP (F := F) qO x₂).inv at h1
    have hcancel : ∀ {D : Type (max (u + 1) v w)} [Category.{max u w} D]
        {X Y Z W' : D}
        (e₁ : X ≅ Y) (e₂ : Z ≅ W') (f g : X ⟶ Z),
        e₁.hom ≫ (e₁.inv ≫ f ≫ e₂.hom) ≫ e₂.inv = e₁.hom ≫ (e₁.inv ≫ g ≫ e₂.hom) ≫ e₂.inv →
        f = g := by
      intro _ _ _ _ _ _ e₁ e₂ f g h
      simpa [Category.assoc] using h
    exact hcancel (isoP (F := F) pO x₁) (isoP (F := F) qO x₂) _ _ h1
  exact heq_of_eq ((inclFibre (F := F) W (p₁ ≫ w₁)).map_injective hmap)

private lemma lam_isIso {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1})
    {X₁ X₂ W : Scheme.{u}} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}
    {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    {p : W ⟶ X₁} {q : W ⟶ X₂} (h : q ≫ w₂ = p ≫ w₁)
    (u : (F.map (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₁) p rfl).op.toLoc).toFunctor.obj x₁ ⟶
      (F.map (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₂) q h).op.toLoc).toFunctor.obj x₂)
    [IsIso u] :
    IsIso (lam (F := F) (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₁) p rfl)
      (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₂) q h) u) := by
  let e : (SliceExtension.pull (F := F) p).obj (SliceExtension.mk (F := F) w₁ x₁) ≅
      (SliceExtension.pull (F := F) q).obj (SliceExtension.mk (F := F) w₂ x₂) :=
    (isoP (F := F) (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₁) p rfl) x₁).symm ≪≫
      ((inclFibre (F := F) W (p ≫ w₁)).mapIso (asIso u) ≪≫
      isoP (F := F) (Over.homMk (U := Over.mk (p ≫ w₁)) (V := Over.mk w₂) q h) x₂)
  change IsIso e.hom
  infer_instance

/-- The `pullHom` conclusion transports the pullback of `u₁` through the quotient-slice
composition comparisons on its source and target. -/
private lemma quotient_slice_u_pull {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P]
    (trivObjP : QuotientStackObj G P P)
    (sec₀ : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      Over.mk (p ≫ P.hom) ⟶
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).E)
    (hsec₀_π : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).π =
        𝟙 (Over.mk (p ≫ P.hom)))
    (hsec₀_pull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (p : W₁ ⟶ P.left)
      (sp : W₂ ⟶ P.left) (hsp_eq : s ≫ p = sp),
      let pOver : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
      let sOver : Over.mk (sp ≫ P.hom) ⟶ Over.mk (p ≫ P.hom) :=
        Over.homMk s (by rw [← hsp_eq, Category.assoc]; rfl)
      let spOver : Over.mk (sp ≫ P.hom) ⟶ P := Over.homMk sp rfl
      have hsp : sOver ≫ pOver = spOver := by ext; simp [sOver, pOver, spOver, hsp_eq]
      sec₀ W₂ sp ≫
        ((((quotientSlice G P).mapComp' pOver.op.toLoc sOver.op.toLoc spOver.op.toLoc
          (by rw [← hsp]; rfl)).hom.toNatTrans.app trivObjP).u) =
        pullback.lift (sOver ≫ sec₀ W₁ p) (𝟙 (Over.mk (sp ≫ P.hom)))
          (by
            change (sOver ≫ sec₀ W₁ p) ≫ (QuotientStack.pullbackObj pOver trivObjP).π =
              𝟙 (Over.mk (sp ≫ P.hom)) ≫ sOver
            rw [Category.assoc sOver, hsec₀_π W₁ p, Category.comp_id, Category.id_comp]))
    (hBij : ∀ (W : Scheme.{u}) (p : W ⟶ P.left)
      (Q : QuotientStackObj G P (Over.mk (p ≫ P.hom)))
      (e : Over.mk (p ≫ P.hom) ⟶ Q.E),
      e ≫ Q.π = 𝟙 _ → e ≫ Q.eps = Over.homMk p rfl →
      ∃! u : QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP ⟶ Q,
        sec₀ W p ≫ u.u = e)
    {T : Scheme.{u}} {g_T : T ⟶ S} (Q_T : QuotientStackObj G P (Over.mk g_T))
    {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (eW : W₁ ⟶ Q_T.E.left)
    (hpw₁ : (eW ≫ Q_T.π.left) ≫ g_T = (eW ≫ Q_T.eps.left) ≫ P.hom)
    (hpw₂ : ((s ≫ eW) ≫ Q_T.π.left) ≫ g_T = ((s ≫ eW) ≫ Q_T.eps.left) ≫ P.hom)
    (u₁ : QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
      QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.π.left) hpw₁ :
          Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T)
    (u₂ : QuotientStack.pullbackObj
        (Over.homMk ((s ≫ eW) ≫ Q_T.eps.left) rfl :
          Over.mk (((s ≫ eW) ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
      QuotientStack.pullbackObj
        (Over.homMk ((s ≫ eW) ≫ Q_T.π.left) hpw₂ :
          Over.mk (((s ≫ eW) ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T)
    (hu₁ : sec₀ W₁ (eW ≫ Q_T.eps.left) ≫ u₁.u =
      pullback.lift (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl)) (𝟙 _)
        (by ext; simp))
    (hu₂ : sec₀ W₂ ((s ≫ eW) ≫ Q_T.eps.left) ≫ u₂.u =
      pullback.lift (Over.homMk (s ≫ eW) (by rw [Category.assoc, Over.w Q_T.eps]; rfl)) (𝟙 _)
        (by ext; simp)) :
    let p₁ := eW ≫ Q_T.eps.left
    let _w₁ := eW ≫ Q_T.π.left
    let p₂ := (s ≫ eW) ≫ Q_T.eps.left
    let w₂ := (s ≫ eW) ≫ Q_T.π.left
    let sOver : Over.mk (p₂ ≫ P.hom) ⟶ Over.mk (p₁ ≫ P.hom) :=
      Over.homMk s (by simp [p₁, p₂, Category.assoc])
    let p₂Over : Over.mk (p₂ ≫ P.hom) ⟶ P := Over.homMk p₂ rfl
    let w₂Over : Over.mk (p₂ ≫ P.hom) ⟶ Over.mk g_T := Over.homMk w₂ hpw₂
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) u₁ sOver p₂Over w₂Over
      (by ext; simp [sOver, p₂Over, p₁, p₂, Category.assoc])
      (by ext; simp [sOver, w₂Over, w₂, Category.assoc]) = u₂ := by
  intro p₁ w₁ p₂ w₂ sOver p₂Over w₂Over
  let p₁Over : Over.mk (p₁ ≫ P.hom) ⟶ P := Over.homMk p₁ rfl
  let w₁Over : Over.mk (p₁ ≫ P.hom) ⟶ Over.mk g_T := Over.homMk w₁ hpw₁
  have hsp_eq : s ≫ p₁ = p₂ := (Category.assoc s eW Q_T.eps.left).symm
  have hs1 : sOver ≫ p₁Over = p₂Over := by ext; simp [sOver, p₁Over, p₂Over, p₁, p₂, Category.assoc]
  have hs2 : sOver ≫ w₁Over = w₂Over := by ext; simp [sOver, w₁Over, w₂Over, w₁, w₂, Category.assoc]
  have hcomp_inv_fst : ∀ (wOver : Over.mk (p₁ ≫ P.hom) ⟶ Over.mk g_T)
      (sw' : Over.mk (p₂ ≫ P.hom) ⟶ Over.mk g_T) (hsw : sOver ≫ wOver = sw'),
      (((((quotientSlice G P).mapComp' wOver.op.toLoc sOver.op.toLoc sw'.op.toLoc
          (by rw [← hsw]; rfl)).inv.toNatTrans.app Q_T).u) ≫ pullback.fst Q_T.π sw') =
        pullback.fst (pullback.snd Q_T.π wOver) sOver ≫ pullback.fst Q_T.π wOver := by
    intro wOver sw' hsw
    subst hsw
    erw [Pseudofunctor.mapComp'_eq_mapComp]
    change (pullbackLeftPullbackSndIso Q_T.π wOver sOver).hom ≫
      pullback.fst Q_T.π (sOver ≫ wOver) = _
    exact pullbackLeftPullbackSndIso_hom_fst Q_T.π wOver sOver
  apply (hBij W₂ p₂ (QuotientStack.pullbackObj w₂Over Q_T)
    (pullback.lift (Over.homMk (s ≫ eW) (by rw [Category.assoc, Over.w Q_T.eps]; rfl)) (𝟙 _)
      (by ext; simp [w₂Over, w₂, Category.assoc]))
    (pullback.lift_snd _ _ _) (by
      dsimp [QuotientStack.pullbackObj]
      rw [pullback.lift_fst_assoc]
      ext; simp [p₂])).unique _ hu₂
  apply pullback.hom_ext
  · let c₁ : (QuotientStack.pullbackObj p₂Over trivObjP).E ⟶
        pullback (QuotientStack.pullbackObj p₁Over trivObjP).π sOver :=
      (((quotientSlice G P).mapComp' p₁Over.op.toLoc sOver.op.toLoc p₂Over.op.toLoc
        (by rw [← hs1]; rfl)).hom.toNatTrans.app trivObjP).u
    let c₂ : pullback (QuotientStack.pullbackObj p₁Over trivObjP).π sOver ⟶
        pullback (pullback.snd Q_T.π w₁Over) sOver :=
      (QuotientStack.pullbackHom sOver u₁).u
    let c₃ : pullback (pullback.snd Q_T.π w₁Over) sOver ⟶
        pullback Q_T.π w₂Over :=
      (((quotientSlice G P).mapComp' w₁Over.op.toLoc sOver.op.toLoc w₂Over.op.toLoc
        (by rw [← hs2]; rfl)).inv.toNatTrans.app Q_T).u
    have h1 : sec₀ W₂ p₂ ≫ c₁ =
        pullback.lift (sOver ≫ sec₀ W₁ p₁) (𝟙 (Over.mk (p₂ ≫ P.hom)))
          (by rw [Category.assoc sOver, hsec₀_π W₁ p₁, Category.comp_id, Category.id_comp]) :=
      hsec₀_pull s p₁ p₂ hsp_eq
    have hmap_fst :
        pullback.lift (sOver ≫ sec₀ W₁ p₁) (𝟙 (Over.mk (p₂ ≫ P.hom)))
          (by rw [Category.assoc sOver, hsec₀_π W₁ p₁, Category.comp_id, Category.id_comp]) ≫
          c₂ ≫ pullback.fst (pullback.snd Q_T.π w₁Over) sOver =
        sOver ≫ sec₀ W₁ p₁ ≫ u₁.u := by
      dsimp only [c₂, QuotientStack.pullbackHom]
      erw [pullback.lift_fst, pullback.lift_fst_assoc]
      exact Category.assoc sOver (sec₀ W₁ p₁) u₁.u
    have hc₃ : c₃ ≫ pullback.fst Q_T.π w₂Over =
        pullback.fst (pullback.snd Q_T.π w₁Over) sOver ≫ pullback.fst Q_T.π w₁Over :=
      hcomp_inv_fst w₁Over w₂Over hs2
    change (sec₀ W₂ p₂ ≫ c₁ ≫ c₂ ≫ c₃) ≫ pullback.fst Q_T.π w₂Over = _
    rw [Category.assoc (sec₀ W₂ p₂), Category.assoc c₁, Category.assoc c₂,
      hc₃, ← Category.assoc (sec₀ W₂ p₂), h1,
      ← Category.assoc c₂, ← Category.assoc (pullback.lift _ _ _), hmap_fst,
      hu₁]
    erw [Category.assoc sOver, pullback.lift_fst, pullback.lift_fst]
    ext
    simp [sOver]
  · rw [pullback.lift_snd]
    erw [Category.assoc (sec₀ W₂ p₂)]
    have hover := (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) u₁
      sOver p₂Over w₂Over hs1 hs2).overT
    change sec₀ W₂ p₂ ≫ _ ≫ (QuotientStack.pullbackObj w₂Over Q_T).π = _
    erw [hover, hsec₀_π W₂ p₂]

private lemma quotient_slice_u_isIso {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P] {U : Over S}
    {Q₁ Q₂ : QuotientStackObj G P U} (u : Q₁ ⟶ Q₂) : IsIso u := by
  have : IsIso u.u := u.isIso
  refine ⟨⟨{
    u := inv u.u
    overT := by rw [IsIso.inv_comp_eq, u.overT]
    isIso := inferInstance
    equivariant := by
      let _ := Q₁.act
      let _ := Q₂.act
      refine ⟨?_⟩
      rw [IsIso.comp_inv_eq]
      change γ[G, _] = ((G ◁ inv u.u) ≫ γ[G, _]) ≫ u.u
      rw [Category.assoc (G ◁ inv u.u), u.equivariant.smul_hom]
      erw [← whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    commutes := by rw [IsIso.inv_comp_eq, u.commutes] },
    QuotientStackHom.ext (IsIso.hom_inv_id u.u),
    QuotientStackHom.ext (IsIso.inv_hom_id u.u)⟩⟩

private lemma quotient_slice_hFull {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P]
    (trivObjP : QuotientStackObj G P P)
    (sec₀ : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      Over.mk (p ≫ P.hom) ⟶
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).E)
    {T : Scheme.{u}} {g_T : T ⟶ S} (Q_T : QuotientStackObj G P (Over.mk g_T))
    (hpw_of : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      (eW ≫ Q_T.π.left) ≫ g_T = (eW ≫ Q_T.eps.left) ≫ P.hom)
    (uOf : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
      QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
          Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T)
    (huOf_spec : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      sec₀ W (eW ≫ Q_T.eps.left) ≫ (uOf eW).u =
        pullback.lift (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl))
          (𝟙 (Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom))) (by ext; simp))
    {W : Scheme.{u}} (e₁ e₂ : W ⟶ Q_T.E.left)
    (hp : e₁ ≫ Q_T.eps.left = e₂ ≫ Q_T.eps.left) (hw : e₁ ≫ Q_T.π.left = e₂ ≫ Q_T.π.left)
    (hlam_eq : HEq
      (lam (F := quotientSlice G P)
          (Over.homMk (U := Over.mk ((e₁ ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
            (e₁ ≫ Q_T.eps.left) rfl)
          (Over.homMk (U := Over.mk ((e₁ ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
            (e₁ ≫ Q_T.π.left) (hpw_of e₁)) (uOf e₁))
      (lam (F := quotientSlice G P)
          (Over.homMk (U := Over.mk ((e₂ ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
            (e₂ ≫ Q_T.eps.left) rfl)
          (Over.homMk (U := Over.mk ((e₂ ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
            (e₂ ≫ Q_T.π.left) (hpw_of e₂)) (uOf e₂))) :
    e₁ = e₂ := by
  have hu_heq : HEq (uOf e₁) (uOf e₂) :=
    lam_heq_of_eqToHom (C := Scheme.{u}) (S := S) (F := quotientSlice G P)
      (p₁ := e₁ ≫ Q_T.eps.left) (p₂ := e₂ ≫ Q_T.eps.left)
      (q₁ := e₁ ≫ Q_T.π.left) (q₂ := e₂ ≫ Q_T.π.left)
      hp hw (hpw_of e₁) (hpw_of e₂) (uOf e₁) (uOf e₂) hlam_eq
  have hsec_eq : ∀ (p₁ p₂ : W ⟶ P.left) (w₁ w₂ : W ⟶ T)
      (hp' : p₁ = p₂) (hw' : w₁ = w₂)
      (hpw₁ : w₁ ≫ g_T = p₁ ≫ P.hom) (hpw₂ : w₂ ≫ g_T = p₂ ≫ P.hom)
      (u₁ : QuotientStack.pullbackObj (Over.homMk p₁ rfl : Over.mk (p₁ ≫ P.hom) ⟶ P) trivObjP ⟶
        QuotientStack.pullbackObj (Over.homMk w₁ hpw₁ : Over.mk (p₁ ≫ P.hom) ⟶ Over.mk g_T) Q_T)
      (u₂ : QuotientStack.pullbackObj (Over.homMk p₂ rfl : Over.mk (p₂ ≫ P.hom) ⟶ P) trivObjP ⟶
        QuotientStack.pullbackObj (Over.homMk w₂ hpw₂ : Over.mk (p₂ ≫ P.hom) ⟶ Over.mk g_T) Q_T),
      HEq u₁ u₂ →
      ((sec₀ W p₁ ≫ u₁.u) ≫ pullback.fst Q_T.π
          (Over.homMk (U := Over.mk (p₁ ≫ P.hom)) (V := Over.mk g_T) w₁ hpw₁)).left =
        ((sec₀ W p₂ ≫ u₂.u) ≫ pullback.fst Q_T.π
          (Over.homMk (U := Over.mk (p₂ ≫ P.hom)) (V := Over.mk g_T) w₂ hpw₂)).left := by
    intro p₁ p₂ w₁ w₂ hp' hw' hpw₁ hpw₂ u₁ u₂ hU
    subst hp' hw'
    rw [eq_of_heq hU]
  have hleft := hsec_eq (e₁ ≫ Q_T.eps.left) (e₂ ≫ Q_T.eps.left)
    (e₁ ≫ Q_T.π.left) (e₂ ≫ Q_T.π.left) hp hw (hpw_of e₁) (hpw_of e₂) (uOf e₁) (uOf e₂) hu_heq
  rw [huOf_spec e₁, huOf_spec e₂] at hleft
  erw [pullback.lift_fst, pullback.lift_fst] at hleft
  exact hleft

private lemma quotient_slice_hSurj {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P]
    (trivObjP : QuotientStackObj G P P)
    (sec₀ : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      Over.mk (p ≫ P.hom) ⟶
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).E)
    (hsec₀_π : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).π =
        𝟙 (Over.mk (p ≫ P.hom)))
    (hsec₀_eps : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).eps =
        Over.homMk p rfl)
    {T : Scheme.{u}} {g_T : T ⟶ S} (Q_T : QuotientStackObj G P (Over.mk g_T))
    (hpw_of : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      (eW ≫ Q_T.π.left) ≫ g_T = (eW ≫ Q_T.eps.left) ≫ P.hom)
    (uOf : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
      QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
          Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T)
    (huOf_unique : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left)
      (u : QuotientStack.pullbackObj
        (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
        QuotientStack.pullbackObj
          (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
            Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T),
      sec₀ W (eW ≫ Q_T.eps.left) ≫ u.u =
        pullback.lift (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl))
          (𝟙 (Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom))) (by ext; simp) → u = uOf eW)
    {W : Scheme.{u}} (p : W ⟶ P.left) (w : W ⟶ T)
    (φ : ((sliceExtension (quotientSlice G P)).map p.op.toLoc).toFunctor.obj
          (SliceExtension.mk (F := quotientSlice G P) P.hom trivObjP) ⟶
        ((sliceExtension (quotientSlice G P)).map w.op.toLoc).toFunctor.obj
          (SliceExtension.mk (F := quotientSlice G P) g_T Q_T)) :
    ∃ (eW : W ⟶ Q_T.E.left) (_ : eW ≫ Q_T.eps.left = p) (_ : eW ≫ Q_T.π.left = w),
      HEq (lam (F := quotientSlice G P)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
            (eW ≫ Q_T.eps.left) rfl)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
            (eW ≫ Q_T.π.left) (hpw_of eW)) (uOf eW)) φ := by
  have hpw : w ≫ g_T = p ≫ P.hom := by
    have hg := SliceExtension.g_eq_of_hom (F := quotientSlice G P) φ
    exact hg.symm
  let pOver : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
  let wOver : Over.mk (p ≫ P.hom) ⟶ Over.mk g_T := Over.homMk w hpw
  let φ' : (inclFibre (F := quotientSlice G P) W (p ≫ P.hom)).obj
        (QuotientStack.pullbackObj pOver trivObjP) ⟶
      (inclFibre (F := quotientSlice G P) W (p ≫ P.hom)).obj
        (QuotientStack.pullbackObj wOver Q_T) :=
    (isoP (F := quotientSlice G P) pOver trivObjP).hom ≫ φ ≫
      (isoP (F := quotientSlice G P) wOver Q_T).inv
  let u := (inclFibre (F := quotientSlice G P) W (p ≫ P.hom)).preimage φ'
  let eSec : Over.mk (p ≫ P.hom) ⟶ pullback Q_T.π wOver := sec₀ W p ≫ u.u
  let eW : W ⟶ Q_T.E.left := (eSec ≫ pullback.fst Q_T.π wOver).left
  have heW_eps : eW ≫ Q_T.eps.left = p := by
    change (eSec ≫ (QuotientStack.pullbackObj wOver Q_T).eps).left = pOver.left
    apply congrArg CommaMorphism.left
    change (sec₀ W p ≫ u.u) ≫ (QuotientStack.pullbackObj wOver Q_T).eps = pOver
    rw [Category.assoc (sec₀ W p), u.commutes, hsec₀_eps W p]
  have heW_π : eW ≫ Q_T.π.left = w := by
    change (eSec ≫ pullback.fst Q_T.π wOver ≫ Q_T.π).left = wOver.left
    apply congrArg CommaMorphism.left
    rw [pullback.condition, ← Category.assoc]
    change (sec₀ W p ≫ u.u) ≫ (QuotientStack.pullbackObj wOver Q_T).π ≫ wOver = wOver
    rw [← Category.assoc, Category.assoc (sec₀ W p), u.overT, hsec₀_π W p, Category.id_comp]
  refine ⟨eW, heW_eps, heW_π, ?_⟩
  have hhelper : ∀ (p' : W ⟶ P.left) (w' : W ⟶ T) (hp' : eW ≫ Q_T.eps.left = p')
      (hw' : eW ≫ Q_T.π.left = w') (hpw' : w' ≫ g_T = p' ≫ P.hom)
      (u' : QuotientStack.pullbackObj (Over.homMk p' rfl : Over.mk (p' ≫ P.hom) ⟶ P) trivObjP ⟶
        QuotientStack.pullbackObj (Over.homMk w' hpw' : Over.mk (p' ≫ P.hom) ⟶ Over.mk g_T) Q_T),
      ((sec₀ W p' ≫ u'.u) ≫ pullback.fst Q_T.π
          (Over.homMk (U := Over.mk (p' ≫ P.hom)) (V := Over.mk g_T) w' hpw')).left = eW →
      HEq (lam (F := quotientSlice G P)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
            (eW ≫ Q_T.eps.left) rfl)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
            (eW ≫ Q_T.π.left) (hpw_of eW)) (uOf eW))
        (lam (F := quotientSlice G P)
            (Over.homMk (U := Over.mk (p' ≫ P.hom)) (V := Over.mk P.hom) p' rfl)
            (Over.homMk (U := Over.mk (p' ≫ P.hom)) (V := Over.mk g_T) w' hpw') u') := by
    intro p' w' hp' hw' hpw' u' hu'
    subst hp' hw'
    have hu_eq : u' = uOf eW := by
      apply huOf_unique eW
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        ext
        exact hu'
      · rw [pullback.lift_snd]
        exact (Category.assoc _ _ _).trans
          ((congrArg (sec₀ W _ ≫ ·) u'.overT).trans (hsec₀_π W _))
    rw [hu_eq]
  have h1 := hhelper p w heW_eps heW_π hpw u rfl
  have h2 : lam (F := quotientSlice G P) pOver wOver u = φ := by
    dsimp only [lam, u]
    erw [CategoryTheory.Functor.map_preimage]
    dsimp only [φ']
    erw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc φ, Iso.inv_hom_id, Category.comp_id]
  exact h1.trans (heq_of_eq h2)

private lemma quotient_slice_space_rep {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P]
    (trivObjP : QuotientStackObj G P P)
    (sec₀ : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      Over.mk (p ≫ P.hom) ⟶
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).E)
    (hsec₀_π : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).π =
        𝟙 (Over.mk (p ≫ P.hom)))
    (hsec₀_eps : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).eps =
        Over.homMk p rfl)
    (hsec₀_pull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (p : W₁ ⟶ P.left)
      (sp : W₂ ⟶ P.left) (hsp_eq : s ≫ p = sp),
      let pOver : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
      let sOver : Over.mk (sp ≫ P.hom) ⟶ Over.mk (p ≫ P.hom) :=
        Over.homMk s (by rw [← hsp_eq, Category.assoc]; rfl)
      let spOver : Over.mk (sp ≫ P.hom) ⟶ P := Over.homMk sp rfl
      have hsp : sOver ≫ pOver = spOver := by ext; simp [sOver, pOver, spOver, hsp_eq]
      sec₀ W₂ sp ≫
        ((((quotientSlice G P).mapComp' pOver.op.toLoc sOver.op.toLoc spOver.op.toLoc
          (by rw [← hsp]; rfl)).hom.toNatTrans.app trivObjP).u) =
        pullback.lift (sOver ≫ sec₀ W₁ p) (𝟙 (Over.mk (sp ≫ P.hom)))
          (by
            change (sOver ≫ sec₀ W₁ p) ≫ (QuotientStack.pullbackObj pOver trivObjP).π =
              𝟙 (Over.mk (sp ≫ P.hom)) ≫ sOver
            rw [Category.assoc sOver, hsec₀_π W₁ p, Category.comp_id, Category.id_comp]))
    (hBij : ∀ (W : Scheme.{u}) (p : W ⟶ P.left)
      (Q : QuotientStackObj G P (Over.mk (p ≫ P.hom)))
      (e : Over.mk (p ≫ P.hom) ⟶ Q.E),
      e ≫ Q.π = 𝟙 _ → e ≫ Q.eps = Over.homMk p rfl →
      ∃! u : QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP ⟶ Q,
        sec₀ W p ≫ u.u = e)
    (T : Scheme.{u})
    (t : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans (quotientStack G P)) :
    let β₀ : (quotientStack G P).obj ⟨op P.left⟩ :=
      SliceExtension.mk (F := quotientSlice G P) P.hom trivObjP
    let πP : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P.left)).StrongTrans (quotientStack G P) :=
      pointTrans (quotientStack G P) P.left β₀
    let a_T := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let g_T := SliceExtension.g a_T
    let Q_T : QuotientStackObj G P (Over.mk g_T) :=
      (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
    ∃ R : SpaceRep πP t,
      ∃ e : R.space ≅ yoneda.obj Q_T.E.left,
        e.inv ≫ R.toSource = yoneda.map Q_T.eps.left ∧
        e.inv ≫ R.toBase = yoneda.map Q_T.π.left := by
  classical
  let F := quotientSlice G P
  let G_st : SchPseudofunctor.{u} := sliceExtension F
  let β₀ : G_st.obj ⟨op P.left⟩ := SliceExtension.mk (F := F) P.hom trivObjP
  let a_T : G_st.obj ⟨op T⟩ := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let g_T : T ⟶ S := SliceExtension.g a_T
  let Q_T : QuotientStackObj G P (Over.mk g_T) := (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
  let a₀ : G_st.obj ⟨op T⟩ := SliceExtension.mk (F := F) g_T Q_T
  have hmka : a₀ = a_T := SliceExtension.mk_eta a_T
  have hpw_of : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
      (eW ≫ Q_T.π.left) ≫ g_T = (eW ≫ Q_T.eps.left) ≫ P.hom := fun eW => by
    rw [Category.assoc, Category.assoc]
    have h1 : Q_T.π.left ≫ g_T = Q_T.E.hom := Over.w Q_T.π
    have h2 : Q_T.eps.left ≫ P.hom = Q_T.E.hom := Over.w Q_T.eps
    rw [h1, h2]
  have huOf_ex :
      ∃ uOf : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
        QuotientStack.pullbackObj
          (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
        QuotientStack.pullbackObj
          (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
            Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T,
        (∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
          sec₀ W (eW ≫ Q_T.eps.left) ≫ (uOf eW).u =
            pullback.lift (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl))
              (𝟙 (Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom))) (by ext; simp)) ∧
        (∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left)
          (u : QuotientStack.pullbackObj
            (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
            QuotientStack.pullbackObj
              (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
                Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T),
          sec₀ W (eW ≫ Q_T.eps.left) ≫ u.u =
            pullback.lift (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl))
              (𝟙 (Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom))) (by ext; simp) → u = uOf eW) := by
    let eSecOf {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left) :
        Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶
          (QuotientStack.pullbackObj
            (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
              Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T).E :=
      pullback.lift
        (Over.homMk eW (by rw [Category.assoc, Over.w Q_T.eps]; rfl))
        (𝟙 (Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)))
        (by ext; simp)
    have hex : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
        ∃! u : QuotientStack.pullbackObj
          (Over.homMk (eW ≫ Q_T.eps.left) rfl : Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ P) trivObjP ⟶
          QuotientStack.pullbackObj
            (Over.homMk (eW ≫ Q_T.π.left) (hpw_of eW) :
              Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom) ⟶ Over.mk g_T) Q_T,
          sec₀ W (eW ≫ Q_T.eps.left) ≫ u.u = eSecOf eW := fun {W} eW =>
      hBij W (eW ≫ Q_T.eps.left) _ (eSecOf eW) (pullback.lift_snd _ _ _) (by
        dsimp [QuotientStack.pullbackObj, eSecOf]
        rw [pullback.lift_fst_assoc]
        ext; simp)
    exact ⟨fun eW => (hex eW).choose, fun eW => (hex eW).choose_spec.1,
      fun eW u hu => (hex eW).choose_spec.2 u hu⟩
  obtain ⟨uOf, huOf_spec, huOf_unique⟩ := huOf_ex
  have hlam_ex :
      ∃ lamIsoOf : ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
        (G_st.map (eW ≫ Q_T.eps.left).op.toLoc).toFunctor.obj β₀ ≅
          (G_st.map (eW ≫ Q_T.π.left).op.toLoc).toFunctor.obj a₀,
        ∀ {W : Scheme.{u}} (eW : W ⟶ Q_T.E.left),
          (lamIsoOf eW).hom =
            lam (F := F)
              (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
                (eW ≫ Q_T.eps.left) rfl)
              (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
                (eW ≫ Q_T.π.left) (hpw_of eW))
              (uOf eW) := by
    refine ⟨fun {W} eW =>
      @asIso _ _ _ _
        (lam (F := F)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk P.hom)
            (eW ≫ Q_T.eps.left) rfl)
          (Over.homMk (U := Over.mk ((eW ≫ Q_T.eps.left) ≫ P.hom)) (V := Over.mk g_T)
            (eW ≫ Q_T.π.left) (hpw_of eW))
          (uOf eW))
        (@lam_isIso _ F _ _ _ _ _ _ _ _ _ (hpw_of eW) (uOf eW)
          (quotient_slice_u_isIso G P (uOf eW))),
      fun _ => rfl⟩
  obtain ⟨lamIsoOf, hlamIso_hom⟩ := hlam_ex
  have hFull : ∀ {W : Scheme.{u}} (e₁ e₂ : W ⟶ Q_T.E.left)
      (hp : e₁ ≫ Q_T.eps.left = e₂ ≫ Q_T.eps.left) (hw : e₁ ≫ Q_T.π.left = e₂ ≫ Q_T.π.left),
      HEq (lamIsoOf e₁).hom (lamIsoOf e₂).hom → e₁ = e₂ := by
    intro W e₁ e₂ hp hw h
    rw [hlamIso_hom e₁, hlamIso_hom e₂] at h
    exact quotient_slice_hFull G P trivObjP sec₀ Q_T hpw_of uOf huOf_spec e₁ e₂ hp hw h
  have hSurj : ∀ {W : Scheme.{u}} (p : W ⟶ P.left) (w : W ⟶ T)
      (φ : (G_st.map p.op.toLoc).toFunctor.obj β₀ ⟶ (G_st.map w.op.toLoc).toFunctor.obj a₀),
      ∃ (eW : W ⟶ Q_T.E.left) (hp : eW ≫ Q_T.eps.left = p) (hw : eW ≫ Q_T.π.left = w),
        HEq (lamIsoOf eW).hom φ := by
    intro W p w φ
    obtain ⟨eW, hp, hw, h⟩ :=
      quotient_slice_hSurj G P trivObjP sec₀ hsec₀_π hsec₀_eps Q_T hpw_of uOf huOf_unique p w φ
    exact ⟨eW, hp, hw, by rw [hlamIso_hom eW]; exact h⟩
  have hPull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (eW : W₁ ⟶ Q_T.E.left),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G_st) (lamIsoOf eW).hom s
        ((s ≫ eW) ≫ Q_T.eps.left) ((s ≫ eW) ≫ Q_T.π.left)
        (Category.assoc s eW Q_T.eps.left).symm (Category.assoc s eW Q_T.π.left).symm =
      (lamIsoOf (s ≫ eW)).hom := by
    intro W₁ W₂ s eW
    rw [hlamIso_hom eW, hlamIso_hom (s ≫ eW)]
    let p₁ := eW ≫ Q_T.eps.left
    let w₁ := eW ≫ Q_T.π.left
    let p₂ := (s ≫ eW) ≫ Q_T.eps.left
    let w₂ := (s ≫ eW) ≫ Q_T.π.left
    have hsp_eq : s ≫ p₁ = p₂ := (Category.assoc s eW Q_T.eps.left).symm
    have hsw_eq : s ≫ w₁ = w₂ := (Category.assoc s eW Q_T.π.left).symm
    have hu_pull := quotient_slice_u_pull G P trivObjP sec₀ hsec₀_π hsec₀_pull hBij Q_T s eW
      (hpw_of eW) (hpw_of (s ≫ eW)) (uOf eW) (uOf (s ≫ eW)) (huOf_spec eW) (huOf_spec (s ≫ eW))
    have hlam_pull := pullHom_lam (F := F) (x₁ := trivObjP) (x₂ := Q_T) p₁ w₁ (hpw_of eW)
      (uOf eW) s p₂ w₂ hsp_eq hsw_eq
    exact hlam_pull.trans (congrArg
      (lam (F := F)
        (Over.homMk (U := Over.mk (p₂ ≫ P.hom)) (V := Over.mk P.hom) p₂ rfl)
        (Over.homMk (U := Over.mk (p₂ ≫ P.hom)) (V := Over.mk g_T) w₂ (hpw_of (s ≫ eW))))
      hu_pull)
  exact spaceRep_of_point_data Q_T.eps.left Q_T.π.left β₀ t a₀ hmka lamIsoOf hFull hSurj hPull

private lemma quotient_point_rep {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ πP : (schemeStack P.left).toSchPseudofunctor.StrongTrans
        (quotientStackOver G P).X.toSchPseudofunctor,
      (∀ (W : Scheme.{u}) (p : W ⟶ P.left),
        (quotientStackOver G P).str
          ((πP.app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ P.left)) from ⟨⟨p⟩⟩)) = p ≫ P.hom) ∧
      (∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans
          (quotientStackOver G P).X.toSchPseudofunctor),
        let a_T := (t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        let g_T := SliceExtension.g a_T
        let Q_T : QuotientStackObj G P (Over.mk g_T) :=
          (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
        ∃ R : SpaceRep πP t,
          ∃ e : R.space ≅ yoneda.obj Q_T.E.left,
            e.inv ≫ R.toSource = yoneda.map Q_T.eps.left ∧
            e.inv ≫ R.toBase = yoneda.map Q_T.π.left) ∧
      (∃ R₀ : SpaceRep πP πP,
        ∃ e₀ : R₀.space ≅ yoneda.obj (G ⊗ P).left,
          e₀.inv ≫ R₀.toSource = yoneda.map (γ[G, P]).left ∧
          e₀.inv ≫ R₀.toBase = yoneda.map (snd G P).left) := by
  classical
  have hpb_tensor : ∀ (E : Over S),
      IsPullback (fst G E).left (snd G E).left G.hom E.hom :=
    fun E => IsPullback.of_hasPullback G.hom E.hom
  have hmul_one_lift : ∀ {X : Over S} (a : X ⟶ G),
      lift a (toUnit X ≫ η[G]) ≫ μ[G] = a := by
    intro X a
    have h := congrArg (fun k => (a ≫ (ρ_ G).inv) ≫ k) (MonObj.mul_one (X := G))
    have h1 : (a ≫ (ρ_ G).inv) ≫ (G ◁ η[G]) = lift a (toUnit X ≫ η[G]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  have hmul_assoc_lift : ∀ {X : Over S} (a b c : X ⟶ G),
      lift (lift a b ≫ μ[G]) c ≫ μ[G] = lift a (lift b c ≫ μ[G]) ≫ μ[G] := by
    intro X a b c
    have h := congrArg (fun k => lift (lift a b) c ≫ k) (MonObj.mul_assoc (X := G))
    have h1 : lift (lift a b) c ≫ (μ[G] ▷ G) = lift (lift a b ≫ μ[G]) c := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h2 : (lift (lift a b) c ≫ (α_ G G G).hom) ≫ (G ◁ μ[G]) = lift a (lift b c ≫ μ[G]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, ← Category.assoc, ← Category.assoc, h2] at h
    exact h
  have hmul_right_inv_lift : ∀ {X : Over S} (a : X ⟶ G),
      lift a (a ≫ ι[G]) ≫ μ[G] = toUnit X ≫ η[G] := by
    intro X a
    have h := congrArg (a ≫ ·) (GrpObj.right_inv G)
    have h1 : a ≫ lift (𝟙 G) ι[G] = lift a (a ≫ ι[G]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h2 : a ≫ toUnit G = toUnit X := toUnit_unique _ _
    rw [← Category.assoc, h1, ← Category.assoc, h2] at h
    exact h
  have hmul_left_inv_lift : ∀ {X : Over S} (a : X ⟶ G),
      lift (a ≫ ι[G]) a ≫ μ[G] = toUnit X ≫ η[G] := by
    intro X a
    have h := congrArg (a ≫ ·) (GrpObj.left_inv G)
    have h1 : a ≫ lift ι[G] (𝟙 G) = lift (a ≫ ι[G]) a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h2 : a ≫ toUnit G = toUnit X := toUnit_unique _ _
    rw [← Category.assoc, h1, ← Category.assoc, h2] at h
    exact h
  let act₀ : ModObj (M := G) (G ⊗ P) :=
    { smul := (α_ G G P).inv ≫ (μ[G] ▷ P)
      one_smul := by
        change (η[G] ▷ (G ⊗ P)) ≫ (α_ G G P).inv ≫ (μ[G] ▷ P) = (λ_ (G ⊗ P)).hom
        apply CartesianMonoidalCategory.hom_ext
        · simp [MonObj.one_mul, leftUnitor_hom]
        · simp [leftUnitor_hom]
      mul_smul := by
        change (μ[G] ▷ (G ⊗ P)) ≫ (α_ G G P).inv ≫ (μ[G] ▷ P) =
          (α_ G G (G ⊗ P)).hom ≫ G ◁ ((α_ G G P).inv ≫ (μ[G] ▷ P)) ≫ (α_ G G P).inv ≫ (μ[G] ▷ P)
        apply CartesianMonoidalCategory.hom_ext
        · let g1 : (G ⊗ G) ⊗ G ⊗ P ⟶ G := fst (G ⊗ G) (G ⊗ P) ≫ fst G G
          let g2 : (G ⊗ G) ⊗ G ⊗ P ⟶ G := fst (G ⊗ G) (G ⊗ P) ≫ snd G G
          let g3 : (G ⊗ G) ⊗ G ⊗ P ⟶ G := snd (G ⊗ G) (G ⊗ P) ≫ fst G P
          have hL : (μ[G] ▷ (G ⊗ P) ≫ (α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P =
              lift (lift g1 g2 ≫ μ[G]) g3 ≫ μ[G] := by
            rw [Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst]
              rw [← Category.assoc]
              have h0 : fst (G ⊗ G) (G ⊗ P) = lift g1 g2 := by
                apply CartesianMonoidalCategory.hom_ext <;> simp [g1, g2]
              simp [h0]
            · simp [g3]
          have hR : ((α_ G G (G ⊗ P)).hom ≫ G ◁ ((α_ G G P).inv ≫ μ[G] ▷ P) ≫
              (α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P =
              lift g1 (lift g2 g3 ≫ μ[G]) ≫ μ[G] := by
            rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst,
              ← Category.assoc, ← Category.assoc, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp [g1]
            · simp only [Category.assoc, lift_snd]
              have h0 : ((α_ G G (G ⊗ P)).hom ≫ G ◁ ((α_ G G P).inv ≫ μ[G] ▷ P)) ≫
                  snd G (G ⊗ P) =
                  lift (lift g2 g3 ≫ μ[G]) (snd (G ⊗ G) (G ⊗ P) ≫ snd G P) := by
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, Category.assoc, whiskerLeft_snd_assoc,
                    Category.assoc, whiskerRight_fst, ← Category.assoc, ← Category.assoc,
                    ← Category.assoc]
                  simp only [lift_fst]
                  congr 1
                  apply CartesianMonoidalCategory.hom_ext <;> simp [g2, g3]
                · simp
              have h1 : (α_ G G P).inv ≫ fst (G ⊗ G) P ≫ snd G G =
                  snd G (G ⊗ P) ≫ fst G P := by simp
              rw [h1, ← Category.assoc, ← Category.assoc, h0]
              simp
          rw [hL, hR]
          exact hmul_assoc_lift g1 g2 g3
        · simp }
  have hactOver₀ : let _ : ModObj G (G ⊗ P) := act₀
      γ[G, G ⊗ P] ≫ snd G P = snd G (G ⊗ P) ≫ snd G P := by
    let _ : ModObj G (G ⊗ P) := act₀
    change ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ snd G P = snd G (G ⊗ P) ≫ snd G P
    simp
  have hTorsor₀ : @IsFppfGTorsor S G P (G ⊗ P) _ act₀ (snd G P) := by
    let _ : ModObj G (G ⊗ P) := act₀
    have hpbGP := hpb_tensor P
    have hFlat : Flat (snd G P).left :=
      MorphismProperty.of_isPullback hpbGP (inferInstance : Flat G.hom)
    have hLFP : LocallyOfFinitePresentation (snd G P).left :=
      MorphismProperty.of_isPullback hpbGP (inferInstance : LocallyOfFinitePresentation G.hom)
    have hSurj : Surjective (snd G P).left := by
      let s₀ : P ⟶ G ⊗ P := lift (toUnit P ≫ η[G]) (𝟙 P)
      have hs₀ : s₀.left ≫ (snd G P).left = 𝟙 P.left :=
        congrArg CommaMorphism.left (lift_snd (toUnit P ≫ η[G]) (𝟙 P))
      refine ⟨fun p => ⟨s₀.left p, ?_⟩⟩
      exact congrArg (fun (f : P.left ⟶ P.left) => f p) hs₀
    have hIso : IsIso (fppfTorsorMap (snd G P) hactOver₀) := by
      let Q : Over S := Over.mk (pullback.fst (snd G P).left (snd G P).left ≫ (G ⊗ P).hom)
      let q₁ : Q ⟶ G ⊗ P := Over.homMk (pullback.fst (snd G P).left (snd G P).left) rfl
      let q₂ : Q ⟶ G ⊗ P := Over.homMk (pullback.snd (snd G P).left (snd G P).left) (by
        change pullback.snd (snd G P).left (snd G P).left ≫ (G ⊗ P).hom =
          pullback.fst (snd G P).left (snd G P).left ≫ (G ⊗ P).hom
        rw [← Over.w (snd G P), ← Category.assoc, ← pullback.condition, Category.assoc])
      have hq₁₂ : q₁ ≫ snd G P = q₂ ≫ snd G P := Over.OverMorphism.ext pullback.condition
      let invOver : Q ⟶ G ⊗ (G ⊗ P) :=
        lift (lift (q₁ ≫ fst G P) (q₂ ≫ fst G P ≫ ι[G]) ≫ μ[G]) q₂
      refine ⟨invOver.left, ?_, ?_⟩
      · let fOver : G ⊗ (G ⊗ P) ⟶ Q := Over.homMk (fppfTorsorMap (snd G P) hactOver₀) (by
          change fppfTorsorMap (snd G P) hactOver₀ ≫ pullback.fst (snd G P).left (snd G P).left ≫
            (G ⊗ P).hom = (G ⊗ (G ⊗ P)).hom
          rw [← Category.assoc, fppfTorsorMap, pullback.lift_fst]
          exact Over.w γ[G, G ⊗ P])
        have hf1 : fOver ≫ q₁ = γ[G, G ⊗ P] :=
          Over.OverMorphism.ext (pullback.lift_fst _ _ _)
        have hf2 : fOver ≫ q₂ = snd G (G ⊗ P) :=
          Over.OverMorphism.ext (pullback.lift_snd _ _ _)
        have hcompOver : fOver ≫ invOver = 𝟙 (G ⊗ (G ⊗ P)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, invOver, lift_fst, Category.id_comp]
            rw [← Category.assoc, comp_lift, ← Category.assoc fOver, hf1,
              ← Category.assoc fOver, hf2]
            have hγfst : γ[G, G ⊗ P] ≫ fst G P =
                lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) ≫ μ[G] := by
              change ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P = _
              rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
              congr 1
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [hγfst, hmul_assoc_lift, ← Category.assoc (snd G (G ⊗ P)),
              hmul_right_inv_lift]
            exact hmul_one_lift (fst G (G ⊗ P))
          · simp [invOver, hf2]
        exact congrArg CommaMorphism.left hcompOver
      · apply pullback.hom_ext
        · rw [Category.assoc, fppfTorsorMap, pullback.lift_fst, Category.id_comp]
          change (invOver ≫ γ[G, G ⊗ P]).left = q₁.left
          apply congrArg CommaMorphism.left
          apply CartesianMonoidalCategory.hom_ext
          · have hγfst : γ[G, G ⊗ P] ≫ fst G P =
                lift (fst G (G ⊗ P)) (snd G (G ⊗ P) ≫ fst G P) ≫ μ[G] := by
              change ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P = _
              rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
              congr 1
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [Category.assoc, hγfst, ← Category.assoc, comp_lift]
            simp only [invOver, lift_fst, lift_snd_assoc]
            rw [hmul_assoc_lift, ← Category.assoc q₂, hmul_left_inv_lift]
            exact hmul_one_lift (q₁ ≫ fst G P)
          · rw [Category.assoc, hactOver₀, ← Category.assoc]
            simpa [invOver] using hq₁₂.symm
        · rw [Category.assoc, fppfTorsorMap, pullback.lift_snd, Category.id_comp]
          change (invOver ≫ snd G (G ⊗ P)).left = q₂.left
          exact congrArg CommaMorphism.left (lift_snd _ _)
    exact ⟨hactOver₀, hFlat, hSurj, hLFP, hIso⟩
  let trivObjP : QuotientStackObj G P P :=
    { E := G ⊗ P
      π := snd G P
      act := act₀
      isTorsor := hTorsor₀
      eps := γ[G, P]
      isEquivariant := by
        let _ : ModObj G (G ⊗ P) := act₀
        refine ⟨?_⟩
        change ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ γ[G, P] = G ◁ γ[G, P] ≫ γ[G, P]
        have hmul : μ[G] ▷ P ≫ γ[G, P] = (α_ G G P).hom ≫ G ◁ γ[G, P] ≫ γ[G, P] :=
          ModObj.mul_smul P
        rw [Category.assoc, hmul, Iso.inv_hom_id_assoc] }
  let β₀ : (quotientStackOver G P).X.toSchPseudofunctor.obj ⟨op P.left⟩ :=
    SliceExtension.mk (F := quotientSlice G P) P.hom trivObjP
  let πP : (schemeStack P.left).toSchPseudofunctor.StrongTrans
      (quotientStackOver G P).X.toSchPseudofunctor :=
    pointTrans (quotientStackOver G P).X.toSchPseudofunctor P.left β₀
  let sec₀ (W : Scheme.{u}) (p : W ⟶ P.left) :
      Over.mk (p ≫ P.hom) ⟶
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).E :=
    pullback.lift
      (lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G])
        (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P))
      (𝟙 (Over.mk (p ≫ P.hom)))
      (by
        change lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G])
            (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ snd G P =
          𝟙 (Over.mk (p ≫ P.hom)) ≫ (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P)
        simp)
  have hsec₀_π : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).π =
        𝟙 (Over.mk (p ≫ P.hom)) := fun W p => pullback.lift_snd _ _ _
  have hsec₀_eps : ∀ (W : Scheme.{u}) (p : W ⟶ P.left),
      sec₀ W p ≫
        (QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP).eps =
        Over.homMk p rfl := by
    intro W p
    dsimp [QuotientStack.pullbackObj, sec₀]
    rw [pullback.lift_fst_assoc]
    change lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G])
        (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ γ[G, P] =
      Over.homMk p rfl
    have h := congrArg (fun k => ((Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ (λ_ P).inv) ≫ k)
      (ModObj.one_smul (M := G) P)
    have h1 : ((Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ (λ_ P).inv) ≫ (η[G] ▷ P) =
        lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) (Over.homMk p rfl) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change ((Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ (λ_ P).inv) ≫ (η[G] ▷ P) ≫ γ[G, P] =
      ((Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) ≫ (λ_ P).inv) ≫ (λ_ P).hom at h
    rw [← Category.assoc, h1] at h
    simpa [Category.assoc] using h
  have hsec₀_pull : ∀ {W₁ W₂ : Scheme.{u}} (s : W₂ ⟶ W₁) (p : W₁ ⟶ P.left)
      (sp : W₂ ⟶ P.left) (hsp_eq : s ≫ p = sp),
      let pOver : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
      let sOver : Over.mk (sp ≫ P.hom) ⟶ Over.mk (p ≫ P.hom) :=
        Over.homMk s (by rw [← hsp_eq, Category.assoc]; rfl)
      let spOver : Over.mk (sp ≫ P.hom) ⟶ P := Over.homMk sp rfl
      have hsp : sOver ≫ pOver = spOver := by ext; simp [sOver, pOver, spOver, hsp_eq]
      sec₀ W₂ sp ≫
        ((((quotientSlice G P).mapComp' pOver.op.toLoc sOver.op.toLoc spOver.op.toLoc
          (by rw [← hsp]; rfl)).hom.toNatTrans.app trivObjP).u) =
        pullback.lift (sOver ≫ sec₀ W₁ p) (𝟙 (Over.mk (sp ≫ P.hom)))
          (by
            change (sOver ≫ sec₀ W₁ p) ≫ (QuotientStack.pullbackObj pOver trivObjP).π =
              𝟙 (Over.mk (sp ≫ P.hom)) ≫ sOver
            rw [Category.assoc sOver, hsec₀_π W₁ p, Category.comp_id, Category.id_comp]) := by
    intro W₁ W₂ s p sp hsp_eq pOver sOver spOver hsp
    subst hsp_eq
    have hgen : ∀ (sp' : Over.mk ((s ≫ p) ≫ P.hom) ⟶ P) (h : sOver ≫ pOver = sp'),
        pullback.lift (lift (toUnit (Over.mk ((s ≫ p) ≫ P.hom)) ≫ η[G]) sp') (𝟙 _)
          (by change lift _ sp' ≫ snd G P = 𝟙 _ ≫ sp'; simp) ≫
        ((((quotientSlice G P).mapComp' pOver.op.toLoc sOver.op.toLoc sp'.op.toLoc
          (by rw [← h]; rfl)).hom.toNatTrans.app trivObjP).u) =
        pullback.lift (sOver ≫ sec₀ W₁ p) (𝟙 (Over.mk ((s ≫ p) ≫ P.hom)))
          (by
            change (sOver ≫ sec₀ W₁ p) ≫ (QuotientStack.pullbackObj pOver trivObjP).π =
              𝟙 (Over.mk ((s ≫ p) ≫ P.hom)) ≫ sOver
            rw [Category.assoc sOver, hsec₀_π W₁ p, Category.comp_id, Category.id_comp]) := by
      intro sp' h
      subst h
      erw [Pseudofunctor.mapComp'_eq_mapComp]
      let lhs : Over.mk ((s ≫ p) ≫ P.hom) ⟶ pullback trivObjP.π (sOver ≫ pOver) :=
        pullback.lift (lift (toUnit (Over.mk ((s ≫ p) ≫ P.hom)) ≫ η[G]) (sOver ≫ pOver))
          (𝟙 _) (by simp [trivObjP])
      change lhs ≫ (pullbackLeftPullbackSndIso trivObjP.π pOver sOver).inv = _
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [Category.assoc lhs, Category.assoc lhs,
            Category.assoc (pullbackLeftPullbackSndIso trivObjP.π pOver sOver).inv,
            pullbackLeftPullbackSndIso_inv_fst, pullback.lift_fst]
          erw [pullback.lift_fst, Category.assoc sOver, pullback.lift_fst]
          apply CartesianMonoidalCategory.hom_ext <;> simp [pOver]
        · rw [Category.assoc lhs, Category.assoc lhs,
            Category.assoc (pullbackLeftPullbackSndIso trivObjP.π pOver sOver).inv,
            pullbackLeftPullbackSndIso_inv_fst_snd, pullback.lift_snd_assoc]
          erw [pullback.lift_fst, Category.assoc sOver, pullback.lift_snd]
          rw [Category.comp_id, Category.id_comp]
      · rw [Category.assoc lhs, pullbackLeftPullbackSndIso_inv_snd_snd, pullback.lift_snd]
        exact (pullback.lift_snd _ _ _).symm
    exact hgen spOver hsp
  have hBij : ∀ (W : Scheme.{u}) (p : W ⟶ P.left)
      (Q : QuotientStackObj G P (Over.mk (p ≫ P.hom)))
      (e0 : Over.mk (p ≫ P.hom) ⟶ Q.E),
      e0 ≫ Q.π = 𝟙 _ → e0 ≫ Q.eps = Over.homMk p rfl →
      ∃! u : QuotientStack.pullbackObj (Over.homMk p rfl : Over.mk (p ≫ P.hom) ⟶ P) trivObjP ⟶ Q,
        sec₀ W p ≫ u.u = e0 := by
    intro W p Q e0 he0π he0eps
    let pOver : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
    let x_p : QuotientStackObj G P (Over.mk (p ≫ P.hom)) :=
      QuotientStack.pullbackObj pOver trivObjP
    have hone_smul_lift : ∀ {E : Over S} [ModObj G E] {X : Over S} (a : X ⟶ E),
        lift (toUnit X ≫ η[G]) a ≫ γ[G, E] = a := by
      intro E _ X a
      have h := congrArg (fun k => (a ≫ (λ_ E).inv) ≫ k) (ModObj.one_smul (M := G) E)
      have h1 : (a ≫ (λ_ E).inv) ≫ (η[G] ▷ E) = lift (toUnit X ≫ η[G]) a := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      change (a ≫ (λ_ E).inv) ≫ (η[G] ▷ E) ≫ γ[G, E] = (a ≫ (λ_ E).inv) ≫ (λ_ E).hom at h
      rw [← Category.assoc, h1] at h
      simpa [Category.assoc] using h
    let sec₀ : Over.mk (p ≫ P.hom) ⟶ pullback trivObjP.π pOver := sec₀ W p
    let toTriv : pullback trivObjP.π pOver ⟶ G ⊗ Over.mk (p ≫ P.hom) :=
      lift (pullback.fst trivObjP.π pOver ≫ fst G P) (pullback.snd trivObjP.π pOver)
    let ofTriv : G ⊗ Over.mk (p ≫ P.hom) ⟶ pullback trivObjP.π pOver :=
      pullback.lift (G ◁ pOver) (snd G (Over.mk (p ≫ P.hom)))
        (by change (G ◁ pOver) ≫ snd G P = snd G (Over.mk (p ≫ P.hom)) ≫ pOver; simp)
    have hto_of : toTriv ≫ ofTriv = 𝟙 (pullback trivObjP.π pOver) := by
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, whiskerLeft_fst,
            lift_fst, Category.id_comp]
        · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, whiskerLeft_snd,
            ← Category.assoc, lift_snd, Category.id_comp]
          exact pullback.condition.symm
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        exact lift_snd _ _
    have hof_to : ofTriv ≫ toTriv = 𝟙 (G ⊗ Over.mk (p ≫ P.hom)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, pullback.lift_fst, whiskerLeft_fst,
          Category.id_comp]
      · rw [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    have hsec_π : sec₀ ≫ pullback.snd trivObjP.π pOver = 𝟙 (Over.mk (p ≫ P.hom)) :=
      pullback.lift_snd _ _ _
    have hsec_eps : sec₀ ≫ pullback.fst trivObjP.π pOver ≫ γ[G, P] = pOver := by
      rw [← Category.assoc, pullback.lift_fst]
      exact hone_smul_lift pOver
    have hof_sec : (G ◁ sec₀) ≫ pullbackSMul trivObjP.π pOver hactOver₀ = ofTriv := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSMul, pullback.lift_fst, ← whiskerLeft_comp_assoc,
          pullback.lift_fst]
        simp only [ofTriv, pullback.lift_fst]
        apply CartesianMonoidalCategory.hom_ext
        · change (G ◁ lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) pOver) ≫
              ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P = (G ◁ pOver) ≫ fst G P
          rw [Category.assoc, whiskerRight_fst]
          have h1 : (G ◁ lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) pOver) ≫
              (α_ G G P).inv ≫ fst (G ⊗ G) P =
              lift (fst G (Over.mk (p ≫ P.hom))) (toUnit (G ⊗ Over.mk (p ≫ P.hom)) ≫ η[G]) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← Category.assoc, Category.assoc (G ◁ _), h1, hmul_one_lift]
          simp
        · change (G ◁ lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) pOver) ≫
              ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ snd G P = (G ◁ pOver) ≫ snd G P
          simp [Category.assoc]
      · rw [Category.assoc, pullbackSMul, pullback.lift_snd, ← Category.assoc, whiskerLeft_snd,
          Category.assoc, hsec_π, Category.comp_id]
        simp [ofTriv]
    have hto_mod : (G ◁ toTriv) ≫ ((α_ G G (Over.mk (p ≫ P.hom))).inv ≫ μ[G] ▷ Over.mk (p ≫ P.hom)) =
        pullbackSMul trivObjP.π pOver hactOver₀ ≫ toTriv := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerRight_fst, Category.assoc, lift_fst,
          pullbackSMul, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst,
          Category.assoc]
        change (G ◁ toTriv) ≫ (α_ G G (Over.mk (p ≫ P.hom))).inv ≫
            fst (G ⊗ G) (Over.mk (p ≫ P.hom)) ≫ μ[G] =
          (G ◁ pullback.fst trivObjP.π pOver) ≫ ((α_ G G P).inv ≫ μ[G] ▷ P) ≫ fst G P
        rw [Category.assoc, whiskerRight_fst, ← Category.assoc (G ◁ toTriv),
          ← Category.assoc ((G ◁ toTriv) ≫ _), ← Category.assoc (G ◁ pullback.fst trivObjP.π pOver),
          ← Category.assoc ((G ◁ pullback.fst trivObjP.π pOver) ≫ _)]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, associator_inv_fst_fst, whiskerLeft_fst]
          exact (whiskerLeft_fst G (pullback.fst trivObjP.π pOver)).symm
        · simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc, toTriv, lift_fst]
          exact (whiskerLeft_snd_assoc G (pullback.fst trivObjP.π pOver) (fst G P)).symm
      · rw [Category.assoc, Category.assoc, whiskerRight_snd, Category.assoc, lift_snd,
          pullbackSMul, pullback.lift_snd]
        simp [toTriv]
    let toFun (u : x_p ⟶ Q) :
        { e : Over.mk (p ≫ P.hom) ⟶ Q.E // e ≫ Q.π = 𝟙 _ ∧ e ≫ Q.eps = pOver } :=
      let uu : pullback trivObjP.π pOver ⟶ Q.E := u.u
      ⟨sec₀ ≫ uu, by
        have h1 : uu ≫ Q.π = pullback.snd trivObjP.π pOver := u.overT
        rw [Category.assoc, h1, hsec_π],
        by
        have h1 : uu ≫ Q.eps = pullback.fst trivObjP.π pOver ≫ γ[G, P] := u.commutes
        rw [Category.assoc, h1, hsec_eps]⟩
    let invFun (e : { e : Over.mk (p ≫ P.hom) ⟶ Q.E // e ≫ Q.π = 𝟙 _ ∧ e ≫ Q.eps = pOver }) :
        x_p ⟶ Q :=
      let u_e : pullback trivObjP.π pOver ⟶ Q.E := toTriv ≫ (G ◁ e.1) ≫ γ[G, Q.E]
      have hu_π : u_e ≫ Q.π = pullback.snd trivObjP.π pOver := by
        dsimp [u_e]
        rw [Category.assoc, Category.assoc, Q.isTorsor.actOver, ← Category.assoc (G ◁ e.1),
          whiskerLeft_snd, Category.assoc, e.2.1, Category.comp_id]
        exact lift_snd _ _
      have hu_eps : u_e ≫ Q.eps = pullback.fst trivObjP.π pOver ≫ γ[G, P] := by
        dsimp [u_e]
        have hqe : γ[G, Q.E] ≫ Q.eps = (G ◁ Q.eps) ≫ γ[G, P] := Q.isEquivariant.smul_hom
        rw [Category.assoc, Category.assoc, hqe, ← Category.assoc (G ◁ e.1),
          ← whiskerLeft_comp, e.2.2, ← Category.assoc]
        have h1 : toTriv ≫ (G ◁ pOver) = pullback.fst trivObjP.π pOver := by
          have := congrArg (· ≫ pullback.fst trivObjP.π pOver) hto_of
          simpa [ofTriv, Category.assoc] using this
        rw [h1]
      let _ : ModObj G (pullback trivObjP.π pOver) := x_p.act
      have hu_mod : IsModHom G u_e := by
        refine ⟨?_⟩
        change pullbackSMul trivObjP.π pOver hactOver₀ ≫ u_e = (G ◁ u_e) ≫ γ[G, Q.E]
        dsimp [u_e]
        rw [← Category.assoc, ← hto_mod, Category.assoc, Category.assoc]
        have hnat : (μ[G] ▷ Over.mk (p ≫ P.hom)) ≫ (G ◁ e.1) =
            ((G ⊗ G) ◁ e.1) ≫ (μ[G] ▷ Q.E) := (MonoidalCategory.whisker_exchange μ[G] e.1).symm
        have hmulQ : μ[G] ▷ Q.E ≫ γ[G, Q.E] = (α_ G G Q.E).hom ≫ G ◁ γ[G, Q.E] ≫ γ[G, Q.E] :=
          ModObj.mul_smul Q.E
        rw [← Category.assoc (μ[G] ▷ Over.mk (p ≫ P.hom)), hnat, Category.assoc, hmulQ]
        have hnat2 : ((α_ G G (Over.mk (p ≫ P.hom))).inv ≫ ((G ⊗ G) ◁ e.1)) ≫ (α_ G G Q.E).hom =
            G ◁ (G ◁ e.1) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc (α_ G G (Over.mk (p ≫ P.hom))).inv,
          ← Category.assoc ((α_ G G (Over.mk (p ≫ P.hom))).inv ≫ _), hnat2,
          whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
      have hu_iso : IsIso u_e := by
        have hIsoLeft : IsIso u_e.left := by
          let τQ := fppfTorsorMap Q.π Q.isTorsor.actOver
          have hcondV : 𝟙 Q.E.left ≫ Q.π.left = (Q.π.left ≫ e.1.left) ≫ Q.π.left := by
            rw [Category.id_comp, Category.assoc, ← Over.comp_left, e.2.1, Over.id_left,
              Category.comp_id]
          let v₀ : Q.E.left ⟶ pullback Q.π.left Q.π.left :=
            pullback.lift (𝟙 Q.E.left) (Q.π.left ≫ e.1.left) hcondV
          let v : Q.E.left ⟶ (pullback trivObjP.π pOver).left :=
            v₀ ≫ inv τQ ≫ (G ◁ Q.π).left ≫ ofTriv.left
          refine ⟨v, ?_, ?_⟩
          · have huv₀ : u_e.left ≫ v₀ = (toTriv ≫ (G ◁ e.1)).left ≫ τQ := by
              apply pullback.hom_ext
              · have hτfst : τQ ≫ pullback.fst Q.π.left Q.π.left = (γ[G, Q.E]).left :=
                  pullback.lift_fst _ _ _
                rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, hτfst]
                rfl
              · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← Over.comp_left,
                  hu_π, Category.assoc]
                have hτsnd : τQ ≫ pullback.snd Q.π.left Q.π.left = (snd G Q.E).left :=
                  pullback.lift_snd _ _ _
                rw [hτsnd]
                change (pullback.snd trivObjP.π pOver ≫ e.1).left =
                  (toTriv ≫ (G ◁ e.1) ≫ snd G Q.E).left
                apply congrArg CommaMorphism.left
                rw [whiskerLeft_snd, ← Category.assoc]
                exact (congrArg (· ≫ e.1) (lift_snd _ _)).symm
            calc u_e.left ≫ v
                = (u_e.left ≫ v₀) ≫ inv τQ ≫ (G ◁ Q.π).left ≫ ofTriv.left := by
                  simp [v, Category.assoc]
              _ = (toTriv ≫ (G ◁ e.1)).left ≫ (τQ ≫ inv τQ) ≫ (G ◁ Q.π).left ≫ ofTriv.left := by
                  rw [huv₀, Category.assoc, Category.assoc]
              _ = ((toTriv ≫ (G ◁ e.1) ≫ (G ◁ Q.π)) ≫ ofTriv).left := by
                  simp [Over.comp_left, Category.assoc]
              _ = (toTriv ≫ ofTriv).left := by
                  rw [← whiskerLeft_comp, e.2.1, whiskerLeft_id, Category.comp_id]
              _ = 𝟙 (pullback trivObjP.π pOver).left := by rw [hto_of]; rfl
          · have h1 : (G ◁ Q.π).left ≫ ofTriv.left ≫ u_e.left =
                (G ◁ (Q.π ≫ e.1)).left ≫ γ[G, Q.E].left := by
              change ((G ◁ Q.π) ≫ ofTriv ≫ toTriv ≫ (G ◁ e.1) ≫ γ[G, Q.E]).left = _
              rw [← Category.assoc ofTriv, hof_to, Category.id_comp, ← whiskerLeft_comp_assoc]
              rfl
            have h2 : v₀ ≫ inv τQ ≫ (G ◁ (Q.π ≫ e.1)).left = v₀ ≫ inv τQ := by
              have htau : τQ ≫ pullback.snd Q.π.left Q.π.left = (snd G Q.E).left :=
                pullback.lift_snd _ _ _
              have hv_snd : (v₀ ≫ inv τQ) ≫ (snd G Q.E).left = Q.π.left ≫ e.1.left := by
                rw [← htau, Category.assoc, IsIso.inv_hom_id_assoc]
                exact pullback.lift_snd _ _ _
              have hS : (v₀ ≫ inv τQ) ≫ (G ⊗ Q.E).hom = Q.E.hom := by
                rw [← Over.w (snd G Q.E), ← Category.assoc, hv_snd, Category.assoc, Over.w e.1,
                  Over.w Q.π]
              let mOver : Q.E ⟶ G ⊗ Q.E := Over.homMk (v₀ ≫ inv τQ) hS
              have hm_snd : mOver ≫ snd G Q.E = Q.π ≫ e.1 := Over.OverMorphism.ext hv_snd
              have hm_eq : mOver ≫ (G ◁ (Q.π ≫ e.1)) = mOver := by
                apply CartesianMonoidalCategory.hom_ext
                · simp
                · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, hm_snd, Category.assoc,
                    ← Category.assoc e.1, e.2.1, Category.id_comp]
              exact congrArg CommaMorphism.left hm_eq
            calc v ≫ u_e.left
                = v₀ ≫ inv τQ ≫ (G ◁ Q.π).left ≫ ofTriv.left ≫ u_e.left := by
                  simp [v, Category.assoc]
              _ = (v₀ ≫ inv τQ ≫ (G ◁ (Q.π ≫ e.1)).left) ≫ γ[G, Q.E].left := by
                  rw [h1, Category.assoc, Category.assoc]
              _ = (v₀ ≫ inv τQ) ≫ γ[G, Q.E].left := by rw [h2]
              _ = (v₀ ≫ inv τQ) ≫ τQ ≫ pullback.fst Q.π.left Q.π.left := by
                  simp [τQ, fppfTorsorMap]
              _ = v₀ ≫ pullback.fst Q.π.left Q.π.left := by
                  rw [Category.assoc, IsIso.inv_hom_id_assoc]
              _ = 𝟙 Q.E.left := pullback.lift_fst _ _ _
        have _ : IsIso ((Over.forget S).map u_e) := hIsoLeft
        exact isIso_of_reflects_iso u_e (Over.forget S)
      ⟨u_e, hu_π, hu_iso, hu_mod, hu_eps⟩
    have hleft_inv : ∀ u : x_p ⟶ Q, invFun (toFun u) = u := by
      intro u
      apply QuotientStackHom.ext
      have _ : IsIso ofTriv := ⟨toTriv, hof_to, hto_of⟩
      let uu : pullback trivObjP.π pOver ⟶ Q.E := u.u
      change toTriv ≫ (G ◁ (sec₀ ≫ uu)) ≫ γ[G, Q.E] = uu
      apply (cancel_epi ofTriv).1
      have hu_mod : pullbackSMul trivObjP.π pOver hactOver₀ ≫ uu = (G ◁ uu) ≫ γ[G, Q.E] :=
        u.equivariant.smul_hom
      rw [← Category.assoc, hof_to, Category.id_comp, whiskerLeft_comp_assoc,
        ← hu_mod, ← Category.assoc, hof_sec]
    have hright_inv : ∀ e : { e : Over.mk (p ≫ P.hom) ⟶ Q.E // e ≫ Q.π = 𝟙 _ ∧ e ≫ Q.eps = pOver },
        toFun (invFun e) = e := by
      intro e
      apply Subtype.ext
      dsimp [toFun, invFun]
      have hsec_to : sec₀ ≫ toTriv = lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G])
          (𝟙 (Over.mk (p ≫ P.hom))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, ← Category.assoc, pullback.lift_fst, lift_fst, lift_fst]
        · rw [Category.assoc, lift_snd, pullback.lift_snd, lift_snd]
      rw [← Category.assoc, hsec_to]
      have h1 : lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) (𝟙 (Over.mk (p ≫ P.hom))) ≫
          (G ◁ e.1) = lift (toUnit (Over.mk (p ≫ P.hom)) ≫ η[G]) e.1 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, h1]
      exact hone_smul_lift e.1
    refine ⟨invFun ⟨e0, he0π, he0eps⟩, congrArg Subtype.val (hright_inv ⟨e0, he0π, he0eps⟩), ?_⟩
    intro u hu
    have htf : toFun u = ⟨e0, he0π, he0eps⟩ := Subtype.ext hu
    rw [← hleft_inv u, htf]
  have hRep_πP : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans
        (quotientStackOver G P).X.toSchPseudofunctor),
      let a_T := (t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
      let g_T := SliceExtension.g a_T
      let Q_T : QuotientStackObj G P (Over.mk g_T) :=
        (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
      ∃ R : SpaceRep πP t,
        ∃ e : R.space ≅ yoneda.obj Q_T.E.left,
          e.inv ≫ R.toSource = yoneda.map Q_T.eps.left ∧
          e.inv ≫ R.toBase = yoneda.map Q_T.π.left :=
    fun T t => quotient_slice_space_rep G P trivObjP sec₀ hsec₀_π hsec₀_eps hsec₀_pull hBij T t
  refine ⟨πP, ?_, hRep_πP, ?_⟩
  · intro W p
    exact SliceExtension.pullObj_g p β₀
  · obtain ⟨R₀, e₀, hts₀, htb₀⟩ := hRep_πP P.left πP
    let a_P := (πP.app ⟨op P.left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)
    let g_P := SliceExtension.g a_P
    let Q_P : QuotientStackObj G P (Over.mk g_P) :=
      (SliceExtension.base_eq a_P).symm ▸ a_P.1.fiber
    -- `Q_P` is the pullback of `trivObjP` along `id : Over.mk (𝟙 P.left ≫ P.hom) ≅ P`,
    -- so `Q_P.E ≅ G ⊗ P` compatibly with `eps` and `π`.
    have hE_iso : ∃ iso : Q_P.E.left ≅ (G ⊗ P).left,
        iso.inv ≫ Q_P.eps.left = (γ[G, P]).left ∧ iso.inv ≫ Q_P.π.left = (snd G P).left := by
      let idP : Over.mk (𝟙 P.left ≫ P.hom) ⟶ P := Over.homMk (𝟙 P.left) rfl
      have hQ_eq : Q_P = QuotientStack.pullbackObj idP trivObjP := rfl
      have _ : IsIso idP := by
        refine ⟨Over.homMk (𝟙 P.left) (by simp), ?_, ?_⟩
        · apply Over.OverMorphism.ext; simp [idP]
        · apply Over.OverMorphism.ext; simp [idP]
      let fIso : pullback (snd G P) idP ≅ G ⊗ P :=
        { hom := pullback.fst (snd G P) idP
          inv := pullback.lift (𝟙 (G ⊗ P)) (snd G P ≫ inv idP) (by simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.condition,
                Category.assoc, IsIso.hom_inv_id, Category.comp_id]
              exact (Category.id_comp _).symm
          inv_hom_id := pullback.lift_fst _ _ _ }
      refine ⟨(Over.forget S).mapIso fIso, ?_, ?_⟩
      · change (fIso.inv ≫ pullback.fst (snd G P) idP ≫ γ[G, P]).left = (γ[G, P]).left
        rw [← Category.assoc, fIso.inv_hom_id, Category.id_comp]
      · change (fIso.inv ≫ pullback.snd (snd G P) idP).left = (snd G P).left
        rw [show fIso.inv ≫ pullback.snd (snd G P) idP = snd G P ≫ inv idP from
          pullback.lift_snd _ _ _]
        have hinvL : (inv idP).left = 𝟙 P.left := by
          have h := congrArg CommaMorphism.left (IsIso.hom_inv_id idP)
          exact (Category.id_comp (inv idP).left).symm.trans h
        rw [Over.comp_left, hinvL, Category.comp_id]
    obtain ⟨iso, hiso_eps, hiso_π⟩ := hE_iso
    refine ⟨R₀, e₀ ≪≫ yoneda.mapIso iso, ?_, ?_⟩
    · change yoneda.map iso.inv ≫ e₀.inv ≫ R₀.toSource = yoneda.map (γ[G, P]).left
      rw [hts₀, ← Functor.map_comp, hiso_eps]
    · change yoneda.map iso.inv ≫ e₀.inv ≫ R₀.toBase = yoneda.map (snd G P).left
      rw [htb₀, ← Functor.map_comp, hiso_π]

private lemma quotient_p_properties {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [IsFinite G.hom] [ModObj G P]
    (_hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (quotientStackOver G P)) :
    LocallyOfFiniteType P.hom ∧ QuasiCompact P.hom := by
  classical
  have hpb_tensor : ∀ (E : Over S),
      IsPullback (fst G E).left (snd G E).left G.hom E.hom :=
    fun E => IsPullback.of_hasPullback G.hom E.hom
  have hTorsor_smooth_finite : ∀ {T E : Over S} [ModObj G E] (π : E ⟶ T)
      [IsFppfGTorsor (G := G) π], Smooth π.left ∧ IsFinite π.left := by
    intro T E _ π hTor
    have hpbGE := hpb_tensor E
    have hSndSmooth : Smooth (snd G E).left :=
      MorphismProperty.of_isPullback hpbGE (inferInstance : Smooth G.hom)
    have hSndFin : IsFinite (snd G E).left :=
      MorphismProperty.of_isPullback hpbGE (inferInstance : IsFinite G.hom)
    let τ := fppfTorsorMap π hTor.actOver
    have hτ_eq : τ ≫ pullback.snd π.left π.left = (snd G E).left := by
      simp [τ, fppfTorsorMap]
    have hpbSnd : pullback.snd π.left π.left = inv τ ≫ (snd G E).left := by
      rw [← hτ_eq, IsIso.inv_hom_id_assoc]
    have hPbSmooth : Smooth (pullback.snd π.left π.left) := by
      rw [hpbSnd]; exact MorphismProperty.comp_mem @Smooth _ _ inferInstance hSndSmooth
    have hPbFin : IsFinite (pullback.snd π.left π.left) := by
      rw [hpbSnd]; exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance hSndFin
    have _ : IsZariskiLocalAtTarget (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
      @HasAffineProperty.instIsZariskiLocalAtTarget @Smooth.{u} _
        (HasRingHomProperty.HasAffineProperty @Smooth.{u})
    have _ : IsZariskiLocalAtTarget (@IsFinite.{u} : MorphismProperty Scheme.{u}) :=
      @HasAffineProperty.instIsZariskiLocalAtTarget @IsFinite.{u} _
        IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
    let fppfM : MorphismProperty Scheme.{u} :=
      (@Surjective.{u} : MorphismProperty Scheme.{u}) ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}
    have hSmoothDesc : MorphismProperty.DescendsAlong (@Smooth.{u} : MorphismProperty Scheme.{u})
        fppfM :=
      (fun (P : MorphismProperty Scheme.{u})
          [P.DescendsAlong
            ((@Surjective.{u} : MorphismProperty Scheme.{u}) ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})]
          [IsZariskiLocalAtTarget P] =>
        (inferInstance : P.DescendsAlong fppfM))
        @Smooth.{u}
    have hFinDesc : MorphismProperty.DescendsAlong (@IsFinite.{u} : MorphismProperty Scheme.{u})
        fppfM :=
      (fun (P : MorphismProperty Scheme.{u})
          [P.DescendsAlong
            ((@Surjective.{u} : MorphismProperty Scheme.{u}) ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})]
          [IsZariskiLocalAtTarget P] =>
        (inferInstance : P.DescendsAlong fppfM))
        @IsFinite.{u}
    have hπfppf : fppfM π.left :=
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    refine ⟨?_, ?_⟩
    · exact hSmoothDesc.of_isPullback (IsPullback.of_hasPullback π.left π.left).flip hπfppf hPbSmooth
    · exact hFinDesc.of_isPullback (IsPullback.of_hasPullback π.left π.left).flip hπfppf hPbFin
  obtain ⟨πP, hπP_str, hRep_πP, R₀, e₀, hts₀, htb₀⟩ := quotient_point_rep G P
  have hP_atlas : ∃ A : SmoothAtlas (quotientStackOver G P).X.toSchPseudofunctor,
      ∃ e : A.U ≅ P.left, e.inv ≫ (quotientStackOver G P).atlasStr A = P.hom := by
    let A : SmoothAtlas (quotientStackOver G P).X.toSchPseudofunctor :=
      { U := P.left
        map := πP
        isSmooth := by
          refine ⟨(schemeStack P.left).isGroupoid, (quotientStackOver G P).X.isGroupoid,
            fun T t => ?_⟩
          obtain ⟨R, e, -, htb⟩ := hRep_πP T t
          let a_T := (t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
          let Q_T : QuotientStackObj G P (Over.mk (SliceExtension.g a_T)) :=
            (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
          have hSm : Smooth Q_T.π.left :=
            (@hTorsor_smooth_finite _ _ Q_T.act Q_T.π Q_T.isTorsor).1
          refine ⟨R, ⟨⟨Q_T.E.left, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
          rw [htb, yoneda.preimage_map]
          exact hSm
        isSurjective := by
          refine ⟨(schemeStack P.left).isGroupoid, (quotientStackOver G P).X.isGroupoid,
            fun T t => ?_⟩
          obtain ⟨R, e, -, htb⟩ := hRep_πP T t
          let a_T := (t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
          let Q_T : QuotientStackObj G P (Over.mk (SliceExtension.g a_T)) :=
            (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
          have hSurj : Surjective Q_T.π.left := Q_T.isTorsor.isSurjective
          refine ⟨R, ⟨⟨Q_T.E.left, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
          rw [htb, yoneda.preimage_map]
          exact hSurj }
    refine ⟨A, Iso.refl P.left, ?_⟩
    change 𝟙 P.left ≫ (quotientStackOver G P).atlasStr A = P.hom
    rw [Category.id_comp]
    exact (hπP_str P.left (𝟙 P.left)).trans (Category.id_comp P.hom)
  have hP_lft : LocallyOfFiniteType P.hom := by
    obtain ⟨A1, _, hA1_lft⟩ := _hFT.2
    obtain ⟨A2, e, he⟩ := hP_atlas
    have h := finite_type_atlas_lft_transfer (quotientStackOver G P) _hFT.1 A1 A2 hA1_lft
    rw [← he]
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance h
  have hP_qc : QuasiCompact P.hom := by
    obtain ⟨A1, hA1_qc, -⟩ := _hFT.2
    obtain ⟨R, e, hts, htb⟩ := hRep_πP A1.U A1.map
    let a_A1 := (A1.map.app ⟨op A1.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A1.U ⟶ A1.U)) from ⟨⟨𝟙 A1.U⟩⟩)
    let g_A1 : A1.U ⟶ S := SliceExtension.g a_A1
    let Q_A1 : QuotientStackObj G P (Over.mk g_A1) :=
      (SliceExtension.base_eq a_A1).symm ▸ a_A1.1.fiber
    have hπ_fin : IsFinite Q_A1.π.left :=
      (@hTorsor_smooth_finite _ _ Q_A1.act Q_A1.π Q_A1.isTorsor).2
    have hπ_qc : QuasiCompact Q_A1.π.left := inferInstance
    have hcomp_eq : Q_A1.eps.left ≫ P.hom = Q_A1.π.left ≫ (quotientStackOver G P).atlasStr A1 := by
      have h1 : Q_A1.eps.left ≫ P.hom = Q_A1.E.hom := Over.w Q_A1.eps
      have h2 : Q_A1.π.left ≫ g_A1 = Q_A1.E.hom := Over.w Q_A1.π
      exact h1.trans h2.symm
    have hcomp_qc : QuasiCompact (Q_A1.eps.left ≫ P.hom) := by
      rw [hcomp_eq]
      exact MorphismProperty.comp_mem @QuasiCompact _ _ hπ_qc hA1_qc
    obtain ⟨Rflip, hsp, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation πP A1.map R
    obtain ⟨R', hR'_surj⟩ := A1.isSurjective.2.2 P.left πP
    have hRflip_surj : HoldsViaSome (@Surjective.{u} : MorphismProperty Scheme.{u}) Rflip.toBase :=
      (representation_invariance (Or.inr (Or.inl rfl)) Rflip R').2 hR'_surj
    have hRflip_toBase : Rflip.toBase = eqToHom hsp ≫ R.toSource := by
      ext b x
      have heq : ∀ {F₁ F₂ : SchemePresheaf.{u}} (h : F₁ = F₂) (y : F₁.obj b),
          (eqToHom h).app b y = h ▸ y := by
        rintro F _ rfl y; rfl
      change Rflip.toBase.app b x = R.toSource.app b ((eqToHom hsp).app b x)
      rw [heq hsp x]
      exact (hswap b x).symm
    have heps_surj : Surjective Q_A1.eps.left := by
      let e' : Rflip.space ≅ yoneda.obj Q_A1.E.left := eqToIso hsp ≪≫ e
      have hts' : e'.inv ≫ Rflip.toBase = yoneda.map Q_A1.eps.left := by
        rw [hRflip_toBase]
        change e.inv ≫ eqToHom hsp.symm ≫ eqToHom hsp ≫ R.toSource = yoneda.map Q_A1.eps.left
        simpa [Category.assoc] using hts
      have h1 : HoldsViaSome (@Surjective.{u} : MorphismProperty Scheme.{u})
          (yoneda.map Q_A1.eps.left) := by
        rw [← hts']
        obtain ⟨π, hπ⟩ := hRflip_surj
        refine ⟨⟨π.U, π.a ≫ e'.hom, π.isEtaleAtlas.comp_iso e'⟩, ?_⟩
        simpa [Category.assoc] using hπ
      exact (scheme_agreement Q_A1.eps.left).2.1.1 h1
    rw [quasiCompact_iff] at hcomp_qc ⊢
    intro U hUopen hUcomp
    have hpre_eq : P.hom ⁻¹' U = Q_A1.eps.left '' ((Q_A1.eps.left ≫ P.hom) ⁻¹' U) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
        Set.image_preimage_eq _ heps_surj.surj]
    rw [hpre_eq]
    exact (hcomp_qc U hUopen hUcomp).image Q_A1.eps.left.continuous
  exact ⟨hP_lft, hP_qc⟩

/-- The pullback of a fibre-product object after composing both legs with `π` is isomorphic
to the fibre product of the separately pulled-back legs; the comparison is induced by the
naturality isomorphisms of `p₁'` and `p₂'`. -/
private lemma vcomp_twoFibreProduct_nat {F₁ F₂ G' : SchPseudofunctor.{u}}
    (p₁' p₂' : F₁.StrongTrans F₂) (π : F₂.StrongTrans G')
    {W₁ W₂ : Scheme.{u}} (f : W₂ ⟶ W₁)
    (c : CategoricalPullback ((p₂'.vcomp π).app ⟨op W₁⟩).toFunctor
      ((p₁'.vcomp π).app ⟨op W₁⟩).toFunctor) :
    Nonempty ((⟨(p₂'.app ⟨op W₂⟩).toFunctor.obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p₂'.vcomp π) (p₁'.vcomp π) f.op).obj c).fst,
        (p₁'.app ⟨op W₂⟩).toFunctor.obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p₂'.vcomp π) (p₁'.vcomp π) f.op).obj c).snd,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p₂'.vcomp π) (p₁'.vcomp π) f.op).obj c).iso⟩ :
        CategoricalPullback (π.app ⟨op W₂⟩).toFunctor (π.app ⟨op W₂⟩).toFunctor) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π π f.op).obj
        ⟨(p₂'.app ⟨op W₁⟩).toFunctor.obj c.fst, (p₁'.app ⟨op W₁⟩).toFunctor.obj c.snd, c.iso⟩) := by
  have hvcomp_inv : ∀ (f' : F₁.StrongTrans F₂) (g' : F₂.StrongTrans G')
      {c₁ c₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : c₁ ⟶ c₂) (x : F₁.obj c₁),
      ((f'.vcomp g').naturality u).inv.toNatTrans.app x =
        (g'.naturality u).inv.toNatTrans.app ((f'.app c₁).toFunctor.obj x) ≫
          (g'.app c₂).toFunctor.map ((f'.naturality u).inv.toNatTrans.app x) := by
    intro f' g' c₁ c₂ u x
    apply (cancel_mono (((f'.vcomp g').naturality u).hom.toNatTrans.app x)).1
    have h1 : ((f'.vcomp g').naturality u).inv.toNatTrans.app x ≫
        ((f'.vcomp g').naturality u).hom.toNatTrans.app x = 𝟙 _ :=
      (Cat.Hom.toNatIso ((f'.vcomp g').naturality u)).inv_hom_id_app x
    have hcp : ((f'.vcomp g').naturality u).hom.toNatTrans.app x =
        (g'.app c₂).toFunctor.map ((f'.naturality u).hom.toNatTrans.app x) ≫
          (g'.naturality u).hom.toNatTrans.app ((f'.app c₁).toFunctor.obj x) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app f' g' u x
    rw [h1, hcp]
    have hf : (f'.naturality u).inv.toNatTrans.app x ≫ (f'.naturality u).hom.toNatTrans.app x =
        𝟙 _ := (Cat.Hom.toNatIso (f'.naturality u)).inv_hom_id_app x
    have hg : (g'.naturality u).inv.toNatTrans.app ((f'.app c₁).toFunctor.obj x) ≫
        (g'.naturality u).hom.toNatTrans.app ((f'.app c₁).toFunctor.obj x) = 𝟙 _ :=
      (Cat.Hom.toNatIso (g'.naturality u)).inv_hom_id_app ((f'.app c₁).toFunctor.obj x)
    have hc1 : ((g'.naturality u).inv.toNatTrans.app ((f'.app c₁).toFunctor.obj x) ≫
          (g'.app c₂).toFunctor.map ((f'.naturality u).inv.toNatTrans.app x)) ≫
        (g'.app c₂).toFunctor.map ((f'.naturality u).hom.toNatTrans.app x) ≫
          (g'.naturality u).hom.toNatTrans.app ((f'.app c₁).toFunctor.obj x) =
        (g'.naturality u).inv.toNatTrans.app ((f'.app c₁).toFunctor.obj x) ≫
          (g'.app c₂).toFunctor.map ((f'.naturality u).inv.toNatTrans.app x ≫
            (f'.naturality u).hom.toNatTrans.app x) ≫
          (g'.naturality u).hom.toNatTrans.app ((f'.app c₁).toFunctor.obj x) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hc2 : ((g'.naturality u).inv.toNatTrans.app ((f'.app c₁).toFunctor.obj x) ≫
          (g'.app c₂).toFunctor.map ((f'.naturality u).inv.toNatTrans.app x)) ≫
        (g'.app c₂).toFunctor.map ((f'.naturality u).hom.toNatTrans.app x) ≫
          (g'.naturality u).hom.toNatTrans.app ((f'.app c₁).toFunctor.obj x) = 𝟙 _ := by
      rw [hc1, hf]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, hg]
    exact hc2.symm
  let i₂ := (Cat.Hom.toNatIso (p₂'.naturality f.op.toLoc)).app c.fst
  let i₁ := (Cat.Hom.toNatIso (p₁'.naturality f.op.toLoc)).app c.snd
  refine ⟨CategoricalPullback.mkIso i₂ i₁ ?_⟩
  have ha_hom : ((p₂'.vcomp π).naturality f.op.toLoc).hom.toNatTrans.app c.fst =
      (π.app ⟨op W₂⟩).toFunctor.map ((p₂'.naturality f.op.toLoc).hom.toNatTrans.app c.fst) ≫
        (π.naturality f.op.toLoc).hom.toNatTrans.app ((p₂'.app ⟨op W₁⟩).toFunctor.obj c.fst) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app p₂' π f.op.toLoc c.fst
  have hb_inv := hvcomp_inv p₁' π f.op.toLoc c.snd
  have hp₁_id : (p₁'.naturality f.op.toLoc).inv.toNatTrans.app c.snd ≫
      (p₁'.naturality f.op.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
    (Cat.Hom.toNatIso (p₁'.naturality f.op.toLoc)).inv_hom_id_app c.snd
  simp [TauCeti.Stack.twoFiberProduct.map, i₂, i₁, Cat.Hom.toNatIso]
  erw [ha_hom, hb_inv]
  have hfin : (((π.app ⟨op W₂⟩).toFunctor.map ((p₂'.naturality f.op.toLoc).hom.toNatTrans.app c.fst) ≫
        (π.naturality f.op.toLoc).hom.toNatTrans.app ((p₂'.app ⟨op W₁⟩).toFunctor.obj c.fst)) ≫
      (G'.map f.op.toLoc).toFunctor.map c.iso.hom ≫
        (π.naturality f.op.toLoc).inv.toNatTrans.app ((p₁'.app ⟨op W₁⟩).toFunctor.obj c.snd) ≫
          (π.app ⟨op W₂⟩).toFunctor.map ((p₁'.naturality f.op.toLoc).inv.toNatTrans.app c.snd)) ≫
      (π.app ⟨op W₂⟩).toFunctor.map ((p₁'.naturality f.op.toLoc).hom.toNatTrans.app c.snd) =
      (π.app ⟨op W₂⟩).toFunctor.map ((p₂'.naturality f.op.toLoc).hom.toNatTrans.app c.fst) ≫
        (π.naturality f.op.toLoc).hom.toNatTrans.app ((p₂'.app ⟨op W₁⟩).toFunctor.obj c.fst) ≫
          (G'.map f.op.toLoc).toFunctor.map c.iso.hom ≫
            (π.naturality f.op.toLoc).inv.toNatTrans.app ((p₁'.app ⟨op W₁⟩).toFunctor.obj c.snd) := by
    simp only [Category.assoc]
    have htail : ((π.naturality f.op.toLoc).inv.toNatTrans.app ((p₁'.app ⟨op W₁⟩).toFunctor.obj c.snd) ≫
        (π.app ⟨op W₂⟩).toFunctor.map ((p₁'.naturality f.op.toLoc).inv.toNatTrans.app c.snd)) ≫
        (π.app ⟨op W₂⟩).toFunctor.map ((p₁'.naturality f.op.toLoc).hom.toNatTrans.app c.snd) =
        (π.naturality f.op.toLoc).inv.toNatTrans.app ((p₁'.app ⟨op W₁⟩).toFunctor.obj c.snd) := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hp₁_id]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg _ (congrArg _ (congrArg _ htail))
  exact hfin.symm

private lemma isomSpace_iso_of_rep {X : SchPseudofunctor.{u}} {P₀ PP E : Scheme.{u}}
    (p₁ p₂ : PP ⟶ P₀) (hpb : ∀ {Z : Scheme.{u}} (x y : Z ⟶ PP), x ≫ p₁ = y ≫ p₁ → x ≫ p₂ = y ≫ p₂ → x = y)
    (f : E ⟶ PP)
    (πP : (schemeStack P₀).toSchPseudofunctor.StrongTrans X)
    (R₀ : SpaceRep πP πP) (e₀ : R₀.space ≅ yoneda.obj E)
    (hts₀ : e₀.inv ≫ R₀.toSource = yoneda.map (f ≫ p₂))
    (htb₀ : e₀.inv ≫ R₀.toBase = yoneda.map (f ≫ p₁))
    (R : SpaceRep
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)).vcomp πP)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).vcomp πP)) :
    ∃ eIso : yoneda.obj E ≅ R.isomSpace, eIso.hom ≫ R.isomToBase = yoneda.map f := by
  classical
  let φ₁ : (schemeStack PP).toSchPseudofunctor.StrongTrans
      (schemeStack P₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
  let φ₂ : (schemeStack PP).toSchPseudofunctor.StrongTrans
      (schemeStack P₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)
  let a : (schemeStack PP).toSchPseudofunctor.StrongTrans X := φ₂.vcomp πP
  let b : (schemeStack PP).toSchPseudofunctor.StrongTrans X := φ₁.vcomp πP
  have hSub : ∀ (F : SchemePresheaf.{u}) (c : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨c⟩) (g₁ g₂ : x ⟶ y), g₁ = g₂ := by
    intro F c x y g₁ g₂; cases g₁; cases g₂; congr
  let mkIsoF {F : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨c⟩}
      (h : pt F x = pt F y) : x ≅ y :=
    ⟨homOfEq F h, homOfEq F h.symm, hSub _ _ _ _ _ _, hSub _ _ _ _ _ _⟩
  let toP (W : Scheme.{u}) :
      CategoricalPullback (a.app ⟨op W⟩).toFunctor (b.app ⟨op W⟩).toFunctor ⥤
        CategoricalPullback (πP.app ⟨op W⟩).toFunctor (πP.app ⟨op W⟩).toFunctor :=
    { obj := fun c =>
        ⟨(φ₂.app ⟨op W⟩).toFunctor.obj c.fst, (φ₁.app ⟨op W⟩).toFunctor.obj c.snd, c.iso⟩
      map := fun m =>
        ⟨(φ₂.app ⟨op W⟩).toFunctor.map m.fst, (φ₁.app ⟨op W⟩).toFunctor.map m.snd, m.w⟩
      map_id := fun _ => by ext <;> exact hSub _ _ _ _ _ _
      map_comp := fun _ _ => by ext <;> exact hSub _ _ _ _ _ _ }
  have htoP_nat : ∀ {W₁ W₂ : Scheme.{u}} (u : W₂ ⟶ W₁)
      (c : CategoricalPullback (a.app ⟨op W₁⟩).toFunctor (b.app ⟨op W₁⟩).toFunctor),
      Nonempty ((toP W₂).obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u.op).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP πP u.op).obj ((toP W₁).obj c)) :=
    fun u c => vcomp_twoFibreProduct_nat φ₁ φ₂ πP u c
  let ofP (W : Scheme.{u})
      (c₀ : CategoricalPullback (πP.app ⟨op W⟩).toFunctor (πP.app ⟨op W⟩).toFunctor)
      (t : W ⟶ PP)
      (ht₁ : t ≫ p₁ = pt (yoneda.obj P₀) c₀.snd)
      (ht₂ : t ≫ p₂ = pt (yoneda.obj P₀) c₀.fst) :
      CategoricalPullback (a.app ⟨op W⟩).toFunctor (b.app ⟨op W⟩).toFunctor :=
    let x : (schemeStack PP).toSchPseudofunctor.obj ⟨op W⟩ :=
      show ULift.{u + 1} (Discrete (W ⟶ PP)) from ⟨⟨t⟩⟩
    let j₂ : (φ₂.app ⟨op W⟩).toFunctor.obj x ≅ c₀.fst := mkIsoF (F := yoneda.obj P₀) ht₂
    let j₁ : c₀.snd ≅ (φ₁.app ⟨op W⟩).toFunctor.obj x := mkIsoF (F := yoneda.obj P₀) ht₁.symm
    ⟨x, x, (πP.app ⟨op W⟩).toFunctor.mapIso j₂ ≪≫ c₀.iso ≪≫ (πP.app ⟨op W⟩).toFunctor.mapIso j₁⟩
  have htoP_ofP : ∀ (W : Scheme.{u})
      (c₀ : CategoricalPullback (πP.app ⟨op W⟩).toFunctor (πP.app ⟨op W⟩).toFunctor)
      (t : W ⟶ PP) (ht₁ : t ≫ p₁ = pt (yoneda.obj P₀) c₀.snd)
      (ht₂ : t ≫ p₂ = pt (yoneda.obj P₀) c₀.fst),
      Nonempty ((toP W).obj (ofP W c₀ t ht₁ ht₂) ≅ c₀) := by
    intro W c₀ t ht₁ ht₂
    let x : (schemeStack PP).toSchPseudofunctor.obj ⟨op W⟩ :=
      show ULift.{u + 1} (Discrete (W ⟶ PP)) from ⟨⟨t⟩⟩
    let j₂ : (φ₂.app ⟨op W⟩).toFunctor.obj x ≅ c₀.fst := mkIsoF (F := yoneda.obj P₀) ht₂
    let j₁ : (φ₁.app ⟨op W⟩).toFunctor.obj x ≅ c₀.snd := mkIsoF (F := yoneda.obj P₀) ht₁
    refine ⟨CategoricalPullback.mkIso j₂ j₁ ?_⟩
    change (πP.app ⟨op W⟩).toFunctor.map j₂.hom ≫ c₀.iso.hom =
      ((πP.app ⟨op W⟩).toFunctor.mapIso j₂ ≪≫ c₀.iso ≪≫ (πP.app ⟨op W⟩).toFunctor.mapIso j₁.symm).hom ≫
        (πP.app ⟨op W⟩).toFunctor.map j₁.hom
    simp [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have htoP_reflects_iso : ∀ (W : Scheme.{u})
      (c₁ c₂ : CategoricalPullback (a.app ⟨op W⟩).toFunctor (b.app ⟨op W⟩).toFunctor),
      pt (yoneda.obj PP) c₁.fst = pt (yoneda.obj PP) c₁.snd →
      pt (yoneda.obj PP) c₂.fst = pt (yoneda.obj PP) c₂.snd →
      Nonempty ((toP W).obj c₁ ≅ (toP W).obj c₂) → Nonempty (c₁ ≅ c₂) := by
    rintro W c₁ c₂ h₁ h₂ ⟨i⟩
    have hf : pt (yoneda.obj PP) c₁.fst ≫ p₂ = pt (yoneda.obj PP) c₂.fst ≫ p₂ :=
      hom_eq (yoneda.obj P₀) i.hom.fst
    have hs : pt (yoneda.obj PP) c₁.snd ≫ p₁ = pt (yoneda.obj PP) c₂.snd ≫ p₁ :=
      hom_eq (yoneda.obj P₀) i.hom.snd
    have ht : pt (yoneda.obj PP) c₁.snd = pt (yoneda.obj PP) c₂.snd :=
      hpb _ _ hs (by rw [← h₁, ← h₂]; exact hf)
    have ht' : pt (yoneda.obj PP) c₁.fst = pt (yoneda.obj PP) c₂.fst := by
      rw [h₁, h₂]; exact ht
    let k₁ : c₁.fst ≅ c₂.fst := mkIsoF (F := yoneda.obj PP) ht'
    let k₂ : c₁.snd ≅ c₂.snd := mkIsoF (F := yoneda.obj PP) ht
    refine ⟨CategoricalPullback.mkIso k₁ k₂ ?_⟩
    have h1 : (a.app ⟨op W⟩).toFunctor.map k₁.hom = (πP.app ⟨op W⟩).toFunctor.map i.hom.fst :=
      congrArg (πP.app ⟨op W⟩).toFunctor.map (hSub _ _ _ _ _ _)
    have h2 : (b.app ⟨op W⟩).toFunctor.map k₂.hom = (πP.app ⟨op W⟩).toFunctor.map i.hom.snd :=
      congrArg (πP.app ⟨op W⟩).toFunctor.map (hSub _ _ _ _ _ _)
    rw [h1, h2]
    exact i.hom.w
  have hR_inv : ∀ (W : Scheme.{u}), (R.equiv (op W)).IsEquivalence := fun W => R.isEquivalence (op W)
  have hR₀_inv : ∀ (W : Scheme.{u}), (R₀.equiv (op W)).IsEquivalence := fun W => R₀.isEquivalence (op W)
  have hcOfW₁ : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      (w ≫ f) ≫ p₁ = pt (yoneda.obj P₀)
        ((R₀.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R₀.space.obj (op W))) from
          ⟨⟨e₀.inv.app (op W) w⟩⟩)).snd := by
    intro W w
    have := congrArg (fun (m : yoneda.obj E ⟶ yoneda.obj P₀) => m.app (op W) w) htb₀
    change (w ≫ f) ≫ p₁ = (e₀.inv ≫ R₀.toBase).app (op W) w
    rw [this]
    exact Category.assoc w f p₁
  have hcOfW₂ : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      (w ≫ f) ≫ p₂ = pt (yoneda.obj P₀)
        ((R₀.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R₀.space.obj (op W))) from
          ⟨⟨e₀.inv.app (op W) w⟩⟩)).fst := by
    intro W w
    have := congrArg (fun (m : yoneda.obj E ⟶ yoneda.obj P₀) => m.app (op W) w) hts₀
    change (w ≫ f) ≫ p₂ = (e₀.inv ≫ R₀.toSource).app (op W) w
    rw [this]
    exact Category.assoc w f p₂
  let cOfW (W : Scheme.{u}) (w : W ⟶ E) :
      CategoricalPullback (a.app ⟨op W⟩).toFunctor (b.app ⟨op W⟩).toFunctor :=
    ofP W ((R₀.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R₀.space.obj (op W))) from
      ⟨⟨e₀.inv.app (op W) w⟩⟩)) (w ≫ f) (hcOfW₁ W w) (hcOfW₂ W w)
  have htoP_cOfW : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      Nonempty ((toP W).obj (cOfW W w) ≅
        (R₀.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R₀.space.obj (op W))) from
          ⟨⟨e₀.inv.app (op W) w⟩⟩)) :=
    fun W w => htoP_ofP W _ (w ≫ f) (hcOfW₁ W w) (hcOfW₂ W w)
  let φ₀App (W : Scheme.{u}) (w : W ⟶ E) : R.space.obj (op W) :=
    have := hR_inv W
    pt R.space ((R.equiv (op W)).inv.obj (cOfW W w))
  have hφ₀_equiv : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      Nonempty ((R.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op W))) from
        ⟨⟨φ₀App W w⟩⟩) ≅ cOfW W w) := by
    intro W w
    have := hR_inv W
    exact ⟨(R.equiv (op W)).asEquivalence.counitIso.app (cOfW W w)⟩
  have hφ₀_src : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      R.toSource.app (op W) (φ₀App W w) = w ≫ f := by
    intro W w
    obtain ⟨i⟩ := hφ₀_equiv W w
    exact hom_eq (yoneda.obj PP) i.hom.fst
  have hφ₀_base : ∀ (W : Scheme.{u}) (w : W ⟶ E),
      R.toBase.app (op W) (φ₀App W w) = w ≫ f := by
    intro W w
    obtain ⟨i⟩ := hφ₀_equiv W w
    exact hom_eq (yoneda.obj PP) i.hom.snd
  let φ₀ : yoneda.obj E ⟶ R.space :=
    { app := fun W => TypeCat.ofHom (φ₀App W.unop)
      naturality := by
        intro W₁ W₂ u
        ext w
        change φ₀App W₂.unop (u.unop ≫ w) = R.space.map u (φ₀App W₁.unop w)
        have := hR_inv W₂.unop
        let xL : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W₂⟩ := ⟨⟨φ₀App W₂.unop (u.unop ≫ w)⟩⟩
        let xR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W₂⟩ := ⟨⟨R.space.map u (φ₀App W₁.unop w)⟩⟩
        obtain ⟨iL⟩ := hφ₀_equiv W₂.unop (u.unop ≫ w)
        obtain ⟨i1⟩ := hφ₀_equiv W₁.unop w
        let iR : (R.equiv W₂).obj xR ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj (cOfW W₁.unop w) :=
          ((R.naturality u).app (show ULift.{u + 1} (Discrete (R.space.obj W₁)) from
            ⟨⟨φ₀App W₁.unop w⟩⟩)) ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).mapIso i1
        have hL_eq : pt (yoneda.obj PP) ((R.equiv W₂).obj xL).fst =
            pt (yoneda.obj PP) ((R.equiv W₂).obj xL).snd := by
          change R.toSource.app W₂ (φ₀App W₂.unop (u.unop ≫ w)) =
            R.toBase.app W₂ (φ₀App W₂.unop (u.unop ≫ w))
          rw [hφ₀_src, hφ₀_base]
        have hR_eq : pt (yoneda.obj PP) ((R.equiv W₂).obj xR).fst =
            pt (yoneda.obj PP) ((R.equiv W₂).obj xR).snd := by
          have hs : R.toSource.app W₂ (R.space.map u (φ₀App W₁.unop w)) =
              u.unop ≫ R.toSource.app W₁ (φ₀App W₁.unop w) :=
            congrArg (fun (k : R.space.obj W₁ ⟶ (yoneda.obj PP).obj W₂) => k (φ₀App W₁.unop w))
              (R.toSource.naturality u)
          have hb : R.toBase.app W₂ (R.space.map u (φ₀App W₁.unop w)) =
              u.unop ≫ R.toBase.app W₁ (φ₀App W₁.unop w) :=
            congrArg (fun (k : R.space.obj W₁ ⟶ (yoneda.obj PP).obj W₂) => k (φ₀App W₁.unop w))
              (R.toBase.naturality u)
          change R.toSource.app W₂ (R.space.map u (φ₀App W₁.unop w)) =
            R.toBase.app W₂ (R.space.map u (φ₀App W₁.unop w))
          rw [hs, hb, hφ₀_src, hφ₀_base]
        obtain ⟨jL⟩ := htoP_cOfW W₂.unop (u.unop ≫ w)
        obtain ⟨jR⟩ := htoP_cOfW W₁.unop w
        obtain ⟨jNat⟩ := htoP_nat u.unop (cOfW W₁.unop w)
        have he₀_nat : e₀.inv.app W₂ (u.unop ≫ w) = R₀.space.map u (e₀.inv.app W₁ w) :=
          congrArg (fun (k : (yoneda.obj E).obj W₁ ⟶ R₀.space.obj W₂) => k w)
            (e₀.inv.naturality u)
        let z1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W₂⟩ := ⟨⟨e₀.inv.app W₂ (u.unop ≫ w)⟩⟩
        let z2 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W₂⟩ :=
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).map u.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (R₀.space.obj W₁)) from ⟨⟨e₀.inv.app W₁ w⟩⟩)
        let n₀ : (R₀.equiv W₂).obj z1 ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP πP u).obj ((R₀.equiv W₁).obj
              (show ULift.{u + 1} (Discrete (R₀.space.obj W₁)) from ⟨⟨e₀.inv.app W₁ w⟩⟩)) :=
          (R₀.equiv W₂).mapIso (mkIsoF (F := R₀.space) (x := z1) (y := z2) he₀_nat) ≪≫
          (R₀.naturality u).app (show ULift.{u + 1} (Discrete (R₀.space.obj W₁)) from
            ⟨⟨e₀.inv.app W₁ w⟩⟩)
        let jTotal : (toP W₂.unop).obj ((R.equiv W₂).obj xL) ≅
            (toP W₂.unop).obj ((R.equiv W₂).obj xR) :=
          (toP W₂.unop).mapIso iL ≪≫ jL ≪≫ n₀ ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP πP u).mapIso jR.symm ≪≫ jNat.symm ≪≫
            (toP W₂.unop).mapIso iR.symm
        obtain ⟨iTotal⟩ := htoP_reflects_iso W₂.unop _ _ hL_eq hR_eq ⟨jTotal⟩
        have isoX : xL ≅ xR :=
          (R.equiv W₂).asEquivalence.unitIso.app xL ≪≫
          (R.equiv W₂).inv.mapIso iTotal ≪≫
          ((R.equiv W₂).asEquivalence.unitIso.app xR).symm
        exact hom_eq R.space isoX.hom }
  have hφ₀_cond : φ₀ ≫ R.toSource = φ₀ ≫ R.toBase := by
    ext W w
    change R.toSource.app W (φ₀App W.unop w) = R.toBase.app W (φ₀App W.unop w)
    rw [hφ₀_src, hφ₀_base]
  let φ : yoneda.obj E ⟶ R.isomSpace := equalizer.lift φ₀ hφ₀_cond
  have hφ_base : φ ≫ R.isomToBase = yoneda.map f := by
    change φ ≫ equalizer.ι R.toSource R.toBase ≫ R.toBase = yoneda.map f
    erw [← Category.assoc, equalizer.lift_ι]
    ext W w
    exact hφ₀_base W.unop w
  let ψApp (W : Scheme.{u}) (r : R.isomSpace.obj (op W)) : W ⟶ E :=
    have := hR₀_inv W
    let r₀ : R.space.obj (op W) := (equalizer.ι R.toSource R.toBase).app (op W) r
    let c := (R.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op W))) from ⟨⟨r₀⟩⟩)
    e₀.hom.app (op W) (pt R₀.space ((R₀.equiv (op W)).inv.obj ((toP W).obj c)))
  have hψ_equiv : ∀ (W : Scheme.{u}) (r : R.isomSpace.obj (op W)),
      Nonempty ((R₀.equiv (op W)).obj
        (show ULift.{u + 1} (Discrete (R₀.space.obj (op W))) from ⟨⟨e₀.inv.app (op W) (ψApp W r)⟩⟩) ≅
        (toP W).obj ((R.equiv (op W)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op W))) from
            ⟨⟨(equalizer.ι R.toSource R.toBase).app (op W) r⟩⟩))) := by
    intro W r
    have := hR₀_inv W
    let r₀ : R.space.obj (op W) := (equalizer.ι R.toSource R.toBase).app (op W) r
    let c := (R.equiv (op W)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op W))) from ⟨⟨r₀⟩⟩)
    have he : e₀.inv.app (op W) (ψApp W r) = pt R₀.space ((R₀.equiv (op W)).inv.obj ((toP W).obj c)) :=
      congrArg (fun (k : R₀.space.obj (op W) ⟶ R₀.space.obj (op W)) =>
        k (pt R₀.space ((R₀.equiv (op W)).inv.obj ((toP W).obj c))))
        (congrArg (fun m => m.app (op W)) e₀.hom_inv_id)
    let z1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨op W⟩ := ⟨⟨e₀.inv.app (op W) (ψApp W r)⟩⟩
    let z2 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨op W⟩ := (R₀.equiv (op W)).inv.obj ((toP W).obj c)
    exact ⟨(R₀.equiv (op W)).mapIso (mkIsoF (F := R₀.space) (x := z1) (y := z2) he) ≪≫
      (R₀.equiv (op W)).asEquivalence.counitIso.app ((toP W).obj c)⟩
  let ψ : R.isomSpace ⟶ yoneda.obj E :=
    { app := fun W => TypeCat.ofHom (ψApp W.unop)
      naturality := by
        intro W₁ W₂ u
        ext r
        change ψApp W₂.unop (R.isomSpace.map u r) = u.unop ≫ ψApp W₁.unop r
        have hinj : Function.Injective (e₀.inv.app W₂) := by
          intro x y hxy
          have h1 := congrArg (e₀.hom.app W₂) hxy
          have hid : ∀ z, e₀.hom.app W₂ (e₀.inv.app W₂ z) = z := fun z =>
            congrArg (fun (k : (yoneda.obj E).obj W₂ ⟶ _) => k z)
              (congrArg (fun m => m.app W₂) e₀.inv_hom_id)
          simpa [hid] using h1
        apply hinj
        have he₀_nat : e₀.inv.app W₂ (u.unop ≫ ψApp W₁.unop r) =
            R₀.space.map u (e₀.inv.app W₁ (ψApp W₁.unop r)) :=
          congrArg (fun (k : (yoneda.obj E).obj W₁ ⟶ R₀.space.obj W₂) =>
            k (ψApp W₁.unop r)) (e₀.inv.naturality u)
        rw [he₀_nat]
        have := hR₀_inv W₂.unop
        let yL : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W₂⟩ :=
          ⟨⟨e₀.inv.app W₂ (ψApp W₂.unop (R.isomSpace.map u r))⟩⟩
        let yR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W₂⟩ :=
          ⟨⟨R₀.space.map u (e₀.inv.app W₁ (ψApp W₁.unop r))⟩⟩
        obtain ⟨iL⟩ := hψ_equiv W₂.unop (R.isomSpace.map u r)
        obtain ⟨i1⟩ := hψ_equiv W₁.unop r
        have hι_nat : (equalizer.ι R.toSource R.toBase).app W₂ (R.isomSpace.map u r) =
            R.space.map u ((equalizer.ι R.toSource R.toBase).app W₁ r) :=
          congrArg (fun (k : R.isomSpace.obj W₁ ⟶ R.space.obj W₂) => k r)
            ((equalizer.ι R.toSource R.toBase).naturality u)
        let r₁ : R.space.obj W₁ := (equalizer.ι R.toSource R.toBase).app W₁ r
        let c₁ := (R.equiv W₁).obj (show ULift.{u + 1} (Discrete (R.space.obj W₁)) from ⟨⟨r₁⟩⟩)
        let w1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W₂⟩ :=
          ⟨⟨(equalizer.ι R.toSource R.toBase).app W₂ (R.isomSpace.map u r)⟩⟩
        let w2 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W₂⟩ :=
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (R.space.obj W₁)) from ⟨⟨r₁⟩⟩)
        let nR : (R.equiv W₂).obj w1 ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj c₁ :=
          (R.equiv W₂).mapIso (mkIsoF (F := R.space) (x := w1) (y := w2) hι_nat) ≪≫
          (R.naturality u).app (show ULift.{u + 1} (Discrete (R.space.obj W₁)) from ⟨⟨r₁⟩⟩)
        obtain ⟨jNat⟩ := htoP_nat u.unop c₁
        let iR : (R₀.equiv W₂).obj yR ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP πP u).obj ((toP W₁.unop).obj c₁) :=
          ((R₀.naturality u).app (show ULift.{u + 1} (Discrete (R₀.space.obj W₁)) from
            ⟨⟨e₀.inv.app W₁ (ψApp W₁.unop r)⟩⟩)) ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} πP πP u).mapIso i1
        let jTotal : (R₀.equiv W₂).obj yL ≅ (R₀.equiv W₂).obj yR :=
          iL ≪≫ (toP W₂.unop).mapIso nR ≪≫ jNat ≪≫ iR.symm
        have isoY : yL ≅ yR :=
          (R₀.equiv W₂).asEquivalence.unitIso.app yL ≪≫
          (R₀.equiv W₂).inv.mapIso jTotal ≪≫
          ((R₀.equiv W₂).asEquivalence.unitIso.app yR).symm
        exact hom_eq R₀.space isoY.hom }
  have hφψ : φ ≫ ψ = 𝟙 (yoneda.obj E) := by
    ext W w
    change ψApp W.unop (φ.app W w) = w
    have hinj : Function.Injective (e₀.inv.app W) := by
      intro x y hxy
      have h1 := congrArg (e₀.hom.app W) hxy
      have hid : ∀ z, e₀.hom.app W (e₀.inv.app W z) = z := fun z =>
        congrArg (fun (k : (yoneda.obj E).obj W ⟶ _) => k z)
          (congrArg (fun m => m.app W) e₀.inv_hom_id)
      simpa [hid] using h1
    apply hinj
    have := hR₀_inv W.unop
    let yL : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W⟩ := ⟨⟨e₀.inv.app W (ψApp W.unop (φ.app W w))⟩⟩
    let yR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space).obj ⟨W⟩ := ⟨⟨e₀.inv.app W w⟩⟩
    obtain ⟨iL⟩ := hψ_equiv W.unop (φ.app W w)
    have hι : (equalizer.ι R.toSource R.toBase).app W (φ.app W w) = φ₀App W.unop w :=
      congrArg (fun (m : yoneda.obj E ⟶ R.space) => m.app W w) (equalizer.lift_ι φ₀ hφ₀_cond)
    obtain ⟨iφ⟩ := hφ₀_equiv W.unop w
    obtain ⟨jP⟩ := htoP_cOfW W.unop w
    let w1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W⟩ :=
      ⟨⟨(equalizer.ι R.toSource R.toBase).app W (φ.app W w)⟩⟩
    let w2 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W⟩ := ⟨⟨φ₀App W.unop w⟩⟩
    let jTotal : (R₀.equiv W).obj yL ≅ (R₀.equiv W).obj yR :=
      iL ≪≫ (toP W.unop).mapIso ((R.equiv W).mapIso (mkIsoF (F := R.space) (x := w1) (y := w2) hι) ≪≫ iφ) ≪≫ jP
    have isoY : yL ≅ yR :=
      (R₀.equiv W).asEquivalence.unitIso.app yL ≪≫
      (R₀.equiv W).inv.mapIso jTotal ≪≫
      ((R₀.equiv W).asEquivalence.unitIso.app yR).symm
    exact hom_eq R₀.space isoY.hom
  have hψφ : ψ ≫ φ = 𝟙 R.isomSpace := by
    apply equalizer.hom_ext
    erw [Category.assoc, equalizer.lift_ι, Category.id_comp]
    ext W r
    change φ₀App W.unop (ψApp W.unop r) = (equalizer.ι R.toSource R.toBase).app W r
    have := hR_inv W.unop
    let r₀ : R.space.obj W := (equalizer.ι R.toSource R.toBase).app W r
    let xL : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W⟩ := ⟨⟨φ₀App W.unop (ψApp W.unop r)⟩⟩
    let xR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨W⟩ := ⟨⟨r₀⟩⟩
    have hL_eq : pt (yoneda.obj PP) ((R.equiv W).obj xL).fst =
        pt (yoneda.obj PP) ((R.equiv W).obj xL).snd := by
      change R.toSource.app W (φ₀App W.unop (ψApp W.unop r)) =
        R.toBase.app W (φ₀App W.unop (ψApp W.unop r))
      rw [hφ₀_src, hφ₀_base]
    have hR_eq : pt (yoneda.obj PP) ((R.equiv W).obj xR).fst =
        pt (yoneda.obj PP) ((R.equiv W).obj xR).snd :=
      congrArg (fun (m : R.isomSpace ⟶ yoneda.obj PP) => m.app W r)
        (equalizer.condition R.toSource R.toBase)
    obtain ⟨iφ⟩ := hφ₀_equiv W.unop (ψApp W.unop r)
    obtain ⟨jP⟩ := htoP_cOfW W.unop (ψApp W.unop r)
    obtain ⟨iψ⟩ := hψ_equiv W.unop r
    let jTotal : (toP W.unop).obj ((R.equiv W).obj xL) ≅ (toP W.unop).obj ((R.equiv W).obj xR) :=
      (toP W.unop).mapIso iφ ≪≫ jP ≪≫ iψ
    obtain ⟨iTotal⟩ := htoP_reflects_iso W.unop _ _ hL_eq hR_eq ⟨jTotal⟩
    have isoX : xL ≅ xR :=
      (R.equiv W).asEquivalence.unitIso.app xL ≪≫
      (R.equiv W).inv.mapIso iTotal ≪≫
      ((R.equiv W).asEquivalence.unitIso.app xR).symm
    exact hom_eq R.space isoX.hom
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ_base⟩

private lemma quotient_act_isProper {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [IsFinite G.hom] [ModObj G P]
    (_hSep : dmFiniteTypeProperStacks.IsSeparatedStack (quotientStackOver G P)) :
    IsProper (fppfTorsorMap (G := G) (toUnit P)
      (by simp only [comp_toUnit, selfLeftAction_actionObj])) ∧ IsSeparated P.hom := by
  classical
  obtain ⟨πP, hπP_str, -, R₀, e₀, hts₀, htb₀⟩ := quotient_point_rep G P
  let πS : P ⟶ Over.mk (𝟙 S) := ⟨P.hom, 𝟙 P.right, by simp⟩
  let torsorProj : (G ⊗ P).left ⟶ pullback πS.left πS.left :=
    fppfTorsorMap πS
      (by
        apply Over.OverMorphism.ext
        change (γ[G, P]).left ≫ P.hom = (snd G P).left ≫ P.hom
        rw [Over.w (γ[G, P]), Over.w (snd G P)]
        rfl)
  change IsProper torsorProj ∧ IsSeparated P.hom
  let actProj : (G ⊗ P).left ⟶ pullback πS.left πS.left :=
    pullback.lift (snd G P).left (γ[G, P]).left
      (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl)
  have hSym_fst : (pullbackSymmetry πS.left πS.left).hom ≫
      pullback.fst πS.left πS.left = pullback.snd πS.left πS.left := by
    exact pullbackSymmetry_hom_comp_fst (f := P.hom) (g := P.hom)
  have hSym_snd : (pullbackSymmetry πS.left πS.left).hom ≫
      pullback.snd πS.left πS.left = pullback.fst πS.left πS.left := by
    exact pullbackSymmetry_hom_comp_snd (f := P.hom) (g := P.hom)
  have hActProj_eq :
      torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom = actProj := by
    apply pullback.hom_ext
    · calc
        (torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom) ≫ pullback.fst πS.left πS.left =
            torsorProj ≫ ((pullbackSymmetry πS.left πS.left).hom ≫ pullback.fst πS.left πS.left) :=
          Category.assoc _ _ _
        _ = torsorProj ≫ pullback.snd πS.left πS.left := by rw [hSym_fst]
        _ = actProj ≫ pullback.fst πS.left πS.left := by
          simp [torsorProj, actProj, fppfTorsorMap]
    · calc
        (torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom) ≫ pullback.snd πS.left πS.left =
            torsorProj ≫ ((pullbackSymmetry πS.left πS.left).hom ≫ pullback.snd πS.left πS.left) :=
          Category.assoc _ _ _
        _ = torsorProj ≫ pullback.fst πS.left πS.left := by rw [hSym_snd]
        _ = actProj ≫ pullback.snd πS.left πS.left := by
          simp [torsorProj, actProj, fppfTorsorMap]
  let PP : Scheme.{u} := pullback P.hom P.hom
  let p₁ : PP ⟶ P.left := pullback.fst P.hom P.hom
  let p₂ : PP ⟶ P.left := pullback.snd P.hom P.hom
  let a : StackInGroupoids.Hom (schemeStack PP) (quotientStackOver G P).X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)).vcomp πP
  let b : StackInGroupoids.Hom (schemeStack PP) (quotientStackOver G P).X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).vcomp πP
  have hstr_eq : (quotientStackOver G P).str ((a.app ⟨op PP⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (PP ⟶ PP)) from ⟨⟨𝟙 PP⟩⟩)) =
      (quotientStackOver G P).str ((b.app ⟨op PP⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (PP ⟶ PP)) from ⟨⟨𝟙 PP⟩⟩)) := by
    have ha : (quotientStackOver G P).str ((a.app ⟨op PP⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (PP ⟶ PP)) from ⟨⟨𝟙 PP⟩⟩)) = (𝟙 PP ≫ p₂) ≫ P.hom :=
      hπP_str PP (𝟙 PP ≫ p₂)
    have hb : (quotientStackOver G P).str ((b.app ⟨op PP⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (PP ⟶ PP)) from ⟨⟨𝟙 PP⟩⟩)) = (𝟙 PP ≫ p₁) ≫ P.hom :=
      hπP_str PP (𝟙 PP ≫ p₁)
    rw [ha, hb, Category.id_comp, Category.id_comp]
    exact pullback.condition.symm
  obtain ⟨R, -⟩ := (_hSep.1.diagonal PP a).2.2 PP b
  have hPropR : IsProperHom R.isomToBase := _hSep.2 PP a b hstr_eq R
  have hts₀' : e₀.inv ≫ R₀.toSource = yoneda.map (actProj ≫ p₂) := by
    rw [hts₀]; exact congrArg yoneda.map (pullback.lift_snd _ _ _).symm
  have htb₀' : e₀.inv ≫ R₀.toBase = yoneda.map (actProj ≫ p₁) := by
    rw [htb₀]; exact congrArg yoneda.map (pullback.lift_fst _ _ _).symm
  obtain ⟨eIso, hφ_base⟩ := isomSpace_iso_of_rep p₁ p₂
    (fun _ _ h1 h2 => pullback.hom_ext h1 h2) actProj πP R₀ e₀ hts₀' htb₀' R
  have hPropActHom : IsProperHom (yoneda.map actProj) := by
    have he : eIso.hom ≫ R.isomToBase = yoneda.map actProj := hφ_base
    have hsep : IsSeparatedHom (yoneda.map actProj) := by
      unfold IsSeparatedHom
      let pbIso : pullback (yoneda.map actProj) (yoneda.map actProj) ≅
          pullback R.isomToBase R.isomToBase := asIso
        (pullback.map (yoneda.map actProj) (yoneda.map actProj) R.isomToBase R.isomToBase
          eIso.hom eIso.hom (𝟙 _) (by simpa using he.symm) (by simpa using he.symm))
      have hdiag : eIso.hom ≫ pullback.diagonal R.isomToBase =
          pullback.diagonal (yoneda.map actProj) ≫ pbIso.hom := by
        apply pullback.hom_ext <;> simp [pbIso, pullback.map]
      have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
        MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
      exact (MorphismProperty.arrow_mk_iso_iff
        (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk eIso pbIso hdiag)).2
        hPropR.1
    have hPointsComp : ∀ {F₁ F₂ F₃ : SchemePresheaf.{u}} (f₁ : F₁ ⟶ F₂) (f₂ : F₂ ⟶ F₃)
        (x : Points F₁), Points.map f₂ (Points.map f₁ x) = Points.map (f₁ ≫ f₂) x := by
      intro F₁ F₂ F₃ f₁ f₂ x
      exact Points.ind (fun ⟨_, _, _⟩ => by simp [Points.map_mk]) x
    let hPointsHomeo : ∀ {F₁ F₂ : SchemePresheaf.{u}} (iso : F₁ ≅ F₂),
        Points F₁ ≃ₜ Points F₂ := fun iso =>
      { toFun := Points.map iso.hom
        invFun := Points.map iso.inv
        left_inv := fun x => Points.ind (fun ⟨_, _, _⟩ => by
          simp [Points.map_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iso.hom_inv_id]) x
        right_inv := fun x => Points.ind (fun ⟨_, _, _⟩ => by
          simp [Points.map_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iso.inv_hom_id]) x
        continuous_toFun := by
          refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
          rw [continuous_coinduced_dom]
          have h : (Points.map iso.hom ∘ fun y => Points.map u (schemePoint U y)) =
              fun y => Points.map (u ≫ iso.hom) (schemePoint U y) :=
            funext fun y => hPointsComp u iso.hom (schemePoint U y)
          rw [h]
          exact continuous_iSup_rng (i := U)
            (continuous_iSup_rng (i := u ≫ iso.hom) continuous_coinduced_rng)
        continuous_invFun := by
          refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
          rw [continuous_coinduced_dom]
          have h : (Points.map iso.inv ∘ fun y => Points.map u (schemePoint U y)) =
              fun y => Points.map (u ≫ iso.inv) (schemePoint U y) :=
            funext fun y => hPointsComp u iso.inv (schemePoint U y)
          rw [h]
          exact continuous_iSup_rng (i := U)
            (continuous_iSup_rng (i := u ≫ iso.inv) continuous_coinduced_rng) }
    have hqc : IsQuasiCompactHom (yoneda.map actProj) := by
      intro V hV s
      let pbIso : pullback (yoneda.map actProj) (yoneda.map s) ≅
          pullback R.isomToBase (yoneda.map s) := asIso
        (pullback.map (yoneda.map actProj) (yoneda.map s) R.isomToBase (yoneda.map s)
          eIso.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp))
      exact @Homeomorph.compactSpace _ _ _ _ (hPropR.2.1.1 V hV s) (hPointsHomeo pbIso).symm
    have hlft : HoldsViaSome @LocallyOfFiniteType (yoneda.map actProj) := by
      obtain ⟨π, hπ⟩ := hPropR.2.1.2
      refine ⟨⟨π.U, π.a ≫ eIso.inv, π.isEtaleAtlas.comp_iso eIso.symm⟩, ?_⟩
      have he_inv : eIso.inv ≫ yoneda.map actProj = R.isomToBase := by rw [← he]; simp
      simpa [Category.assoc, he_inv] using hπ
    have huc : IsUniversallyClosedHom (yoneda.map actProj) := by
      intro T' s
      let pbIso : pullback (yoneda.map actProj) (yoneda.map s) ≅
          pullback R.isomToBase (yoneda.map s) := asIso
        (pullback.map (yoneda.map actProj) (yoneda.map s) R.isomToBase (yoneda.map s)
          eIso.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp))
      have hcomp : Points.map (pullback.snd R.isomToBase (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd (yoneda.map actProj) (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd R.isomToBase (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [hPointsComp]
        simp [pbIso, pullback.map]
      rw [← hcomp]
      change IsClosedMap (Points.map (pullback.snd R.isomToBase (yoneda.map s)) ∘ (hPointsHomeo pbIso))
      exact (hPropR.2.2 T' s).comp (hPointsHomeo pbIso).isClosedMap
    exact ⟨hsep, ⟨hqc, hlft⟩, huc⟩
  have hPropSwapped : IsProper actProj :=
    (scheme_agreement actProj).2.2.2.2.2.2.2.2.1 hPropActHom
  have hPropTorsor : IsProper torsorProj := by
    have hcomp : IsProper (torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom) := by
      rw [hActProj_eq]
      exact hPropSwapped
    have : IsProper (pullbackSymmetry πS.left πS.left).hom := inferInstance
    exact (AlgebraicGeometry.IsProper.comp_iff).mp hcomp
  refine ⟨hPropTorsor, ?_⟩
  let actDirect : (G ⊗ P).left ⟶ pullback P.hom P.hom :=
    pullback.lift (γ[G, P]).left (snd G P).left
      (by rw [Over.w (γ[G, P]), Over.w (snd G P)]; rfl)
  have hPropDirect : IsProper actDirect := hPropTorsor
  let eP : P.left ⟶ (G ⊗ P).left := (lift (toUnit P ≫ η[G]) (𝟙 P)).left
  have heP_snd : eP ≫ (snd G P).left = 𝟙 P.left :=
    congrArg CommaMorphism.left (lift_snd (toUnit P ≫ η[G]) (𝟙 P))
  have heP_act : eP ≫ (γ[G, P]).left = 𝟙 P.left := by
    have h := congrArg (fun k => (λ_ P).inv ≫ k) (ModObj.one_smul (M := G) P)
    have h1 : (λ_ P).inv ≫ (η[G] ▷ P) = lift (toUnit P ≫ η[G]) (𝟙 P) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    erw [← Category.assoc, h1, Iso.inv_hom_id] at h
    exact congrArg CommaMorphism.left h
  have heP_diag : eP ≫ actDirect = pullback.diagonal P.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, heP_act, pullback.diagonal_fst]
    · rw [Category.assoc, pullback.lift_snd, heP_snd, pullback.diagonal_snd]
  have : IsSeparated (snd G P).left := by
    have hpb : IsPullback (fst G P).left (snd G P).left G.hom P.hom :=
      IsPullback.of_hasPullback G.hom P.hom
    exact MorphismProperty.of_isPullback hpb inferInstance
  have : IsClosedImmersion eP :=
    MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated)
      eP (snd G P).left inferInstance (by rw [heP_snd]; infer_instance)
  have : IsProper (pullback.diagonal P.hom) := by
    rw [← heP_diag]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance hPropDirect
  exact ⟨IsClosedImmersion.of_isPreimmersion (pullback.diagonal P.hom) (by
    rw [← Set.image_univ]
    exact (UniversallyClosed.universally_isClosedMap (f := pullback.diagonal P.hom)
      (𝟙 _) (𝟙 _) _ IsPullback.of_id_snd) Set.univ isClosed_univ)⟩

private lemma space_quotient_separated {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P]
    (M : Over (AlgSpace.ofScheme.obj S)) (q : (Over.post AlgSpace.ofScheme).obj P ⟶ M)
    (_hq : IsFiniteSpaceQuotient G P M q)
    (hActProper : IsProper (pullback.lift (snd G P).left (γ[G, P]).left
      (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl))) :
    dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) := by
  classical
  have hUC_closed : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [UniversallyClosed f], IsClosedMap f := by
    intro X Y f _
    exact UniversallyClosed.universally_isClosedMap (f := f) (𝟙 X) (𝟙 Y) f (IsPullback.of_id_snd)
  let actProj : (G ⊗ P).left ⟶ pullback P.hom P.hom :=
    pullback.lift (snd G P).left (γ[G, P]).left
      (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl)
  have hMSepHom : IsSeparatedHom M.hom.hom := by
    refine algSpace_isSeparatedHom_of_diagonal_isClosedMap M.left M.hom
      fun V D g fstD sndD hpb => ?_
    let g₁' : yoneda.obj V ⟶ M.left.obj := g ≫ pullback.fst M.hom.hom M.hom.hom
    let g₂' : yoneda.obj V ⟶ M.left.obj := g ≫ pullback.snd M.hom.hom M.hom.hom
    let g₁ : AlgSpace.ofScheme.obj V ⟶ M.left := ⟨g₁'⟩
    let g₂ : AlgSpace.ofScheme.obj V ⟶ M.left := ⟨g₂'⟩
    let mHom : M.left.obj ⟶ yoneda.obj S := M.hom.hom
    have hg₁₂ : g₁' ≫ mHom = g₂' ≫ mHom := by
      change (g ≫ pullback.fst M.hom.hom M.hom.hom) ≫ M.hom.hom =
        (g ≫ pullback.snd M.hom.hom M.hom.hom) ≫ M.hom.hom
      rw [Category.assoc, Category.assoc, pullback.condition]
    obtain ⟨W₁, a₁, b₁, hpb₁, hb₁_fin, hb₁_surj, -⟩ := _hq.finite_surjective V g₁
    obtain ⟨W₂, a₂, b₂, hpb₂, hb₂_fin, hb₂_surj, -⟩ :=
      _hq.finite_surjective W₁ (AlgSpace.ofScheme.map b₁ ≫ g₂)
    let b : W₂ ⟶ V := b₂ ≫ b₁
    have hb_fin : IsFinite b := MorphismProperty.comp_mem @IsFinite _ _ hb₂_fin hb₁_fin
    have hb_surj : Surjective b := ⟨hb₁_surj.surj.comp hb₂_surj.surj⟩
    have hb_closed : IsClosedMap b := hUC_closed b
    let u₁ : W₂ ⟶ P.left := b₂ ≫ a₁
    let u₂ : W₂ ⟶ P.left := a₂
    let qHom : yoneda.obj P.left ⟶ M.left.obj := q.left.hom
    have hq_w : qHom ≫ mHom = yoneda.map P.hom :=
      congrArg (fun f => f.hom) (Over.w q)
    have hu₁_q : yoneda.map u₁ ≫ qHom = yoneda.map b ≫ g₁' := by
      have h1 : yoneda.map a₁ ≫ qHom = yoneda.map b₁ ≫ g₁' :=
        congrArg (fun f => f.hom) hpb₁.w
      dsimp [u₁, b]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h1]
    have hu₂_q : yoneda.map u₂ ≫ qHom = yoneda.map b ≫ g₂' := by
      have h2 : yoneda.map a₂ ≫ qHom = yoneda.map b₂ ≫ (yoneda.map b₁ ≫ g₂') :=
        congrArg (fun f => f.hom) hpb₂.w
      dsimp [u₂, b]
      rw [Functor.map_comp, Category.assoc]
      exact h2
    have hu₁₂ : u₁ ≫ P.hom = u₂ ≫ P.hom := by
      apply yoneda.map_injective
      calc yoneda.map (u₁ ≫ P.hom)
          = yoneda.map u₁ ≫ yoneda.map P.hom := Functor.map_comp _ _ _
        _ = yoneda.map u₁ ≫ (qHom ≫ mHom) := by rw [← hq_w]
        _ = (yoneda.map u₁ ≫ qHom) ≫ mHom := (Category.assoc _ _ _).symm
        _ = (yoneda.map b ≫ g₁') ≫ mHom := by rw [hu₁_q]
        _ = yoneda.map b ≫ (g₁' ≫ mHom) := Category.assoc _ _ _
        _ = yoneda.map b ≫ (g₂' ≫ mHom) := by rw [hg₁₂]
        _ = (yoneda.map b ≫ g₂') ≫ mHom := (Category.assoc _ _ _).symm
        _ = (yoneda.map u₂ ≫ qHom) ≫ mHom := by rw [hu₂_q]
        _ = yoneda.map u₂ ≫ (qHom ≫ mHom) := Category.assoc _ _ _
        _ = yoneda.map u₂ ≫ yoneda.map P.hom := by rw [hq_w]
        _ = yoneda.map (u₂ ≫ P.hom) := (Functor.map_comp _ _ _).symm
    let u : W₂ ⟶ pullback P.hom P.hom := pullback.lift u₁ u₂ hu₁₂
    let E : Scheme.{u} := pullback actProj u
    let eP : E ⟶ (G ⊗ P).left := pullback.fst actProj u
    let eW : E ⟶ W₂ := pullback.snd actProj u
    have heW_prop : IsProper eW :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback actProj u) hActProper
    have heW_closed : IsClosedMap eW := hUC_closed eW
    let D' : Scheme.{u} := pullback sndD b
    let pD : D' ⟶ D := pullback.fst sndD b
    let pW : D' ⟶ W₂ := pullback.snd sndD b
    have hpbD' : IsPullback (yoneda.map pD ≫ fstD) (yoneda.map pW)
        (pullback.diagonal M.hom.hom) (yoneda.map b ≫ g) :=
      ((IsPullback.of_hasPullback sndD b).map yoneda).paste_horiz hpb
    have hdiag_mono : Mono (pullback.diagonal M.hom.hom) := by
      refine ⟨fun {Z} f₁ f₂ h => ?_⟩
      have h1 := congrArg (· ≫ pullback.fst M.hom.hom M.hom.hom) h
      simpa [Category.assoc] using h1
    have hpW_mono_y : Mono (yoneda.map pW) := by
      refine ⟨fun {Z} f₁ f₂ h => ?_⟩
      apply hpbD'.hom_ext
      · apply (cancel_mono (pullback.diagonal M.hom.hom)).1
        rw [Category.assoc, hpbD'.w, Category.assoc, hpbD'.w, ← Category.assoc, h, Category.assoc]
      · exact h
    have hpW_mono : Mono pW := by
      refine ⟨fun {Z} f₁ f₂ h => ?_⟩
      apply yoneda.map_injective
      apply (cancel_mono (yoneda.map pW)).1
      rw [← Functor.map_comp, ← Functor.map_comp, h]
    have heW_u₁ : eW ≫ u₁ = eP ≫ (snd G P).left := by
      calc eW ≫ u₁ = eW ≫ (u ≫ pullback.fst P.hom P.hom) := by simp [u]
        _ = (eW ≫ u) ≫ pullback.fst P.hom P.hom := (Category.assoc _ _ _).symm
        _ = (eP ≫ actProj) ≫ pullback.fst P.hom P.hom := by rw [pullback.condition]
        _ = eP ≫ (actProj ≫ pullback.fst P.hom P.hom) := Category.assoc _ _ _
        _ = eP ≫ (snd G P).left := by simp [actProj]
    have heW_u₂ : eW ≫ u₂ = eP ≫ (γ[G, P]).left := by
      calc eW ≫ u₂ = eW ≫ (u ≫ pullback.snd P.hom P.hom) := by simp [u]
        _ = (eW ≫ u) ≫ pullback.snd P.hom P.hom := (Category.assoc _ _ _).symm
        _ = (eP ≫ actProj) ≫ pullback.snd P.hom P.hom := by rw [pullback.condition]
        _ = eP ≫ (actProj ≫ pullback.snd P.hom P.hom) := Category.assoc _ _ _
        _ = eP ≫ (γ[G, P]).left := by simp [actProj]
    have hinv_hom : yoneda.map (γ[G, P]).left ≫ qHom =
        yoneda.map (snd G P).left ≫ qHom :=
      congrArg (fun f => f.hom) _hq.invariant
    have hψ_cond : (yoneda.map (eW ≫ u₁) ≫ qHom) ≫ pullback.diagonal M.hom.hom =
        yoneda.map eW ≫ (yoneda.map b ≫ g) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
        rw [Functor.map_comp, Category.assoc, hu₁_q]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        calc yoneda.map (eW ≫ u₁) ≫ qHom
            = yoneda.map (eP ≫ (snd G P).left) ≫ qHom := by rw [heW_u₁]
          _ = yoneda.map eP ≫ (yoneda.map (snd G P).left ≫ qHom) := by
              rw [Functor.map_comp, Category.assoc]
          _ = yoneda.map eP ≫ (yoneda.map (γ[G, P]).left ≫ qHom) := by rw [hinv_hom]
          _ = yoneda.map (eP ≫ (γ[G, P]).left) ≫ qHom := by
              rw [Functor.map_comp, Category.assoc]
          _ = yoneda.map (eW ≫ u₂) ≫ qHom := by rw [heW_u₂]
          _ = yoneda.map eW ≫ (yoneda.map u₂ ≫ qHom) := by
              rw [Functor.map_comp, Category.assoc]
          _ = yoneda.map eW ≫ (yoneda.map b ≫ g₂') := by rw [hu₂_q]
          _ = (yoneda.map eW ≫ yoneda.map b ≫ g) ≫ pullback.snd M.hom.hom M.hom.hom := by
              simp [g₂', Category.assoc]
    let ψ : E ⟶ D' := yoneda.preimage (hpbD'.lift (yoneda.map (eW ≫ u₁) ≫ qHom)
      (yoneda.map eW) hψ_cond)
    have hψ_pW : ψ ≫ pW = eW := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      exact hpbD'.lift_snd _ _ _
    have hψ_surj : Surjective ψ := by
      refine ⟨fun d' => ?_⟩
      let K := AlgebraicClosure (D'.residueField d')
      let κ0 : Spec (.of K) ⟶ Spec (D'.residueField d') :=
        Spec.map (CommRingCat.ofHom (algebraMap (D'.residueField d') K))
      let κ : Spec (.of K) ⟶ D' := κ0 ≫ D'.fromSpecResidueField d'
      let x₁ : Spec (.of K) ⟶ P.left := κ ≫ pW ≫ u₁
      let x₂ : Spec (.of K) ⟶ P.left := κ ≫ pW ≫ u₂
      have hx_eq : AlgSpace.ofScheme.map x₁ ≫ q.left = AlgSpace.ofScheme.map x₂ ≫ q.left := by
        ext1
        change yoneda.map x₁ ≫ qHom = yoneda.map x₂ ≫ qHom
        have h1 : yoneda.map pW ≫ (yoneda.map b ≫ g₁') = yoneda.map pD ≫ fstD := by
          have := congrArg (· ≫ pullback.fst M.hom.hom M.hom.hom) hpbD'.w
          simpa [g₁', Category.assoc] using this.symm
        have h2 : yoneda.map pW ≫ (yoneda.map b ≫ g₂') = yoneda.map pD ≫ fstD := by
          have := congrArg (· ≫ pullback.snd M.hom.hom M.hom.hom) hpbD'.w
          simpa [g₂', Category.assoc] using this.symm
        calc yoneda.map x₁ ≫ qHom
            = yoneda.map κ ≫ yoneda.map pW ≫ (yoneda.map u₁ ≫ qHom) := by
              simp [x₁, Functor.map_comp, Category.assoc]
          _ = yoneda.map κ ≫ yoneda.map pW ≫ (yoneda.map b ≫ g₁') := by rw [hu₁_q]
          _ = yoneda.map κ ≫ yoneda.map pD ≫ fstD := by rw [h1]
          _ = yoneda.map κ ≫ yoneda.map pW ≫ (yoneda.map b ≫ g₂') := by rw [h2]
          _ = yoneda.map κ ≫ yoneda.map pW ≫ (yoneda.map u₂ ≫ qHom) := by rw [hu₂_q]
          _ = yoneda.map x₂ ≫ qHom := by
              simp [x₂, Functor.map_comp, Category.assoc]
      obtain ⟨z, hz1, hz2⟩ := _hq.points_orbit K x₁ x₂ hx_eq
      have hz_cond : z ≫ actProj = (κ ≫ pW) ≫ u := by
        apply pullback.hom_ext
        · simpa [actProj, u, x₁, Category.assoc] using hz1
        · simpa [actProj, u, x₂, Category.assoc] using hz2
      let y : Spec (.of K) ⟶ E := pullback.lift z (κ ≫ pW) hz_cond
      have hyψ : y ≫ ψ = κ := by
        apply (cancel_mono pW).1
        rw [Category.assoc, hψ_pW]
        exact pullback.lift_snd z (κ ≫ pW) hz_cond
      refine ⟨y default, ?_⟩
      have h1 : ψ (y default) = (y ≫ ψ) default := rfl
      rw [h1, hyψ]
      change D'.fromSpecResidueField d' (κ0 default) = d'
      exact Scheme.fromSpecResidueField_apply d' (κ0 default)
    intro Z hZ
    have hpre_eq : b ⁻¹' (sndD '' Z) = eW '' ((ψ ≫ pD) ⁻¹' Z) := by
      ext w
      constructor
      · rintro ⟨d, hdZ, hdw⟩
        obtain ⟨d', hd'D, hd'W⟩ := Scheme.Pullback.exists_preimage_pullback d w hdw
        obtain ⟨e, he⟩ := hψ_surj.surj d'
        refine ⟨e, ?_, ?_⟩
        · change pD (ψ e) ∈ Z
          rw [he, hd'D]
          exact hdZ
        · rw [← hψ_pW]
          change pW (ψ e) = w
          rw [he, hd'W]
      · rintro ⟨e, heZ, rfl⟩
        refine ⟨pD (ψ e), heZ, ?_⟩
        have hcomm : pD ≫ sndD = pW ≫ b := pullback.condition
        have h1 : sndD (pD (ψ e)) = (pD ≫ sndD) (ψ e) := rfl
        rw [h1, hcomm]
        change b (pW (ψ e)) = b (eW e)
        rw [← hψ_pW]
        rfl
    have hpre_closed : IsClosed (b ⁻¹' (sndD '' Z)) := by
      rw [hpre_eq]
      exact heW_closed _ (hZ.preimage (ψ ≫ pD).continuous)
    have himg_eq : sndD '' Z = b '' (b ⁻¹' (sndD '' Z)) :=
      (Set.image_preimage_eq (sndD '' Z) hb_surj.surj).symm
    rw [himg_eq]
    exact hb_closed _ hpre_closed
  exact (algebraic_space_agreement_separated M).2 hMSepHom

/-- A finite quotient `M` of `P` by `G` inherits separatedness and finite type over a
quasi-compact, locally Noetherian base from `[P/G]`: Conrad Theorem 1.1(1) / Theorem 3.1(2)–(3) /
Theorem 4.2, Keel–Mori Theorem 1.1 / Lemma 6.4, and Stacks Project Tags `0DUX`, `0DUY`, `0DUZ`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient"]
theorem separated_finiteType_of_finiteSpaceQuotient {S : Scheme.{u}}
    [IsLocallyNoetherian S] [CompactSpace ↥S]
    (G P : Over S) [GrpObj G] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [IsFinite G.hom] [ModObj G P]
    (_hSep : dmFiniteTypeProperStacks.IsSeparatedStack (quotientStackOver G P))
    (_hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (quotientStackOver G P))
    (M : Over (AlgSpace.ofScheme.obj S)) (q : (Over.post AlgSpace.ofScheme).obj P ⟶ M)
    (_hq : IsFiniteSpaceQuotient G P M q) :
    dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) := by
  classical
  obtain ⟨hP_lft, hP_qc⟩ := quotient_p_properties G P _hFT
  obtain ⟨hActDirectNew, hP_sep⟩ := quotient_act_isProper G P _hSep
  let πS : P ⟶ Over.mk (𝟙 S) := ⟨P.hom, 𝟙 P.right, by simp⟩
  let torsorProj : (G ⊗ P).left ⟶ pullback πS.left πS.left :=
    fppfTorsorMap πS
      (by
        apply Over.OverMorphism.ext
        change (γ[G, P]).left ≫ P.hom = (snd G P).left ≫ P.hom
        rw [Over.w (γ[G, P]), Over.w (snd G P)]
        rfl)
  have hSym_fst : (pullbackSymmetry πS.left πS.left).hom ≫
      pullback.fst πS.left πS.left = pullback.snd πS.left πS.left := by
    exact pullbackSymmetry_hom_comp_fst (f := P.hom) (g := P.hom)
  have hSym_snd : (pullbackSymmetry πS.left πS.left).hom ≫
      pullback.snd πS.left πS.left = pullback.fst πS.left πS.left := by
    exact pullbackSymmetry_hom_comp_snd (f := P.hom) (g := P.hom)
  have hActProj_eq :
      torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom =
        pullback.lift (snd G P).left (γ[G, P]).left
          (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl) := by
    apply pullback.hom_ext
    · calc
        (torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom) ≫
            pullback.fst πS.left πS.left =
            torsorProj ≫ ((pullbackSymmetry πS.left πS.left).hom ≫
              pullback.fst πS.left πS.left) :=
          Category.assoc _ _ _
        _ = torsorProj ≫ pullback.snd πS.left πS.left := by rw [hSym_fst]
        _ = pullback.lift (snd G P).left (γ[G, P]).left
              (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl) ≫
            pullback.fst πS.left πS.left := by
          simp [torsorProj, fppfTorsorMap]
    · calc
        (torsorProj ≫ (pullbackSymmetry πS.left πS.left).hom) ≫
            pullback.snd πS.left πS.left =
            torsorProj ≫ ((pullbackSymmetry πS.left πS.left).hom ≫
              pullback.snd πS.left πS.left) :=
          Category.assoc _ _ _
        _ = torsorProj ≫ pullback.fst πS.left πS.left := by rw [hSym_snd]
        _ = pullback.lift (snd G P).left (γ[G, P]).left
              (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl) ≫
            pullback.snd πS.left πS.left := by
          simp [torsorProj, fppfTorsorMap]
  have hActProper : IsProper (pullback.lift (snd G P).left (γ[G, P]).left
      (by rw [Over.w (snd G P), Over.w (γ[G, P])]; rfl)) := by
    rw [← hActProj_eq]
    have hDirect : IsProper torsorProj := hActDirectNew
    have : IsProper (pullbackSymmetry πS.left πS.left).hom := inferInstance
    exact MorphismProperty.comp_mem @IsProper _ _ hDirect inferInstance
  have hMSep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) :=
    space_quotient_separated G P M q _hq hActProper
  -- Artin–Tate lemma: if `R` is Noetherian, `R → A → B` with `A → B` finite injective and
  -- `R → B` finite type, then `R → A` is finite type.
  have hArtinTate : ∀ {R A B : CommRingCat.{u}} [IsNoetherianRing R]
      (f : R ⟶ A) (g : A ⟶ B),
      g.hom.Finite → Function.Injective g.hom → (f ≫ g).hom.FiniteType → f.hom.FiniteType := by
    intro R A B _ f g hg_fin hg_inj hfg_ft
    let _ : Algebra R A := f.hom.toAlgebra
    let _ : Algebra A B := g.hom.toAlgebra
    let _ : Algebra R B := (f ≫ g).hom.toAlgebra
    have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
    have hB_fin : Module.Finite A B := hg_fin
    have hB_ft : Algebra.FiniteType R B := hfg_ft
    obtain ⟨s, hs⟩ := hB_ft.out
    obtain ⟨t, ht⟩ := hB_fin.fg_top
    have hc : ∀ x ∈ s, ∃ c : B → A, x = ∑ y ∈ t, c y • y := by
      intro x _
      have hx : x ∈ Submodule.span A (t : Set B) := ht.symm ▸ Submodule.mem_top
      obtain ⟨c, -, hc_eq⟩ := Submodule.mem_span_finset.1 hx
      exact ⟨c, hc_eq.symm⟩
    choose c hc_spec using hc
    have hd : ∀ y ∈ t, ∀ z ∈ t, ∃ d : B → A, y * z = ∑ w ∈ t, d w • w := by
      intro y _ z _
      have hyz : y * z ∈ Submodule.span A (t : Set B) := ht.symm ▸ Submodule.mem_top
      obtain ⟨d, -, hd_eq⟩ := Submodule.mem_span_finset.1 hyz
      exact ⟨d, hd_eq.symm⟩
    choose d hd_spec using hd
    let S₁ : Finset A := s.attach.biUnion fun x => t.image (c x.1 x.2)
    let S₂ : Finset A := t.attach.biUnion fun y => t.attach.biUnion fun z =>
      t.image (d y.1 y.2 z.1 z.2)
    let A₀ : Subalgebra R A := Algebra.adjoin R ((S₁ ∪ S₂ : Finset A) : Set A)
    have hA₀_ft : Algebra.FiniteType R A₀ :=
      Algebra.FiniteType.adjoin_of_finite (S₁ ∪ S₂).finite_toSet
    have _ : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R A₀
    let _ : Algebra A₀ B := (g.hom.comp A₀.val.toRingHom).toAlgebra
    have _ : IsScalarTower R A₀ A := IsScalarTower.subalgebra' R A A A₀
    have _ : IsScalarTower A₀ A B := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower R A₀ B := IsScalarTower.of_algebraMap_eq' (by
      ext r; simp [RingHom.algebraMap_toAlgebra])
    let t1 : Finset B := insert 1 t
    let M₀ : Submodule A₀ B := Submodule.span A₀ (t1 : Set B)
    have h1_mem : (1 : B) ∈ M₀ := Submodule.subset_span (by simp [t1])
    have hmul_mem : ∀ {x y : B}, x ∈ M₀ → y ∈ M₀ → x * y ∈ M₀ := by
      intro x y hx hy
      induction hx using Submodule.span_induction with
      | mem u hu =>
        induction hy using Submodule.span_induction with
        | mem v hv =>
          simp only [t1, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          rcases hu with rfl | hu
          · rw [one_mul]; exact Submodule.subset_span (by simp [t1, hv])
          · rcases hv with rfl | hv
            · rw [mul_one]; exact Submodule.subset_span (by simp [t1, hu])
            · rw [hd_spec u hu v hv]
              refine Submodule.sum_mem M₀ fun w hw => ?_
              have hdw_mem : d u hu v hv w ∈ A₀ := by
                apply Algebra.subset_adjoin
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
                right
                exact Finset.mem_biUnion.2 ⟨⟨u, hu⟩, Finset.mem_attach _ _,
                  Finset.mem_biUnion.2 ⟨⟨v, hv⟩, Finset.mem_attach _ _,
                    Finset.mem_image.2 ⟨w, hw, rfl⟩⟩⟩
              have hsmul : d u hu v hv w • w = (⟨d u hu v hv w, hdw_mem⟩ : A₀) • w := rfl
              rw [hsmul]
              exact M₀.smul_mem _ (Submodule.subset_span (by simp [t1, hw]))
        | zero => simp
        | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact M₀.add_mem ih₁ ih₂
        | smul a v _ ih => rw [mul_smul_comm]; exact M₀.smul_mem a ih
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact M₀.add_mem ih₁ ih₂
      | smul a u _ ih => rw [smul_mul_assoc]; exact M₀.smul_mem a ih
    let M₀Alg : Subalgebra R B :=
      { carrier := M₀
        mul_mem' := hmul_mem
        one_mem' := h1_mem
        add_mem' := fun hx hy => M₀.add_mem hx hy
        zero_mem' := M₀.zero_mem
        algebraMap_mem' := fun r => by
          have : algebraMap R B r = (algebraMap R A₀ r) • (1 : B) := by
            change g.hom (f.hom r) = g.hom (f.hom r) * 1
            rw [mul_one]
          rw [this]
          exact M₀.smul_mem _ h1_mem }
    have hs_sub : (s : Set B) ⊆ (M₀Alg : Set B) := by
      intro x hx
      change x ∈ M₀
      rw [hc_spec x hx]
      refine Submodule.sum_mem M₀ fun y hy => ?_
      have hcy_mem : c x hx y ∈ A₀ := by
        apply Algebra.subset_adjoin
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
        left
        exact Finset.mem_biUnion.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _,
          Finset.mem_image.2 ⟨y, hy, rfl⟩⟩
      have hsmul : c x hx y • y = (⟨c x hx y, hcy_mem⟩ : A₀) • y := rfl
      rw [hsmul]
      exact M₀.smul_mem _ (Submodule.subset_span (by simp [t1, hy]))
    have hM₀_top : M₀ = ⊤ := by
      rw [eq_top_iff]
      intro b _
      have hb : b ∈ Algebra.adjoin R (s : Set B) := hs.symm ▸ Algebra.mem_top
      exact Algebra.adjoin_le hs_sub hb
    have hB_fin_A₀ : Module.Finite A₀ B := ⟨⟨t1, hM₀_top⟩⟩
    have _ : IsNoetherian A₀ B := isNoetherian_of_isNoetherianRing_of_finite A₀ B
    let linMap : A →ₗ[A₀] B :=
      { toFun := g.hom
        map_add' := map_add g.hom
        map_smul' := fun a x => by
          change g.hom (a.1 * x) = g.hom a.1 * g.hom x
          exact map_mul g.hom a.1 x }
    have _ : IsNoetherian A₀ A := isNoetherian_of_injective linMap hg_inj
    have hA_ft_A₀ : Algebra.FiniteType A₀ A := Module.Finite.finiteType A
    exact Algebra.FiniteType.trans hA₀_ft hA_ft_A₀
  -- Pick an étale atlas `t : U ⟶ M`, prove `LocallyOfFiniteType U.hom` via Artin–Tate,
  -- and apply `chartDescent_etaleQuotientFiniteType` to `X = StackOver.ofAlgSpace P`.
  have hMFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) := by
    obtain ⟨U, tHom, htAtlas⟩ := M.left.property.exists_etaleAtlas
    let UOver : Over S := Over.mk (yoneda.preimage (tHom ≫ M.hom.hom))
    have ht_w : tHom ≫ M.hom.hom = yoneda.map UOver.hom := (yoneda.map_preimage _).symm
    let t : (Over.post AlgSpace.ofScheme).obj UOver ⟶ M :=
      Over.homMk ⟨tHom⟩ (by ext1; exact ht_w)
    obtain ⟨W, a, b, hpb, hb_fin, hb_surj, hinj⟩ := _hq.finite_surjective UOver.left t.left
    have hinj' : ∀ V : UOver.left.Opens, Function.Injective (b.app V) := hinj htAtlas
    let qHom : yoneda.obj P.left ⟶ M.left.obj := q.left.hom
    have hpb_w : yoneda.map a ≫ qHom = yoneda.map b ≫ tHom :=
      congrArg (fun f => f.hom) hpb.w
    have ha_etale : Etale a := by
      have hpbY : IsPullback (yoneda.map b) (yoneda.map a) tHom qHom := by
        refine ⟨⟨hpb_w.symm⟩, ⟨PullbackCone.isLimitAux' _ fun c => ?_⟩⟩
        let liftAlg (Z : Scheme.{u}) (x : c.pt.obj (op Z)) :
            AlgSpace.ofScheme.obj Z ⟶ AlgSpace.ofScheme.obj W :=
          let xU : AlgSpace.ofScheme.obj Z ⟶ AlgSpace.ofScheme.obj UOver.left :=
            ⟨yonedaEquiv.symm (c.fst.app (op Z) x)⟩
          let xP : AlgSpace.ofScheme.obj Z ⟶ AlgSpace.ofScheme.obj P.left :=
            ⟨yonedaEquiv.symm (c.snd.app (op Z) x)⟩
          hpb.lift xP xU (by
            ext1
            apply yonedaEquiv.injective
            change yonedaEquiv (yonedaEquiv.symm (c.snd.app (op Z) x) ≫ qHom) =
              yonedaEquiv (yonedaEquiv.symm (c.fst.app (op Z) x) ≫ tHom)
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact (congrArg (fun (φ : c.pt ⟶ M.left.obj) => φ.app (op Z) x) c.condition).symm)
        let liftApp (Z : Scheme.{u}) (x : c.pt.obj (op Z)) : Z ⟶ W :=
          yoneda.preimage (liftAlg Z x).hom
        have hlift_a : ∀ (Z : Scheme.{u}) (x : c.pt.obj (op Z)),
            liftApp Z x ≫ a = c.snd.app (op Z) x := by
          intro Z x
          have h0 : liftAlg Z x ≫ AlgSpace.ofScheme.map a =
              ⟨yonedaEquiv.symm (c.snd.app (op Z) x)⟩ := hpb.lift_fst _ _ _
          have h1 : yoneda.map (liftApp Z x) ≫ yoneda.map a =
              yonedaEquiv.symm (c.snd.app (op Z) x) := by
            rw [show yoneda.map (liftApp Z x) = (liftAlg Z x).hom from yoneda.map_preimage _]
            exact congrArg (fun φ => φ.hom) h0
          apply yoneda.map_injective
          rw [Functor.map_comp, h1]
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          change c.snd.app (op Z) x = 𝟙 Z ≫ c.snd.app (op Z) x
          exact (Category.id_comp _).symm
        have hlift_b : ∀ (Z : Scheme.{u}) (x : c.pt.obj (op Z)),
            liftApp Z x ≫ b = c.fst.app (op Z) x := by
          intro Z x
          have h0 : liftAlg Z x ≫ AlgSpace.ofScheme.map b =
              ⟨yonedaEquiv.symm (c.fst.app (op Z) x)⟩ := hpb.lift_snd _ _ _
          have h1 : yoneda.map (liftApp Z x) ≫ yoneda.map b =
              yonedaEquiv.symm (c.fst.app (op Z) x) := by
            rw [show yoneda.map (liftApp Z x) = (liftAlg Z x).hom from yoneda.map_preimage _]
            exact congrArg (fun φ => φ.hom) h0
          apply yoneda.map_injective
          rw [Functor.map_comp, h1]
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          change c.fst.app (op Z) x = 𝟙 Z ≫ c.fst.app (op Z) x
          exact (Category.id_comp _).symm
        let lNat : c.pt ⟶ yoneda.obj W :=
          { app := fun Z => TypeCat.ofHom (liftApp Z.unop)
            naturality := by
              intro Z₁ Z₂ f
              ext x
              change liftApp Z₂.unop (c.pt.map f x) = f.unop ≫ liftApp Z₁.unop x
              apply yoneda.map_injective
              have hAlg : AlgSpace.ofScheme.map (liftApp Z₂.unop (c.pt.map f x)) =
                  AlgSpace.ofScheme.map (f.unop ≫ liftApp Z₁.unop x) := by
                apply hpb.hom_ext
                · ext1
                  change yoneda.map (liftApp Z₂.unop (c.pt.map f x)) ≫ yoneda.map a =
                    yoneda.map (f.unop ≫ liftApp Z₁.unop x) ≫ yoneda.map a
                  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hlift_a, hlift_a]
                  have hnat := congrArg (fun (φ : c.pt.obj Z₁ ⟶ (yoneda.obj P.left).obj Z₂) => φ x)
                    (c.snd.naturality f)
                  exact congrArg yoneda.map hnat
                · ext1
                  change yoneda.map (liftApp Z₂.unop (c.pt.map f x)) ≫ yoneda.map b =
                    yoneda.map (f.unop ≫ liftApp Z₁.unop x) ≫ yoneda.map b
                  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hlift_b, hlift_b]
                  have hnat := congrArg (fun (φ : c.pt.obj Z₁ ⟶ (yoneda.obj UOver.left).obj Z₂) => φ x)
                    (c.fst.naturality f)
                  exact congrArg yoneda.map hnat
              exact congrArg (fun φ => φ.hom) hAlg }
        refine ⟨lNat, ?_, ?_, ?_⟩
        · ext Z x
          exact hlift_b Z.unop x
        · ext Z x
          exact hlift_a Z.unop x
        · intro m hm1 hm2
          ext Z x
          change m.app Z x = liftApp Z.unop x
          apply yoneda.map_injective
          have hAlg : AlgSpace.ofScheme.map (m.app Z x) =
              AlgSpace.ofScheme.map (liftApp Z.unop x) := by
            apply hpb.hom_ext
            · ext1
              change yoneda.map (m.app Z x) ≫ yoneda.map a =
                yoneda.map (liftApp Z.unop x) ≫ yoneda.map a
              rw [← Functor.map_comp, ← Functor.map_comp, hlift_a]
              have hm := congrArg (fun (φ : c.pt ⟶ yoneda.obj P.left) => φ.app Z x) hm2
              exact congrArg yoneda.map hm
            · ext1
              change yoneda.map (m.app Z x) ≫ yoneda.map b =
                yoneda.map (liftApp Z.unop x) ≫ yoneda.map b
              rw [← Functor.map_comp, ← Functor.map_comp, hlift_b]
              have hm := congrArg (fun (φ : c.pt ⟶ yoneda.obj UOver.left) => φ.app Z x) hm1
              exact congrArg yoneda.map hm
          exact congrArg (fun φ => φ.hom) hAlg
      exact htAtlas.etale.2 qHom (yoneda.map b) a hpbY
    have ha_lft : LocallyOfFiniteType a := inferInstance
    have hba_eq : b ≫ UOver.hom = a ≫ P.hom := by
      apply yoneda.map_injective
      let mHom : M.left.obj ⟶ yoneda.obj S := M.hom.hom
      have hq_w : qHom ≫ mHom = yoneda.map P.hom :=
        congrArg (fun f => f.hom) (Over.w q)
      have ht_w' : tHom ≫ mHom = yoneda.map UOver.hom := ht_w
      calc yoneda.map (b ≫ UOver.hom)
          = yoneda.map b ≫ yoneda.map UOver.hom := Functor.map_comp _ _ _
        _ = yoneda.map b ≫ (tHom ≫ mHom) := by rw [← ht_w']
        _ = (yoneda.map b ≫ tHom) ≫ mHom := (Category.assoc _ _ _).symm
        _ = (yoneda.map a ≫ qHom) ≫ mHom := by rw [hpb_w]
        _ = yoneda.map a ≫ (qHom ≫ mHom) := Category.assoc _ _ _
        _ = yoneda.map a ≫ yoneda.map P.hom := by rw [hq_w]
        _ = yoneda.map (a ≫ P.hom) := (Functor.map_comp _ _ _).symm
    have hcomp_lft : LocallyOfFiniteType (b ≫ UOver.hom) := by
      rw [hba_eq]; exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ ha_lft hP_lft
    have hU_lft : LocallyOfFiniteType UOver.hom := by
      rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)]
      intro V_S V_U hle
      have _ : IsNoetherianRing Γ(S, V_S.1) := IsLocallyNoetherian.component_noetherian V_S
      let V_W : W.affineOpens := ⟨b ⁻¹ᵁ V_U.1, V_U.2.preimage b⟩
      have hf_fin : (b.app V_U.1).hom.Finite := IsFinite.finite_app b V_U.1 V_U.2
      have hfg_eq : UOver.hom.appLE V_S.1 V_U.1 hle ≫ b.app V_U.1 =
          (b ≫ UOver.hom).appLE V_S.1 V_W.1 (by intro w hw; exact hle hw) := by
        simp [Scheme.Hom.appLE, Scheme.Hom.comp_app]
      have hfg_ft : (UOver.hom.appLE V_S.1 V_U.1 hle ≫ b.app V_U.1).hom.FiniteType := by
        rw [hfg_eq]
        exact HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (f := b ≫ UOver.hom) hcomp_lft
          V_S V_W _
      exact hArtinTate (UOver.hom.appLE V_S.1 V_U.1 hle) (b.app V_U.1) hf_fin (hinj' V_U.1) hfg_ft
    let XP : StackOver S := StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj P)
    have hXP_ft : dmFiniteTypeProperStacks.IsFiniteTypeStack XP := by
      refine ⟨algebraicSpace_isArtinStack ((Over.post AlgSpace.ofScheme).obj P).left, ?_⟩
      have hIdRep : ∀ (T : Scheme.{u})
          (s : (schemeStack T).toSchPseudofunctor.StrongTrans (schemeStack P.left).toSchPseudofunctor),
          ∃ R : SpaceRep (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor) s,
            ∃ e : R.space ≅ yoneda.obj T, R.toBase = e.hom := by
        intro T s
        let sHom : yoneda.obj T ⟶ yoneda.obj P.left := homOfStrongTrans s
        have hSub : ∀ (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
            (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩) (f g : x ⟶ y), f = g := by
          intro F b x y f g; cases f; cases g; congr
        let mkP (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj P.left).obj b) :
            (schemeStack P.left).toSchPseudofunctor.obj ⟨b⟩ :=
          (ULift.up (Discrete.mk x) : ULift.{u + 1} (Discrete ((yoneda.obj P.left).obj b)))
        let eqF (b : Scheme.{u}ᵒᵖ) :
            (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
              CategoricalPullback
                ((Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor).app ⟨b⟩).toFunctor
                (s.app ⟨b⟩).toFunctor :=
          { obj := fun x =>
              ⟨mkP b (sHom.app b (pt (yoneda.obj T) x)), x,
                ⟨homOfEq (yoneda.obj P.left) rfl, homOfEq (yoneda.obj P.left) rfl,
                 hSub _ _ _ _ _ _, hSub _ _ _ _ _ _⟩⟩
            map := fun {x y} f =>
              ⟨homOfEq (yoneda.obj P.left) (congrArg (sHom.app b) (hom_eq (yoneda.obj T) f)),
                f, hSub _ _ _ _ _ _⟩
            map_id := fun _ => by ext <;> exact hSub _ _ _ _ _ _
            map_comp := fun _ _ => by ext <;> exact hSub _ _ _ _ _ _ }
        let eqG (b : Scheme.{u}ᵒᵖ) :
            CategoricalPullback
                ((Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor).app ⟨b⟩).toFunctor
                (s.app ⟨b⟩).toFunctor ⥤
              (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ :=
          { obj := fun c => c.snd
            map := fun f => f.snd
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        let R : SpaceRep (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor) s :=
          { space := yoneda.obj T
            isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj T
            equiv := eqF
            isEquivalence := fun b =>
              Equivalence.isEquivalence_functor
                { functor := eqF b
                  inverse := eqG b
                  unitIso :=
                    NatIso.ofComponents (fun x => Iso.refl x) (fun _ => hSub _ _ _ _ _ _)
                  counitIso :=
                    NatIso.ofComponents (fun c => CategoricalPullback.mkIso
                      ⟨homOfEq (yoneda.obj P.left) (hom_eq (yoneda.obj P.left) c.iso.hom).symm,
                       homOfEq (yoneda.obj P.left) (hom_eq (yoneda.obj P.left) c.iso.hom),
                       hSub _ _ _ _ _ _, hSub _ _ _ _ _ _⟩
                      (Iso.refl c.snd) (hSub _ _ _ _ _ _))
                      (fun _ => by ext <;> exact hSub _ _ _ _ _ _) }
            naturality := fun u =>
              NatIso.ofComponents (fun x => CategoricalPullback.mkIso
                ⟨homOfEq (yoneda.obj P.left) (by
                    have := congrArg (fun (φ : (yoneda.obj T).obj _ ⟶ (yoneda.obj P.left).obj _) =>
                      φ (pt (yoneda.obj T) x)) (sHom.naturality u)
                    exact this),
                 homOfEq (yoneda.obj P.left) (by
                    have := congrArg (fun (φ : (yoneda.obj T).obj _ ⟶ (yoneda.obj P.left).obj _) =>
                      φ (pt (yoneda.obj T) x)) (sHom.naturality u)
                    exact this.symm),
                 hSub _ _ _ _ _ _, hSub _ _ _ _ _ _⟩
                (Iso.refl _) (hSub _ _ _ _ _ _))
                (fun _ => by ext <;> exact hSub _ _ _ _ _ _) }
        refine ⟨R, Iso.refl _, ?_⟩
        ext b x
        rfl
      let AP : SmoothAtlas XP.X.toSchPseudofunctor :=
        { U := P.left
          map := Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor
          isSmooth := by
            refine ⟨(schemeStack P.left).isGroupoid, XP.X.isGroupoid, fun T s => ?_⟩
            obtain ⟨R, e, htb⟩ := hIdRep T s
            refine ⟨R, ?_⟩
            have h1 : HoldsViaSome (@Smooth.{u} : MorphismProperty Scheme.{u})
                (e.hom : R.space ⟶ yoneda.obj T) := by
              refine ⟨⟨T, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩
              have hcomp : e.inv ≫ e.hom = yoneda.map (𝟙 T) := by simp
              rw [hcomp, yoneda.preimage_map]
              infer_instance
            exact htb.symm ▸ h1
          isSurjective := by
            refine ⟨(schemeStack P.left).isGroupoid, XP.X.isGroupoid, fun T s => ?_⟩
            obtain ⟨R, e, htb⟩ := hIdRep T s
            refine ⟨R, ?_⟩
            have h1 : HoldsViaSome (@Surjective.{u} : MorphismProperty Scheme.{u})
                (e.hom : R.space ⟶ yoneda.obj T) := by
              refine ⟨⟨T, e.inv, EtaleAtlas.of_isIso e.inv⟩, ?_⟩
              have hcomp : e.inv ≫ e.hom = yoneda.map (𝟙 T) := by simp
              rw [hcomp, yoneda.preimage_map]
              infer_instance
            exact htb.symm ▸ h1 }
      refine ⟨AP, ?_, ?_⟩
      · change QuasiCompact P.hom; exact hP_qc
      · change LocallyOfFiniteType P.hom; exact hP_lft
    let π' : StackOver.Hom XP (StackOver.ofAlgSpace M) :=
      StackOver.Hom.mk' (HodgeAtoms.Stack.ofPresheafHom qHom) (by
        intro T x
        have hq_w : qHom ≫ M.hom.hom = yoneda.map P.hom :=
          congrArg (fun f => f.hom) (Over.w q)
        have h := congrArg (fun (φ : yoneda.obj P.left ⟶ yoneda.obj S) =>
          φ.app (op T) (pt (yoneda.obj P.left) x)) hq_w
        exact h)
    have hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (m : M.left.obj.obj (op (Spec (.of K)))),
        ∃ (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) XP.X),
          pt M.left.obj ((π'.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((x.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
                ULift.up (Discrete.mk (𝟙 (Spec (.of K))))))) = m := by
      intro K _ _ m
      obtain ⟨x, hx⟩ := _hq.points_surjective K ⟨yonedaEquiv.symm m⟩
      refine ⟨HodgeAtoms.Stack.ofPresheafHom (yoneda.map x), ?_⟩
      have hx' : yoneda.map x ≫ qHom = yonedaEquiv.symm m := congrArg (fun f => f.hom) hx
      have h1 := congrArg (fun (φ : yoneda.obj (Spec (.of K)) ⟶ M.left.obj) =>
        φ.app (op (Spec (.of K))) (𝟙 (Spec (.of K)))) hx'
      change qHom.app (op (Spec (.of K))) (𝟙 (Spec (.of K)) ≫ x) = m
      rw [Category.id_comp]
      simpa [yonedaEquiv] using h1
    obtain ⟨hMQc, hMLft⟩ :=
      chartDescent_etaleQuotientFiniteType XP hXP_ft UOver M t htAtlas π' hSurj
    have : IsSeparated P.hom := hP_sep
    have : QuasiCompact P.hom := hP_qc
    have : LocallyOfFiniteType P.hom := hP_lft
    exact finiteTypeStack_of_finiteSpaceQuotient_qc_lft G P M q _hq hMSep hMQc hMLft
  exact ⟨hMSep, hMFT⟩

end HodgeAtoms.Stack
