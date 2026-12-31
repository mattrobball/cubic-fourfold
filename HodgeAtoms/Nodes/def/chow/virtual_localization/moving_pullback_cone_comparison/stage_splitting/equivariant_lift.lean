module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_ff
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientTransport
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- An equivariant map to `X` whose points lie in an equivariant open substack `g : Z ⟶ X` factors
through `g` by an equivariant map, up to an equivariant isomorphism. -/
theorem exists_equivariant_lift_of_range {Y Z X : AffineEquivariantDMStack k r}
    (i : Y.action.action ⟶ X.action.action) (g : Z.action.action ⟶ X.action.action)
    (hg : representableOpenImmersion X.toStackOver.X.toSchPseudofunctor
      Z.toStackOver.X.toSchPseudofunctor
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left)
    (hrange : Set.range (stackPointsMap
        (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action i).left) ⊆
      Set.range (stackPointsMap
        (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left)) :
    ∃ w : Y.action.action ⟶ Z.action.action, Nonempty (w ≫ g ≅ i) := by
  have cast_app_heq : ∀ {C : Type 1} [Category.{0, 1} C]
      {P Q F Y : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p : P = F) (q : Q = Y) (s : P ⟶ Q) (a : LocallyDiscrete C),
      HEq ((p ▸ q ▸ s : F ⟶ Y).app a) (s.app a) := by
    intro C _ P Q F Y p q s a
    subst p; subst q; rfl
  have cast_naturality_heq : ∀ {C : Type 1} [Category.{0, 1} C]
      {P Q F Y : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p : P = F) (q : Q = Y) (s : P ⟶ Q) {a b : LocallyDiscrete C} (l : a ⟶ b),
      HEq ((p ▸ q ▸ s : F ⟶ Y).naturality l) (s.naturality l) := by
    intro C _ P Q F Y p q s a b l
    subst p; subst q; rfl
  have cast_comp : ∀ {C : Type 1} [Category.{0, 1} C]
      {P Q R F Y X : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p : P = F) (q : Q = Y) (e : R = X) (s : P ⟶ Q) (t : Q ⟶ R),
      (p ▸ e ▸ (s ≫ t) : F ⟶ X) = (p ▸ q ▸ s : F ⟶ Y) ≫ (q ▸ e ▸ t : Y ⟶ X) := by
    intro C _ P Q R F Y X p q e s t
    subst p; subst q; subst e; rfl
  have ff_cast : ∀ {C : Type 1} [Category.{0, 1} C]
      {P Q F Y : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p : P = F) (q : Q = Y) (s : P ⟶ Q),
      (∀ a, ((p ▸ q ▸ s : F ⟶ Y).app a).toFunctor.FullyFaithful) →
      ∀ a, (s.app a).toFunctor.FullyFaithful := by
    intro C _ P Q F Y p q s h a
    subst p; subst q; exact h a
  have ess_cast : ∀ {C : Type 1} [Category.{0, 1} C]
      {P₁ P₂ Q F₁ F₂ Y : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p₁ : P₁ = F₁) (p₂ : P₂ = F₂) (q : Q = Y) (s : P₁ ⟶ Q) (t : P₂ ⟶ Q),
      (∀ (a : LocallyDiscrete C) (x : F₂.obj a),
        ((p₁ ▸ q ▸ s : F₁ ⟶ Y).app a).toFunctor.essImage
        (((p₂ ▸ q ▸ t : F₂ ⟶ Y).app a).toFunctor.obj x)) →
      ∀ (a : LocallyDiscrete C) (x : P₂.obj a),
        (s.app a).toFunctor.essImage ((t.app a).toFunctor.obj x) := by
    intro C _ P₁ P₂ Q F₁ F₂ Y p₁ p₂ q s t h a x
    subst p₁; subst p₂; subst q; exact h a x
  have cast_iso : ∀ {C : Type 1} [Category.{0, 1} C]
      {P Q F Y : LocallyDiscrete C ⥤ᵖ Cat.{0, 1}}
      (p : P = F) (q : Q = Y) (s t : P ⟶ Q),
      Nonempty (s ≅ t) → Nonempty ((p ▸ q ▸ s : F ⟶ Y) ≅ (p ▸ q ▸ t : F ⟶ Y)) := by
    intro C _ P Q F Y p q s t h
    subst p; subst q; exact h
  set Jpf := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor with hJpf
  set ip : Y.stack.val ⟶ X.stack.val :=
    Y.action.restrict ▸ X.action.restrict ▸ Jpf.whiskerLeft i with hip
  set gp : Z.stack.val ⟶ X.stack.val :=
    Z.action.restrict ▸ X.action.restrict ▸ Jpf.whiskerLeft g with hgp
  obtain ⟨a, ⟨ca⟩⟩ := exists_lift_through_open Y.isDM
    ((Over.homMk (Pseudofunctor.StrongTrans.id Y.toStackOver.X.toSchPseudofunctor)
      (Category.id_comp _)) : StackOver.Hom Y.toStackOver Y.toStackOver)
    (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action i).left
    (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left hg
    (fun x => hrange ⟨_, rfl⟩)
  have hi_eq : (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action i).left
      = sliceExtensionMap ip := by
    rw [coherentActionUnderlyingMap_eq]
    exact StackOver.ofSliceMap_left _ _ _ _ _
  have hg_eq : (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left
      = sliceExtensionMap gp := by
    rw [coherentActionUnderlyingMap_eq]
    exact StackOver.ofSliceMap_left _ _ _ _ _
  have hg'_ff : ∀ (T : Scheme) (h : T ⟶ Spec (CommRingCat.of k)),
      ((gp.app ⟨op (Over.mk h)⟩).toFunctor).FullyFaithful := by
    intro T h
    have hff := representableOpenImmersion_fibre_fullyFaithful
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left hg T
    rw [hg_eq] at hff
    haveI : (((sliceExtensionMap gp).app ⟨op T⟩).toFunctor).Faithful := hff.1
    haveI : (((sliceExtensionMap gp).app ⟨op T⟩).toFunctor).Full := hff.2
    haveI : ((gp.app ⟨op (Over.mk h)⟩).toFunctor).Faithful := by
      refine ⟨?_⟩
      intro x y φ ψ hφψ
      apply (inclFibre (F := Z.stack.val) T h).map_injective
      apply @Functor.Faithful.map_injective _ _ _ _ _ hff.1 _ _
      rw [sliceExtensionMap_map_inclFibre gp T h φ,
        sliceExtensionMap_map_inclFibre gp T h ψ, hφψ]
    haveI : (((gp.app ⟨op (Over.mk h)⟩).toFunctor) ⋙
        (inclFibre (F := X.stack.val) T h)).Full := by
      rw [← sliceMap_inclFibre_eq gp T h]
      exact @Functor.Full.comp _ _ _ _ _ _ (inclFibre (F := Z.stack.val) T h)
        ((sliceExtensionMap gp).app ⟨op T⟩).toFunctor inferInstance hff.2
    haveI : ((gp.app ⟨op (Over.mk h)⟩).toFunctor).Full :=
      Functor.Full.of_comp_faithful ((gp.app ⟨op (Over.mk h)⟩).toFunctor)
        (inclFibre (F := X.stack.val) T h)
    exact { preimage := fun f => ((gp.app ⟨op (Over.mk h)⟩).toFunctor).preimage f,
            map_preimage := fun f => ((gp.app ⟨op (Over.mk h)⟩).toFunctor).map_preimage f,
            preimage_map := fun f => ((gp.app ⟨op (Over.mk h)⟩).toFunctor).preimage_map f }
  have hi'_ess : ∀ (T : Scheme) (h : T ⟶ Spec (CommRingCat.of k))
      (x : Y.stack.val.obj ⟨op (Over.mk h)⟩),
      ((gp.app ⟨op (Over.mk h)⟩).toFunctor).essImage
        ((ip.app ⟨op (Over.mk h)⟩).toFunctor.obj x) := by
    intro T h x
    have hessT : ((sliceExtensionMap gp).app ⟨op T⟩).toFunctor.essImage
        ((inclFibre (F := X.stack.val) T h).obj
          ((ip.app ⟨op (Over.mk h)⟩).toFunctor.obj x)) := by
      rw [← sliceMap_obj_inclFibre_eq ip T h x]
      obtain ⟨e⟩ := nonempty_iso_of_nonempty_cell ⟨ca⟩ T
        ((inclFibre (F := Y.stack.val) T h).obj x)
      rw [hg_eq, hi_eq] at e
      exact ⟨(a.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := Y.stack.val) T h).obj x), ⟨e⟩⟩
    exact (sliceExtensionMap_essImage gp _).mp hessT
  have hg'_ff_all : ∀ U : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      ((gp.app U).toFunctor).FullyFaithful := by
    intro U
    exact hg'_ff U.as.unop.left U.as.unop.hom
  have hi'_ess_all : ∀ (U : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ)
      (x : Y.stack.val.obj U),
      ((gp.app U).toFunctor).essImage ((ip.app U).toFunctor.obj x) := by
    intro U x
    exact hi'_ess U.as.unop.left U.as.unop.hom x
  have hg_ff : ∀ a : LocallyDiscrete (Grothendieck
      ((yonedaGrp.obj Tgrp) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)),
      (g.app a).toFunctor.FullyFaithful := by
    intro a
    obtain ⟨⟨U, ξ⟩⟩ := a
    cases ξ
    exact ff_cast Z.action.restrict X.action.restrict (Jpf.whiskerLeft g) hg'_ff_all ⟨U⟩
  have hi_ess : ∀ (a : LocallyDiscrete (Grothendieck
        ((yonedaGrp.obj Tgrp) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
      (x : Y.action.action.obj a),
      ((g.app a).toFunctor).essImage ((i.app a).toFunctor.obj x) := by
    intro a x
    obtain ⟨⟨U, ξ⟩⟩ := a
    cases ξ
    exact ess_cast Z.action.restrict Y.action.restrict X.action.restrict
      (Jpf.whiskerLeft g) (Jpf.whiskerLeft i) hi'_ess_all ⟨U⟩ x
  obtain ⟨au, ⟨eu⟩⟩ := exists_strongTrans_lift_of_fullyFaithful
    ((unopUnop _).toPseudofunctor.whiskerLeft i) ((unopUnop _).toPseudofunctor.whiskerLeft g)
    (fun X => hg_ff _) (fun X x => hi_ess _ x)
  have whiskerLeft_comp_eq : ∀ {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
      {F G H : LocallyDiscrete D ⥤ᵖ Cat.{0, 1}}
      (P : LocallyDiscrete C ⥤ᵖ LocallyDiscrete D) (s : F ⟶ G) (t : G ⟶ H),
      P.whiskerLeft (s ≫ t) = P.whiskerLeft s ≫ P.whiskerLeft t := by
    intro C D _ _ F G H P s t
    apply strongTrans_ext_heq
    · intro a; rfl
    · intro a b f; rfl
  have hcast_g : ((toPseudofunctor_opOp_comp_unopUnop Z.action.action) ▸
      (toPseudofunctor_opOp_comp_unopUnop X.action.action) ▸
      (opOp _).toPseudofunctor.whiskerLeft
        ((unopUnop _).toPseudofunctor.whiskerLeft g) :
      Z.action.action ⟶ X.action.action) = g := by
    apply strongTrans_ext_heq
    · intro a
      exact eq_of_heq (cast_app_heq _ _ _ a)
    · intro a b f
      exact cast_naturality_heq _ _ _ f
  have hcast_i : ((toPseudofunctor_opOp_comp_unopUnop Y.action.action) ▸
      (toPseudofunctor_opOp_comp_unopUnop X.action.action) ▸
      (opOp _).toPseudofunctor.whiskerLeft
        ((unopUnop _).toPseudofunctor.whiskerLeft i) :
      Y.action.action ⟶ X.action.action) = i := by
    apply strongTrans_ext_heq
    · intro a
      exact eq_of_heq (cast_app_heq _ _ _ a)
    · intro a b f
      exact cast_naturality_heq _ _ _ f
  refine ⟨((toPseudofunctor_opOp_comp_unopUnop Y.action.action) ▸
    (toPseudofunctor_opOp_comp_unopUnop Z.action.action) ▸
    (opOp _).toPseudofunctor.whiskerLeft au : Y.action.action ⟶ Z.action.action), ?_⟩
  have εop : ((opOp _).toPseudofunctor.whiskerLeft
        (au ≫ (unopUnop _).toPseudofunctor.whiskerLeft g)) ≅
      ((opOp _).toPseudofunctor.whiskerLeft ((unopUnop _).toPseudofunctor.whiskerLeft i)) :=
    { hom := (opOp _).toPseudofunctor.whiskerLeft₂ eu.hom
      inv := (opOp _).toPseudofunctor.whiskerLeft₂ eu.inv
      hom_inv_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, eu.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← Pseudofunctor.whiskerLeft₂_comp, eu.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }
  have εcast := cast_iso (toPseudofunctor_opOp_comp_unopUnop Y.action.action)
    (toPseudofunctor_opOp_comp_unopUnop X.action.action) _ _ ⟨εop⟩
  rw [hcast_i] at εcast
  have hLHS : ((toPseudofunctor_opOp_comp_unopUnop Y.action.action) ▸
      (toPseudofunctor_opOp_comp_unopUnop X.action.action) ▸
      (opOp _).toPseudofunctor.whiskerLeft
        (au ≫ (unopUnop _).toPseudofunctor.whiskerLeft g) :
      Y.action.action ⟶ X.action.action)
      = (((toPseudofunctor_opOp_comp_unopUnop Y.action.action) ▸
          (toPseudofunctor_opOp_comp_unopUnop Z.action.action) ▸
          (opOp _).toPseudofunctor.whiskerLeft au :
          Y.action.action ⟶ Z.action.action) ≫ g) := by
    rw [whiskerLeft_comp_eq, cast_comp _ _ _ _ _, hcast_g]
  rw [hLHS] at εcast
  exact εcast

end HodgeAtoms
