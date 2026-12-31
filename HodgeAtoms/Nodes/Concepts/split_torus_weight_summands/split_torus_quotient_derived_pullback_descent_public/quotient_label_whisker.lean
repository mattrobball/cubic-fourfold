module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.CoherentActionTrivialization
public import HodgeAtoms.Nodes.def.stack_layer.coherent_stack_action_quotient
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.Combinatorics.Quiver.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Iso
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia_public.quotientLabelledInertia_exists
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.label_family
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_laws
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_mul
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.cells

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

theorem quotientLabel_unit_whisker {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X : StackInGroupoids.{u} := YOver.X
    let Z : StackInGroupoids.{u} := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P : StackInGroupoids.{u} := (groupSchemeActionProduct T.X YOver).X
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let action := trivialDmStackGroupAction T Y
    let label := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose
    Bicategory.whiskerLeftIso action.unitMap label =
      Iso.refl (action.unitMap ≫ (p ≫ q)) := by
  intro T YOver X Z P q p action label
  apply strongTrans_iso_ext
  intro V y
  rcases V with ⟨⟨V₀⟩⟩
  have hLHS :
      ((Bicategory.whiskerLeftIso action.unitMap label).hom.as.app ⟨op V₀⟩).toNatTrans.app y =
        (label.hom.as.app ⟨op V₀⟩).toNatTrans.app
          ((action.unitMap.app ⟨op V₀⟩).toFunctor.obj y) := by
    rw [Bicategory.whiskerLeftIso_hom]
    change ((Bicategory.whiskerLeft action.unitMap label.hom).as.app ⟨op V₀⟩).toNatTrans.app y = _
    rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    exact Cat.whiskerLeft_app (action.unitMap.app ⟨op V₀⟩) (label.hom.as.app ⟨op V₀⟩) y
  have hRHS :
      ((Iso.refl (action.unitMap ≫ (p ≫ q))).hom.as.app ⟨op V₀⟩).toNatTrans.app y = 𝟙 _ := by
    rw [Iso.refl_hom]
    rfl
  rw [hLHS, hRHS]
  let x : P.toSchPseudofunctor.obj ⟨op V₀⟩ :=
    (action.unitMap.app ⟨op V₀⟩).toFunctor.obj y
  change (label.hom.as.app ⟨op V₀⟩).toNatTrans.app x = 𝟙 _
  let q' := (quotientLabelledInertia_exists T triv Q).choose
  let ρ := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose_spec.choose
  have hspec := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose_spec.choose_spec.2
  let Pgrp := yonedaGrp.obj T
  let J := Pgrp.singleObjSection.toFunctor.toPseudofunctor
  let j' : Y.val ⟶ Q.stack.val :=
    (trivialCoherentAction Pgrp Y.val).restrict ▸
      identityLabelProjection T Q.stack.val ▸ J.whiskerLeft q'
  obtain ⟨Llabel, hLnat, hLq⟩ := exists_trivialActionLabel_family Pgrp Y.val Q.stack.val Y.val Q.stack.val q'
    (trivialCoherentAction Pgrp Y.val).restrict (identityLabelProjection T Q.stack.val) j' rfl
  have hβ : (Over.forget S).IsHomLift (𝟙 V₀) (𝟙 x.snd.1.base) := by
    exact IsHomLift.id (p := Over.forget S) (R := V₀) (a := x.snd.1.base) x.snd.2
  have hgmap := actionGroupPoint_unit (G := T) Y y (𝟙 x.snd.1.base) hβ
  have hg : sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x = 1 := by
    have hop : (𝟙 x.snd.1.base : x.snd.1.base ⟶ x.snd.1.base).op =
        𝟙 (op x.snd.1.base) := rfl
    rw [hop] at hgmap
    have hmid : (yonedaGrp.obj T).map (𝟙 (op x.snd.1.base)) =
        𝟙 ((yonedaGrp.obj T).obj (op x.snd.1.base)) :=
      (yonedaGrp.obj T).map_id (op x.snd.1.base)
    rw [hmid] at hgmap
    have hpt : ∀ z : (yonedaGrp.obj T).obj (op x.snd.1.base),
        (ConcreteCategory.hom (𝟙 ((yonedaGrp.obj T).obj (op x.snd.1.base)))) z = z := by
      intro z
      change (GrpCat.Hom.hom (𝟙 ((yonedaGrp.obj T).obj (op x.snd.1.base)))) z = z
      rw [GrpCat.hom_id]
      rfl
    rw [hpt] at hgmap
    exact hgmap
  let z : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor := ⟨V₀, x.snd⟩
  let m : ((p ≫ q).app ⟨op V₀⟩).toFunctor.obj x ⟶
      ((p ≫ q).app ⟨op V₀⟩).toFunctor.obj x :=
    (Pseudofunctor.StrongTrans.isoApp label ⟨op V₀⟩).hom.toNatTrans.app x
  let target_z : Pseudofunctor.CoGrothendieck Q.stack.val :=
    (sliceExtensionTotalComparison Y.val ⋙ Pseudofunctor.CoGrothendieck.map j').obj z
  let F1obj : Pseudofunctor.CoGrothendieck Q.stack.val :=
    (Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison Q.stack.val).obj z
  let mQ : F1obj ⟶ F1obj := m.val
  have hspecx : HEq
      (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z).fiber
      ((trivialActionLabelIso Pgrp Y.val Q.stack.val q' x.snd.1.base
          (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x) x.snd.1.fiber).hom ≫
        ((Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app
          ((q'.app (J.obj ⟨op x.snd.1.base⟩)).toFunctor.obj x.snd.1.fiber))) :=
    hspec V₀ x
  have idtest :
      𝟙 ((q'.app (J.obj ⟨op x.snd.1.base⟩)).toFunctor.obj x.snd.1.fiber) ≫
      (Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app
        ((q'.app (J.obj ⟨op x.snd.1.base⟩)).toFunctor.obj x.snd.1.fiber) =
      (Q.stack.val.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app
        ((q'.app (J.obj ⟨op x.snd.1.base⟩)).toFunctor.obj x.snd.1.fiber) := by
    rw [Category.id_comp]
  have hℓ1 : (trivialActionLabelIso Pgrp Y.val Q.stack.val q' x.snd.1.base
      (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x) x.snd.1.fiber).hom = 𝟙 _ := by
    rw [hg]
    exact trivialActionLabelIso_one Pgrp Y.val Q.stack.val q' x.snd.1.base x.snd.1.fiber
  rw [hℓ1] at hspecx
  rw [idtest] at hspecx
  let U0 : Over S := x.snd.1.base
  let y0 : Y.val.obj ⟨op U0⟩ := x.snd.1.fiber
  let qObj : Q.stack.val.obj ⟨op U0⟩ := (q'.app (J.obj ⟨op U0⟩)).toFunctor.obj y0
  let jObj : Q.stack.val.obj ⟨op U0⟩ := (j'.app ⟨op U0⟩).toFunctor.obj y0
  have hobj_eq : jObj = qObj :=
    eq_of_heq (hLq U0 1 y0 y0 HEq.rfl).1
  have hfib : HEq (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z).fiber (𝟙 target_z : target_z ⟶ target_z).fiber := by
    have hid : (𝟙 target_z : target_z ⟶ target_z).fiber =
        (Q.stack.val.mapId ⟨op U0⟩).inv.toNatTrans.app jObj := by
      exact Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber target_z
    rw [hid]
    refine HEq.trans hspecx ?_
    have hnat := natTrans_app_heq_of_eq (Q.stack.val.mapId ⟨op U0⟩).inv.toNatTrans hobj_eq
    exact hnat.symm
  have hbase_mQ : mQ.base = 𝟙 F1obj.base := by
    exact fiber_hom_base_eq_id m
  have hconj : ρ.inv.app z ≫ mQ ≫ ρ.hom.app z = 𝟙 target_z := by
    apply coGrothendieck_hom_ext
    · calc
        (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z).base
            = (ρ.inv.app z).base ≫ mQ.base ≫ (ρ.hom.app z).base := by
                simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
        _ = (ρ.inv.app z).base ≫ (𝟙 F1obj.base) ≫ (ρ.hom.app z).base := by rw [hbase_mQ]
        _ = (ρ.inv.app z).base ≫ (ρ.hom.app z).base := by
              rw [Category.id_comp ((ρ.hom.app z).base)]
        _ = ((𝟙 target_z : target_z ⟶ target_z)).base := by
              exact congrArg (fun k : target_z ⟶ target_z => k.base)
                (Iso.inv_hom_id_app ρ z)
    · exact hfib
  have hmQ : mQ = 𝟙 F1obj := by
    have h := congrArg (fun k : target_z ⟶ target_z => ρ.hom.app z ≫ k ≫ ρ.inv.app z) hconj
    have hleft : ρ.hom.app z ≫ (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z) ≫ ρ.inv.app z = mQ := by
      calc
        ρ.hom.app z ≫ (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z) ≫ ρ.inv.app z
            = (ρ.hom.app z ≫ ρ.inv.app z) ≫ mQ ≫ (ρ.hom.app z ≫ ρ.inv.app z) := by
                simp only [Category.assoc]
        _ = 𝟙 F1obj ≫ mQ ≫ 𝟙 F1obj := by rw [Iso.hom_inv_id_app ρ z]
        _ = mQ := by simp
    have hright : ρ.hom.app z ≫ (𝟙 target_z : target_z ⟶ target_z) ≫ ρ.inv.app z = 𝟙 F1obj := by
      calc
        ρ.hom.app z ≫ (𝟙 target_z : target_z ⟶ target_z) ≫ ρ.inv.app z
            = ρ.hom.app z ≫ ρ.inv.app z := by
                rw [Category.id_comp (ρ.inv.app z)]
        _ = 𝟙 F1obj := Iso.hom_inv_id_app ρ z
    calc
      mQ = ρ.hom.app z ≫ (ρ.inv.app z ≫ mQ ≫ ρ.hom.app z) ≫ ρ.inv.app z := hleft.symm
      _ = ρ.hom.app z ≫ (𝟙 target_z : target_z ⟶ target_z) ≫ ρ.inv.app z := h
      _ = 𝟙 F1obj := hright
  have hm : m.val = 𝟙 _ := hmQ
  rw [← Pseudofunctor.StrongTrans.isoApp_hom label ⟨op V₀⟩]
  change m = 𝟙 _
  apply Functor.Fiber.hom_ext
  exact hm

end HodgeAtoms.Stack

