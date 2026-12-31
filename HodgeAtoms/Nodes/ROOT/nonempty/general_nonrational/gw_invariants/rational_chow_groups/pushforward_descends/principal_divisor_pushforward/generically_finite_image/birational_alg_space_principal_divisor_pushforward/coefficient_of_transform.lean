module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem representableOpenImmersion_pullback_closedSubstack
    {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    {U : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack U) Y)
    (hj : representableOpenImmersion _ _ j) :
    ∃ (Z : Scheme.{u}) (ιZ : Z ⟶ U) (_ : AlgebraicGeometry.IsClosedImmersion ιZ)
      (jZ : StackInGroupoids.Hom (schemeStack Z) V.toStack),
      letI : V.objects.IsClosedUnderMapObj := V.isClosedUnderMapObj
      Pseudofunctor.StrongTrans.vcomp jZ (Pseudofunctor.ObjectProperty.ι V.objects) =
        Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) j ∧
      representableOpenImmersion _ _ jZ ∧
      (∀ (S : Scheme.{u}) (u : S ⟶ U),
        V.objects.prop ⟨op S⟩ ((j.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩) →
        ∃! a : S ⟶ Z, a ≫ ιZ = u) := by
  let _ : V.objects.IsClosedUnderMapObj := V.isClosedUnderMapObj
  have discSub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro P b x y f g
    cases f with | mk f =>
    cases g with | mk g =>
    exact congrArg _ (Subsingleton.elim f g)
  let mkHom : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩},
      x.down.as = y.down.as → (x ⟶ y) := fun h => homOfEq _ h
  obtain ⟨_, _, hrepV⟩ := V.isClosedImmersion
  obtain ⟨RV, hRV⟩ := hrepV U j
  have hrepBase : yoneda.relativelyRepresentable RV.toBase := hRV.rep
  let g_id : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
  let Z : Scheme.{u} := hrepBase.pullback g_id
  let ιZ : Z ⟶ U := hrepBase.snd g_id
  have hpbZ : IsPullback (hrepBase.fst g_id) (yoneda.map ιZ) RV.toBase g_id :=
    hrepBase.isPullback g_id
  have hιZ_closed : AlgebraicGeometry.IsClosedImmersion ιZ :=
    hRV.property g_id (hrepBase.fst g_id) ιZ hpbZ
  have _ : IsIso (hrepBase.fst g_id) := hpbZ.isIso_fst_of_isIso
  let eZ : yoneda.obj Z ≅ RV.space := asIso (hrepBase.fst g_id)
  have heZ : eZ.hom ≫ RV.toBase = yoneda.map ιZ := by
    simpa [eZ, g_id] using hpbZ.w
  have hιZ_lift : ∀ (S : Scheme.{u}) (u : S ⟶ U),
      V.objects.prop ⟨op S⟩ ((j.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩) →
      ∃! a : S ⟶ Z, a ≫ ιZ = u := by
    intro S u hu
    let c : Limits.CategoricalPullback
        ((Pseudofunctor.ObjectProperty.ι V.objects).app ⟨op S⟩).toFunctor
        (j.app ⟨op S⟩).toFunctor :=
      ⟨⟨(j.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩, hu⟩, ⟨⟨u⟩⟩, Iso.refl _⟩
    have _ : (RV.equiv (op S)).IsEquivalence := RV.isEquivalence (op S)
    let x_obj := (RV.equiv (op S)).objPreimage c
    let α := (RV.equiv (op S)).objObjPreimageIso c
    have hx : RV.toBase.app (op S) (pt RV.space x_obj) = u :=
      hom_eq (yoneda.obj U) α.hom.snd
    let a : S ⟶ Z := eZ.inv.app (op S) (pt RV.space x_obj)
    have ha : a ≫ ιZ = u := by
      calc a ≫ ιZ
          = (yoneda.map ιZ).app (op S) a := rfl
        _ = (eZ.hom ≫ RV.toBase).app (op S) (eZ.inv.app (op S) (pt RV.space x_obj)) := by
            rw [← heZ]
        _ = RV.toBase.app (op S) ((eZ.inv ≫ eZ.hom).app (op S) (pt RV.space x_obj)) := rfl
        _ = RV.toBase.app (op S) (pt RV.space x_obj) := by simp
        _ = u := hx
    exact ⟨a, ha, fun a' ha' => (cancel_mono ιZ).mp (ha'.trans ha.symm)⟩
  let ιZ_j : StackInGroupoids.Hom (schemeStack Z) Y :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) j
  have hjZ_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack Z).toSchPseudofunctor.obj T),
      V.objects.prop T ((ιZ_j.app T).toFunctor.obj w) := by
    rintro ⟨⟨S⟩⟩ w
    let fS : S ⟶ Z := pt (yoneda.obj Z) w
    let xS : RV.space.obj (op S) := eZ.hom.app (op S) fS
    let cS := (RV.equiv (op S)).obj (show ULift.{u + 1} (Discrete (RV.space.obj (op S))) from ⟨⟨xS⟩⟩)
    have hcS_snd : cS.snd = (show (schemeStack U).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨fS ≫ ιZ⟩⟩) := by
      refine ULift.ext (Discrete.ext ?_)
      change RV.toBase.app (op S) (eZ.hom.app (op S) fS) = fS ≫ ιZ
      change (eZ.hom ≫ RV.toBase).app (op S) fS = (yoneda.map ιZ).app (op S) fS
      rw [heZ]
    have htarget : (ιZ_j.app ⟨op S⟩).toFunctor.obj w = (j.app ⟨op S⟩).toFunctor.obj cS.snd := by
      rw [hcS_snd]
      rfl
    rw [htarget]
    have _ := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact (V.objects.prop ⟨op S⟩).prop_of_iso cS.iso cS.fst.property
  let jZ : StackInGroupoids.Hom (schemeStack Z) V.toStack := V.lift ιZ_j hjZ_mem
  have hjZ_comp : Pseudofunctor.StrongTrans.vcomp jZ (Pseudofunctor.ObjectProperty.ι V.objects) = ιZ_j :=
    V.lift_comp_inclusion ιZ_j hjZ_mem
  have hjZ_open : representableOpenImmersion _ _ jZ := by
    refine ⟨fun S => (schemeStack Z).isGroupoid S, fun S => V.toStack.isGroupoid S, fun T t => ?_⟩
    let t' : StackInGroupoids.Hom (schemeStack T) Y :=
      Pseudofunctor.StrongTrans.vcomp t (Pseudofunctor.ObjectProperty.ι V.objects)
    obtain ⟨-, -, hrepj⟩ := hj
    obtain ⟨Rj, Vj, eRj, hιVj⟩ := hrepj T t'
    have hobj : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor),
        V.objects.prop ⟨b⟩ ((j.app ⟨b⟩).toFunctor.obj c.fst) := fun b c => by
      have _ := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩
      exact (V.objects.prop ⟨b⟩).prop_of_iso c.iso.symm ((t.app ⟨b⟩).toFunctor.obj c.snd).property
    let liftFst : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor),
        b.unop ⟶ Z := fun b c => (hιZ_lift b.unop c.fst.down.as (hobj b c)).choose
    have hliftFst : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor),
        liftFst b c ≫ ιZ = c.fst.down.as := fun b c =>
      (hιZ_lift b.unop c.fst.down.as (hobj b c)).choose_spec.1
    have hliftObjEq : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor),
        ((jZ.app ⟨b⟩).toFunctor.obj (show (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩ from
            ⟨⟨liftFst b c⟩⟩)).obj = (j.app ⟨b⟩).toFunctor.obj c.fst := fun b c =>
      congrArg (j.app ⟨b⟩).toFunctor.obj (ULift.ext (Discrete.ext (hliftFst b c)))
    have heqToHom_lift : ∀ (b : Scheme.{u}ᵒᵖ)
        (c : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor),
        eqToHom (hliftObjEq b c) = (j.app ⟨b⟩).toFunctor.map
          (mkHom (hliftFst b c) : (⟨⟨liftFst b c ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst) := by
      intro b c
      have heq_map : ∀ {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
          eqToHom (congrArg (j.app ⟨b⟩).toFunctor.obj h) =
            (j.app ⟨b⟩).toFunctor.map (mkHom (congrArg (fun z => z.down.as) h) : x ⟶ y) := by
        intro x y h; subst h
        have hid : (mkHom (P := yoneda.obj U) rfl : x ⟶ x) = 𝟙 x := discSub (P := yoneda.obj U) _ _
        rw [eqToHom_refl, hid, CategoryTheory.Functor.map_id]
      exact heq_map (ULift.ext (Discrete.ext (hliftFst b c)))
    let toPB : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun c =>
          ⟨⟨⟨liftFst b c⟩⟩, c.snd, ObjectProperty.isoMk _ (eqToIso (hliftObjEq b c) ≪≫ c.iso)⟩
        map := fun {c₁ c₂} k =>
          have hf : c₁.fst.down.as = c₂.fst.down.as := hom_eq (yoneda.obj U) k.fst
          have ha_eq : liftFst b c₁ = liftFst b c₂ :=
            (cancel_mono ιZ).mp ((hliftFst b c₁).trans (hf.trans (hliftFst b c₂).symm))
          { fst := mkHom ha_eq
            snd := k.snd
            w := by
              apply ObjectProperty.hom_ext
              have hw := k.w
              have hmap_jZ : ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha_eq :
                  (⟨⟨liftFst b c₁⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶ ⟨⟨liftFst b c₂⟩⟩)).hom ≫
                  eqToHom (hliftObjEq b c₂) =
                eqToHom (hliftObjEq b c₁) ≫ (j.app ⟨b⟩).toFunctor.map k.fst := by
                have he1 := heqToHom_lift b c₁
                have he2 := heqToHom_lift b c₂
                erw [he1, he2]
                change (j.app ⟨b⟩).toFunctor.map
                    (mkHom (congrArg (· ≫ ιZ) ha_eq) :
                      (⟨⟨liftFst b c₁ ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) ⟶ ⟨⟨liftFst b c₂ ≫ ιZ⟩⟩) ≫
                    (j.app ⟨b⟩).toFunctor.map (mkHom (hliftFst b c₂) : _ ⟶ c₂.fst) =
                  (j.app ⟨b⟩).toFunctor.map (mkHom (hliftFst b c₁) : _ ⟶ c₁.fst) ≫ (j.app ⟨b⟩).toFunctor.map k.fst
                erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg (j.app ⟨b⟩).toFunctor.map (discSub _ _)
              change ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha_eq)).hom ≫
                  (eqToHom (hliftObjEq b c₂) ≫ c₂.iso.hom) =
                (eqToHom (hliftObjEq b c₁) ≫ c₁.iso.hom) ≫ (t'.app ⟨b⟩).toFunctor.map k.snd
              rw [← Category.assoc, hmap_jZ, Category.assoc, hw, Category.assoc] }
        map_id := fun _ => by ext <;> exact discSub _ _
        map_comp := fun _ _ => by ext <;> exact discSub _ _ }
    let fromPB : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun c => ⟨⟨⟨c.fst.down.as ≫ ιZ⟩⟩, c.snd,
          ⟨c.iso.hom.hom, c.iso.inv.hom, congrArg (·.hom) c.iso.hom_inv_id,
            congrArg (·.hom) c.iso.inv_hom_id⟩⟩
        map := fun {c₁ c₂} k =>
          { fst := mkHom (congrArg (· ≫ ιZ) (hom_eq (yoneda.obj Z) k.fst))
            snd := k.snd
            w := by
              have hw := congrArg (·.hom) k.w
              have hhom : ((jZ.app ⟨b⟩).toFunctor.map k.fst).hom =
                  (j.app ⟨b⟩).toFunctor.map
                    (mkHom (congrArg (· ≫ ιZ) (hom_eq (yoneda.obj Z) k.fst)) :
                      (⟨⟨c₁.fst.down.as ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) ⟶
                        ⟨⟨c₂.fst.down.as ≫ ιZ⟩⟩) := by
                have hkf : k.fst = mkHom (hom_eq (yoneda.obj Z) k.fst) := discSub _ _
                rw [hkf]; rfl
              rw [← hhom]
              exact hw }
        map_id := fun _ => by ext <;> exact discSub _ _
        map_comp := fun _ _ => by ext <;> exact discSub _ _ }
    have htoPB_equiv : ∀ b : Scheme.{u}ᵒᵖ, (toPB b).IsEquivalence := fun b => by
      refine Functor.isEquivalence_of_iso (F := (CategoryTheory.Equivalence.mk (toPB b) (fromPB b)
        (NatIso.ofComponents (fun c =>
          have hc : liftFst b c ≫ ιZ = c.fst.down.as := hliftFst b c
          have heq_f : eqToHom (hliftObjEq b c) = (j.app ⟨b⟩).toFunctor.map
              (mkHom hc : (⟨⟨liftFst b c ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst) :=
            heqToHom_lift b c
          { hom := { fst := mkHom hc.symm, snd := 𝟙 _, w := by
                      change (j.app ⟨b⟩).toFunctor.map (mkHom hc.symm : c.fst ⟶ ⟨⟨liftFst b c ≫ ιZ⟩⟩) ≫
                          (eqToHom (hliftObjEq b c) ≫ c.iso.hom) =
                        c.iso.hom ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 _)
                      erw [heq_f, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
                        discSub (mkHom hc.symm ≫ mkHom hc) (𝟙 _), CategoryTheory.Functor.map_id,
                        CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
            inv := { fst := mkHom hc, snd := 𝟙 _, w := by
                      change (j.app ⟨b⟩).toFunctor.map (mkHom hc : ⟨⟨liftFst b c ≫ ιZ⟩⟩ ⟶ c.fst) ≫ c.iso.hom =
                        (eqToHom (hliftObjEq b c) ≫ c.iso.hom) ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 _)
                      erw [heq_f, CategoryTheory.Functor.map_id, Category.comp_id]; rfl }
            hom_inv_id := by ext <;> exact discSub _ _
            inv_hom_id := by ext <;> exact discSub _ _ })
          (fun _ => by ext <;> exact discSub _ _))
        (NatIso.ofComponents (fun c =>
          have ha : liftFst b ((fromPB b).obj c) = c.fst.down.as :=
            (cancel_mono ιZ).mp (hliftFst b ((fromPB b).obj c))
          have heq_f : eqToHom (hliftObjEq b ((fromPB b).obj c)) =
              ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha :
                (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst)).hom := by
            erw [heqToHom_lift b ((fromPB b).obj c)]
            exact congrArg (j.app ⟨b⟩).toFunctor.map (discSub _ _)
          { hom := { fst := mkHom ha, snd := 𝟙 _, w := by
                      apply ObjectProperty.hom_ext
                      change ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha :
                            (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst)).hom ≫
                          c.iso.hom.hom =
                        (eqToHom (hliftObjEq b ((fromPB b).obj c)) ≫ c.iso.hom.hom) ≫
                          (t'.app ⟨b⟩).toFunctor.map (𝟙 _)
                      erw [heq_f, CategoryTheory.Functor.map_id, Category.comp_id]; rfl }
            inv := { fst := mkHom ha.symm, snd := 𝟙 _, w := by
                      apply ObjectProperty.hom_ext
                      change ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha.symm :
                            c.fst ⟶ (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩))).hom ≫
                          (eqToHom (hliftObjEq b ((fromPB b).obj c)) ≫ c.iso.hom.hom) =
                        c.iso.hom.hom ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 _)
                      erw [heq_f, ← Category.assoc]
                      have hL : ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha.symm :
                            c.fst ⟶ (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩))).hom ≫
                          ((jZ.app ⟨b⟩).toFunctor.map (mkHom ha :
                            (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst)).hom = 𝟙 _ := by
                        have hcomp : (jZ.app ⟨b⟩).toFunctor.map (mkHom ha.symm :
                              c.fst ⟶ (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩)) ≫
                            (jZ.app ⟨b⟩).toFunctor.map (mkHom ha :
                              (⟨⟨liftFst b ((fromPB b).obj c)⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst) = 𝟙 _ := by
                          erw [← CategoryTheory.Functor.map_comp,
                            discSub (P := yoneda.obj Z) (mkHom ha.symm ≫ mkHom ha) (𝟙 _), CategoryTheory.Functor.map_id]
                        exact congrArg (·.hom) hcomp
                      erw [hL, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] }
            hom_inv_id := by ext <;> exact discSub _ _
            inv_hom_id := by ext <;> exact discSub _ _ })
          (fun _ => by ext <;> exact discSub _ _))).functor) (Iso.refl _)
    have twoFP_iso : ∀ {F₁ F₂ G : SchPseudofunctor.{u}} (f₁ : F₁.StrongTrans G)
        (f₂ : F₂.StrongTrans G) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
        (c : Limits.CategoricalPullback (f₁.app ⟨b⟩).toFunctor (f₂.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ f₂ u).obj c).iso.hom =
          (f₁.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (G.map u.toLoc).toFunctor.map c.iso.hom ≫
            (f₂.naturality u.toLoc).inv.toNatTrans.app c.snd := by
      intro F₁ F₂ G f₁ f₂ b b' u c
      rfl
    have vcomp_nat_hom : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}}
        (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃) {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
        (x : F₁.obj a),
        ((η.vcomp θ).naturality f).hom.toNatTrans.app x =
          (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
            (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
      intro F₁ F₂ F₃ η θ a b f x
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    let R' : SpaceRep jZ t :=
      { space := Rj.space
        isAlgebraicSpace := Rj.isAlgebraicSpace
        equiv := fun b => Rj.equiv b ⋙ toPB b
        isEquivalence := fun b =>
          have _ := Rj.isEquivalence b
          have _ := htoPB_equiv b
          inferInstance
        naturality := fun {b b'} w =>
          NatIso.ofComponents (fun x => by
            let e1 := (Rj.naturality w).app x
            let c₁ := (Rj.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rj.space).map w.toLoc).toFunctor.obj x)
            let c₂ := (Rj.equiv b).obj x
            have h1 : liftFst b' c₁ ≫ ιZ = (w.unop ≫ liftFst b c₂) ≫ ιZ := by
              rw [hliftFst b' c₁, Category.assoc, hliftFst b c₂]
              exact hom_eq (yoneda.obj U) e1.hom.fst
            have hf : liftFst b' c₁ = w.unop ≫ liftFst b c₂ := (cancel_mono ιZ).mp h1
            have hs : c₁.snd.down.as = w.unop ≫ c₂.snd.down.as := hom_eq (yoneda.obj T) e1.hom.snd
            have hnat_jZ : ∀ (a : b.unop ⟶ Z),
                ((jZ.naturality w.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩).hom =
                  (j.naturality w.toLoc).hom.toNatTrans.app ⟨⟨a ≫ ιZ⟩⟩ := fun a => by
              change ((ιZ_j.naturality w.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩) = _
              dsimp only [ιZ_j]
              erw [vcomp_nat_hom]
              have hid : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)).naturality
                  w.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩) = 𝟙 _ := discSub (P := yoneda.obj U) _ _
              erw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
              rfl
            have hw_eq : ((jZ.app ⟨b'⟩).toFunctor.map (mkHom hf :
                    (⟨⟨liftFst b' c₁⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                      ⟨⟨w.unop ≫ liftFst b c₂⟩⟩) ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom).hom =
                (((toPB b').obj c₁).iso.hom ≫
                  (t.app ⟨b'⟩).toFunctor.map (mkHom hs :
                    c₁.snd ⟶ ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.snd)).hom := by
              have he1w : (j.app ⟨b'⟩).toFunctor.map (mkHom (hom_eq (yoneda.obj U) e1.hom.fst) :
                      c₁.fst ⟶ ((schemeStack U).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.fst) ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j t' w).obj c₂).iso.hom =
                  c₁.iso.hom ≫ (t'.app ⟨b'⟩).toFunctor.map (mkHom hs :
                    c₁.snd ⟶ ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.snd) := by
                have h := e1.hom.w
                have hfst_eq : e1.hom.fst = mkHom (hom_eq (yoneda.obj U) e1.hom.fst) := discSub _ _
                have hsnd_eq : e1.hom.snd = mkHom hs := discSub _ _
                rw [hfst_eq, hsnd_eq] at h
                exact h
              have hfp1 := twoFP_iso jZ t w ((toPB b).obj c₂)
              have hfp2 := twoFP_iso j t' w c₂
              rw [hfp2] at he1w
              change ((jZ.app ⟨b'⟩).toFunctor.map (mkHom hf :
                      (⟨⟨liftFst b' c₁⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                        ⟨⟨w.unop ≫ liftFst b c₂⟩⟩)).hom ≫
                    (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom).hom =
                  (((toPB b').obj c₁).iso.hom).hom ≫
                    ((t.app ⟨b'⟩).toFunctor.map (mkHom hs :
                      c₁.snd ⟶ ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.snd)).hom
              rw [show (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom).hom =
                    ((jZ.naturality w.toLoc).hom.toNatTrans.app ⟨⟨liftFst b c₂⟩⟩).hom ≫
                    (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hliftObjEq b c₂) ≫ c₂.iso.hom) ≫
                    ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom from congrArg (·.hom) hfp1]
              have ht'_inv : (t'.naturality w.toLoc).inv.toNatTrans.app c₂.snd =
                  ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom := by
                have hhom : (t'.naturality w.toLoc).hom.toNatTrans.app c₂.snd =
                    ((t.naturality w.toLoc).hom.toNatTrans.app c₂.snd).hom := by
                  dsimp only [t']
                  erw [vcomp_nat_hom]
                  exact Category.comp_id _
                have h1 : (t'.naturality w.toLoc).hom.toNatTrans.app c₂.snd ≫
                    (t'.naturality w.toLoc).inv.toNatTrans.app c₂.snd = 𝟙 _ :=
                  congrArg (fun τ => τ.toNatTrans.app c₂.snd) (t'.naturality w.toLoc).hom_inv_id
                have h2 : ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom ≫
                    ((t.naturality w.toLoc).hom.toNatTrans.app c₂.snd).hom = 𝟙 _ :=
                  congrArg (fun τ => (τ.toNatTrans.app c₂.snd).hom) (t.naturality w.toLoc).inv_hom_id
                rw [hhom] at h1
                have h3 : ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom ≫
                    ((t.naturality w.toLoc).hom.toNatTrans.app c₂.snd).hom ≫
                    (t'.naturality w.toLoc).inv.toNatTrans.app c₂.snd =
                  ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom := by
                  erw [h1, Category.comp_id]
                have h4 : (((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom ≫
                    ((t.naturality w.toLoc).hom.toNatTrans.app c₂.snd).hom) ≫
                    (t'.naturality w.toLoc).inv.toNatTrans.app c₂.snd =
                  (t'.naturality w.toLoc).inv.toNatTrans.app c₂.snd := by
                  erw [h2, Category.id_comp]
                exact h4.symm.trans ((Category.assoc _ _ _).trans h3)
              rw [ht'_inv] at he1w
              change (j.app ⟨b'⟩).toFunctor.map (mkHom (congrArg (· ≫ ιZ) hf) :
                    (⟨⟨liftFst b' c₁ ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                      ⟨⟨(w.unop ≫ liftFst b c₂) ≫ ιZ⟩⟩) ≫
                  ((jZ.naturality w.toLoc).hom.toNatTrans.app ⟨⟨liftFst b c₂⟩⟩).hom ≫
                  (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hliftObjEq b c₂) ≫ c₂.iso.hom) ≫
                  ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom =
                (eqToHom (hliftObjEq b' c₁) ≫ c₁.iso.hom) ≫
                  (t'.app ⟨b'⟩).toFunctor.map (mkHom hs)
              rw [hnat_jZ, CategoryTheory.Functor.map_comp]
              let mhfU : (⟨⟨liftFst b' c₁ ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                  ⟨⟨(w.unop ≫ liftFst b c₂) ≫ ιZ⟩⟩ := mkHom (congrArg (· ≫ ιZ) hf)
              let me1U : c₁.fst ⟶ ((schemeStack U).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.fst :=
                mkHom (hom_eq (yoneda.obj U) e1.hom.fst)
              have hnat_j : (j.app ⟨b'⟩).toFunctor.map mhfU ≫
                  (j.naturality w.toLoc).hom.toNatTrans.app ⟨⟨liftFst b c₂ ≫ ιZ⟩⟩ ≫
                  (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hliftObjEq b c₂)) =
                  eqToHom (hliftObjEq b' c₁) ≫
                    (j.app ⟨b'⟩).toFunctor.map me1U ≫
                    (j.naturality w.toLoc).hom.toNatTrans.app c₂.fst := by
                erw [heqToHom_lift b' c₁, heqToHom_lift b c₂]
                have hnat := (j.naturality w.toLoc).hom.toNatTrans.naturality
                  (mkHom (hliftFst b c₂) :
                    (⟨⟨liftFst b c₂ ≫ ιZ⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) ⟶ c₂.fst)
                dsimp at hnat ⊢
                erw [← hnat, ← Category.assoc, ← Category.assoc]
                erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg (fun k => (j.app ⟨b'⟩).toFunctor.map k ≫ _) (discSub _ _)
              have hstep1 : (j.app ⟨b'⟩).toFunctor.map mhfU ≫
                    (j.naturality w.toLoc).hom.toNatTrans.app ⟨⟨liftFst b c₂ ≫ ιZ⟩⟩ ≫
                    (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hliftObjEq b c₂)) ≫
                    (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map c₂.iso.hom ≫
                    ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom =
                  eqToHom (hliftObjEq b' c₁) ≫
                    (j.app ⟨b'⟩).toFunctor.map me1U ≫
                    (j.naturality w.toLoc).hom.toNatTrans.app c₂.fst ≫
                    (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map c₂.iso.hom ≫
                    ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom :=
                (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map c₂.iso.hom ≫
                    ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom) hnat_j).trans
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
              have hstep2 : eqToHom (hliftObjEq b' c₁) ≫
                    (j.app ⟨b'⟩).toFunctor.map me1U ≫
                    (j.naturality w.toLoc).hom.toNatTrans.app c₂.fst ≫
                    (Y.toSchPseudofunctor.map w.toLoc).toFunctor.map c₂.iso.hom ≫
                    ((t.naturality w.toLoc).inv.toNatTrans.app c₂.snd).hom =
                  eqToHom (hliftObjEq b' c₁) ≫
                    c₁.iso.hom ≫ (t'.app ⟨b'⟩).toFunctor.map (mkHom hs) :=
                congrArg (eqToHom (hliftObjEq b' c₁) ≫ ·) he1w
              exact (congrArg (fun k => (j.app ⟨b'⟩).toFunctor.map mhfU ≫
                (j.naturality w.toLoc).hom.toNatTrans.app ⟨⟨liftFst b c₂ ≫ ιZ⟩⟩ ≫ k)
                (Category.assoc _ _ _)).trans (hstep1.trans (hstep2.trans (Category.assoc _ _ _).symm))
            let homPB : (Rj.equiv b' ⋙ toPB b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rj.space).map w.toLoc).toFunctor.obj x) ⟶
                ((Rj.equiv b ⋙ toPB b) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj x :=
              { fst := mkHom hf
                snd := mkHom hs
                w := ObjectProperty.hom_ext _ hw_eq }
            have hiso_hom : IsIso homPB := by
              let mf : (⟨⟨liftFst b' c₁⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                  ⟨⟨w.unop ≫ liftFst b c₂⟩⟩ := mkHom hf
              let mf' : (⟨⟨w.unop ≫ liftFst b c₂⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b'⟩) ⟶
                  ⟨⟨liftFst b' c₁⟩⟩ := mkHom hf.symm
              let ms : c₁.snd ⟶ ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.snd := mkHom hs
              let ms' : ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj c₂.snd ⟶ c₁.snd := mkHom hs.symm
              have hw_v : (jZ.app ⟨b'⟩).toFunctor.map mf ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom =
                  ((toPB b').obj c₁).iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map ms :=
                ObjectProperty.hom_ext _ hw_eq
              have hinv_w : (jZ.app ⟨b'⟩).toFunctor.map mf' ≫ ((toPB b').obj c₁).iso.hom =
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map ms' := by
                have hL : (jZ.app ⟨b'⟩).toFunctor.map mf' ≫ (jZ.app ⟨b'⟩).toFunctor.map mf = 𝟙 _ := by
                  erw [← CategoryTheory.Functor.map_comp,
                    discSub (P := yoneda.obj Z) (mf' ≫ mf) (𝟙 _), CategoryTheory.Functor.map_id]
                have hR : (t.app ⟨b'⟩).toFunctor.map ms ≫ (t.app ⟨b'⟩).toFunctor.map ms' = 𝟙 _ := by
                  erw [← CategoryTheory.Functor.map_comp,
                    discSub (P := yoneda.obj T) (ms ≫ ms') (𝟙 _), CategoryTheory.Functor.map_id]
                have h1 := congrArg (fun k => (jZ.app ⟨b'⟩).toFunctor.map mf' ≫ k ≫
                  (t.app ⟨b'⟩).toFunctor.map ms') hw_v
                have hLHS : (jZ.app ⟨b'⟩).toFunctor.map mf' ≫
                    ((jZ.app ⟨b'⟩).toFunctor.map mf ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom) ≫
                    (t.app ⟨b'⟩).toFunctor.map ms' =
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ t w).obj ((toPB b).obj c₂)).iso.hom ≫
                    (t.app ⟨b'⟩).toFunctor.map ms' :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (t.app ⟨b'⟩).toFunctor.map ms')
                    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL).trans (Category.id_comp _))))
                have hRHS : (jZ.app ⟨b'⟩).toFunctor.map mf' ≫
                    (((toPB b').obj c₁).iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map ms) ≫
                    (t.app ⟨b'⟩).toFunctor.map ms' =
                    (jZ.app ⟨b'⟩).toFunctor.map mf' ≫ ((toPB b').obj c₁).iso.hom :=
                  congrArg ((jZ.app ⟨b'⟩).toFunctor.map mf' ≫ ·)
                    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hR).trans (Category.comp_id _)))
                exact hRHS.symm.trans (h1.symm.trans hLHS)
              exact ⟨{ fst := mf'
                       snd := ms'
                       w := hinv_w },
                by ext <;> exact discSub _ _, by ext <;> exact discSub _ _⟩
            exact @asIso _ _ _ _ homPB hiso_hom)
            (fun _ => by ext <;> exact discSub _ _) }
    refine ⟨R', Vj, eRj, ?_⟩
    have htoBase : R'.toBase = Rj.toBase := rfl
    rw [htoBase]
    exact hιVj
  exact ⟨Z, ιZ, hιZ_closed, jZ, hjZ_comp, hjZ_open, hιZ_lift⟩

private theorem isReduced_of_representableOpenImmersion_integralClosedSubstack
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack Y) {Z : Scheme.{u}}
    (jZ : StackInGroupoids.Hom (schemeStack Z) V.W.toStack)
    (hjZ : representableOpenImmersion _ _ jZ) :
    AlgebraicGeometry.IsReduced Z := by
  have discSub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro P b x y f g
    cases f with | mk f =>
    cases g with | mk g =>
    exact congrArg _ (Subsingleton.elim f g)
  obtain ⟨U_at, p_at, hp_et, hp_surj⟩ := V.etaleAtlas_exists
  have _ : AlgebraicGeometry.IsReduced U_at := V.etaleAtlases_reduced U_at p_at hp_et hp_surj
  obtain ⟨-, -, hrep_jZ⟩ := hjZ
  obtain ⟨R_at, W_at, e_at, hι_at⟩ := hrep_jZ U_at p_at
  let ι_at : W_at ⟶ U_at := yoneda.preimage (e_at.inv ≫ R_at.toBase)
  have _ : IsOpenImmersion ι_at := hι_at
  have _ : AlgebraicGeometry.IsReduced W_at := isReduced_of_isOpenImmersion ι_at
  let r0 : R_at.space.obj (op W_at) := e_at.inv.app (op W_at) (𝟙 W_at)
  let q_at : W_at ⟶ Z := ((R_at.equiv (op W_at)).obj ⟨⟨r0⟩⟩).fst.down.as
  have hq_app : ∀ (b : Scheme.{u}ᵒᵖ) (w : b.unop ⟶ W_at),
      ((R_at.equiv b).obj ⟨⟨e_at.inv.app b w⟩⟩).fst.down.as = w ≫ q_at := by
    intro b w
    have hnat := (R_at.naturality w.op).app (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_at.space).obj ⟨op W_at⟩ from ⟨⟨r0⟩⟩)
    have hrw : R_at.space.map w.op r0 = e_at.inv.app b w := by
      have h := NatTrans.naturality_apply e_at.inv w.op (𝟙 W_at)
      simpa [r0] using h.symm
    have h1 : ((R_at.equiv b).obj ⟨⟨R_at.space.map w.op r0⟩⟩).fst.down.as = w ≫ q_at :=
      hom_eq (yoneda.obj Z) hnat.hom.fst
    rwa [hrw] at h1
  have swapIso : ∀ (R₁ : SpaceRep p_at jZ),
      ∃ e : R₁.space ≅ yoneda.obj W_at, e.hom ≫ yoneda.map q_at = R₁.toBase := by
    intro R₁
    let swap : ∀ (b : Scheme.{u}ᵒᵖ),
        Limits.CategoricalPullback (p_at.app ⟨b⟩).toFunctor (jZ.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (jZ.app ⟨b⟩).toFunctor (p_at.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
        map := fun {c₁ c₂} k =>
          { fst := k.snd, snd := k.fst
            w := by
              have hw := k.w
              change (jZ.app ⟨b⟩).toFunctor.map k.snd ≫ c₂.iso.inv =
                c₁.iso.inv ≫ (p_at.app ⟨b⟩).toFunctor.map k.fst
              rw [Iso.comp_inv_eq, Category.assoc, hw, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
        map_id := fun _ => by ext <;> exact discSub _ _
        map_comp := fun _ _ => by ext <;> exact discSub _ _ }
    let unswap : ∀ (b : Scheme.{u}ᵒᵖ),
        Limits.CategoricalPullback (jZ.app ⟨b⟩).toFunctor (p_at.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (p_at.app ⟨b⟩).toFunctor (jZ.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
        map := fun {c₁ c₂} k =>
          { fst := k.snd, snd := k.fst
            w := by
              have hw := k.w
              change (p_at.app ⟨b⟩).toFunctor.map k.snd ≫ c₂.iso.inv =
                c₁.iso.inv ≫ (jZ.app ⟨b⟩).toFunctor.map k.fst
              rw [Iso.comp_inv_eq, Category.assoc, hw, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
        map_id := fun _ => by ext <;> exact discSub _ _
        map_comp := fun _ _ => by ext <;> exact discSub _ _ }
    let toW : ∀ (b : Scheme.{u}ᵒᵖ), R₁.space.obj b → (b.unop ⟶ W_at) := fun b x =>
      have _ := R_at.isEquivalence b
      e_at.hom.app b (pt R_at.space ((R_at.equiv b).objPreimage ((swap b).obj ((R₁.equiv b).obj ⟨⟨x⟩⟩))))
    let fromW : ∀ (b : Scheme.{u}ᵒᵖ), (b.unop ⟶ W_at) → R₁.space.obj b := fun b w =>
      have _ := R₁.isEquivalence b
      pt R₁.space ((R₁.equiv b).objPreimage ((unswap b).obj ((R_at.equiv b).obj ⟨⟨e_at.inv.app b w⟩⟩)))
    have htoW_char : ∀ (b : Scheme.{u}ᵒᵖ) (x : R₁.space.obj b),
        Nonempty ((R_at.equiv b).obj ⟨⟨e_at.inv.app b (toW b x)⟩⟩ ≅
          (swap b).obj ((R₁.equiv b).obj ⟨⟨x⟩⟩)) := fun b x => by
      have _ := R_at.isEquivalence b
      have hinv : e_at.inv.app b (toW b x) =
          pt R_at.space ((R_at.equiv b).objPreimage ((swap b).obj ((R₁.equiv b).obj ⟨⟨x⟩⟩))) := by
        dsimp [toW]
        exact congrFun (congrArg (fun τ => τ.app b) e_at.hom_inv_id) _
      rw [hinv]
      exact ⟨(R_at.equiv b).objObjPreimageIso _⟩
    have hfromW_char : ∀ (b : Scheme.{u}ᵒᵖ) (w : b.unop ⟶ W_at),
        Nonempty ((swap b).obj ((R₁.equiv b).obj ⟨⟨fromW b w⟩⟩) ≅
          (R_at.equiv b).obj ⟨⟨e_at.inv.app b w⟩⟩) := fun b w => by
      have _ := R₁.isEquivalence b
      have he := (R₁.equiv b).objObjPreimageIso ((unswap b).obj ((R_at.equiv b).obj ⟨⟨e_at.inv.app b w⟩⟩))
      exact ⟨(swap b).mapIso he⟩
    have huniq_W : ∀ (b : Scheme.{u}ᵒᵖ) (w₁ w₂ : b.unop ⟶ W_at),
        Nonempty ((R_at.equiv b).obj ⟨⟨e_at.inv.app b w₁⟩⟩ ≅
          (R_at.equiv b).obj ⟨⟨e_at.inv.app b w₂⟩⟩) → w₁ = w₂ := by
      intro b w₁ w₂ ⟨e⟩
      have _ := R_at.isEquivalence b
      have h := (R_at.equiv b).preimage e.hom
      have heq : e_at.inv.app b w₁ = e_at.inv.app b w₂ := hom_eq R_at.space h
      have h1 := congrArg (e_at.hom.app b) heq
      have ha : e_at.hom.app b (e_at.inv.app b w₁) = w₁ :=
        congrFun (congrArg (fun τ => τ.app b) e_at.inv_hom_id) w₁
      have hb : e_at.hom.app b (e_at.inv.app b w₂) = w₂ :=
        congrFun (congrArg (fun τ => τ.app b) e_at.inv_hom_id) w₂
      exact ha.symm.trans (h1.trans hb)
    have huniq_R₁ : ∀ (b : Scheme.{u}ᵒᵖ) (x₁ x₂ : R₁.space.obj b),
        Nonempty ((R₁.equiv b).obj ⟨⟨x₁⟩⟩ ≅ (R₁.equiv b).obj ⟨⟨x₂⟩⟩) → x₁ = x₂ := by
      intro b x₁ x₂ ⟨e⟩
      have _ := R₁.isEquivalence b
      exact hom_eq R₁.space ((R₁.equiv b).preimage e.hom)
    let homNT : R₁.space ⟶ yoneda.obj W_at :=
      { app := fun b => TypeCat.ofHom (toW b)
        naturality := fun {b b'} u => by
          ext x
          apply huniq_W b'
          obtain ⟨e1⟩ := htoW_char b' (R₁.space.map u x)
          obtain ⟨e2⟩ := htoW_char b x
          have hnat1 := (R₁.naturality u).app ⟨⟨x⟩⟩
          have hnat2 := (R_at.naturality u).app ⟨⟨e_at.inv.app b (toW b x)⟩⟩
          have hrw : R_at.space.map u (e_at.inv.app b (toW b x)) =
              e_at.inv.app b' (u.unop ≫ toW b x) :=
            (NatTrans.naturality_apply e_at.inv u (toW b x)).symm
          have hswap_nat : ∀ (c : Limits.CategoricalPullback (p_at.app ⟨b⟩).toFunctor (jZ.app ⟨b⟩).toFunctor),
              (swap b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).obj ((swap b).obj c) := fun c =>
            have hw_hom : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).obj ((swap b).obj c)).iso.hom =
                ((swap b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c)).iso.hom := by
              have hinv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c).iso.hom ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).obj ((swap b).obj c)).iso.hom = 𝟙 _ := by
                have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c).iso.hom =
                    (p_at.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                    (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                    (jZ.naturality u.toLoc).inv.toNatTrans.app c.snd := by
                  rfl
                have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).obj ((swap b).obj c)).iso.hom =
                    (jZ.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
                    (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.inv ≫
                    (p_at.naturality u.toLoc).inv.toNatTrans.app c.fst := by
                  rfl
                have hcomp_id : ((p_at.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                    (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                    (jZ.naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
                    ((jZ.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
                    (V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.inv ≫
                    (p_at.naturality u.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _ := by
                  have hnj : (jZ.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
                      (jZ.naturality u.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
                    congrArg (fun τ => τ.toNatTrans.app c.snd) (jZ.naturality u.toLoc).inv_hom_id
                  have hnp : (p_at.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                      (p_at.naturality u.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ :=
                    congrArg (fun τ => τ.toNatTrans.app c.fst) (p_at.naturality u.toLoc).hom_inv_id
                  simp only [Category.assoc]
                  rw [← Category.assoc ((jZ.naturality u.toLoc).inv.toNatTrans.app c.snd), hnj, Category.id_comp]
                  rw [← Category.assoc ((V.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom),
                    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
                  exact hnp
                rw [h1, h2]
                exact hcomp_id
              have h3 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).obj ((swap b).obj c)).iso.hom =
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c).iso.inv := by
                have h4 := congrArg (fun k => ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_at jZ u).obj c).iso.inv ≫ k) hinv
                erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] at h4
                exact h4
              exact h3
            { hom := { fst := 𝟙 _, snd := 𝟙 _, w := by
                        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                          Category.id_comp, Category.comp_id]
                        exact hw_hom }
              inv := { fst := 𝟙 _, snd := 𝟙 _, w := by
                        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                          Category.id_comp, Category.comp_id]
                        exact hw_hom.symm }
              hom_inv_id := by ext <;> exact discSub _ _
              inv_hom_id := by ext <;> exact discSub _ _ }
          refine ⟨e1 ≪≫ (swap b').mapIso hnat1 ≪≫ hswap_nat _ ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} jZ p_at u).mapIso e2.symm ≪≫ hnat2.symm ≪≫ eqToIso ?_⟩
          exact congrArg (fun r => (R_at.equiv b').obj ⟨⟨r⟩⟩) hrw }
    let invNT : yoneda.obj W_at ⟶ R₁.space :=
      { app := fun b => TypeCat.ofHom (fromW b)
        naturality := fun {b b'} u => by
          ext w
          apply huniq_R₁ b'
          have h1 : toW b' (fromW b' (u.unop ≫ w)) = u.unop ≫ w := by
            apply huniq_W b'
            obtain ⟨ea⟩ := htoW_char b' (fromW b' (u.unop ≫ w))
            obtain ⟨eb⟩ := hfromW_char b' (u.unop ≫ w)
            exact ⟨ea ≪≫ eb⟩
          have h2 : toW b' (R₁.space.map u (fromW b w)) = u.unop ≫ w := by
            have hnat := NatTrans.naturality_apply homNT u (fromW b w)
            change toW b' (R₁.space.map u (fromW b w)) = u.unop ≫ toW b (fromW b w) at hnat
            rw [hnat]
            congr 1
            apply huniq_W b
            obtain ⟨ea⟩ := htoW_char b (fromW b w)
            obtain ⟨eb⟩ := hfromW_char b w
            exact ⟨ea ≪≫ eb⟩
          obtain ⟨ea⟩ := htoW_char b' (fromW b' (u.unop ≫ w))
          obtain ⟨eb⟩ := htoW_char b' (R₁.space.map u (fromW b w))
          have he : (swap b').obj ((R₁.equiv b').obj ⟨⟨fromW b' (u.unop ≫ w)⟩⟩) ≅
              (swap b').obj ((R₁.equiv b').obj ⟨⟨R₁.space.map u (fromW b w)⟩⟩) :=
            ea.symm ≪≫ eqToIso (by rw [h1, h2]) ≪≫ eb
          exact ⟨(unswap b').mapIso he⟩ }
    let e : R₁.space ≅ yoneda.obj W_at :=
      { hom := homNT, inv := invNT
        hom_inv_id := by
          ext b x
          apply huniq_R₁ b
          obtain ⟨ea⟩ := htoW_char b x
          obtain ⟨eb⟩ := hfromW_char b (toW b x)
          exact ⟨(unswap b).mapIso (eb ≪≫ ea)⟩
        inv_hom_id := by
          ext b w
          apply huniq_W b
          obtain ⟨ea⟩ := htoW_char b (fromW b w)
          obtain ⟨eb⟩ := hfromW_char b w
          exact ⟨ea ≪≫ eb⟩ }
    refine ⟨e, ?_⟩
    ext b x
    change toW b x ≫ q_at = R₁.toBase.app b x
    rw [← hq_app b (toW b x)]
    obtain ⟨ec⟩ := htoW_char b x
    exact hom_eq (yoneda.obj Z) ec.hom.fst
  obtain ⟨-, -, hrep_et⟩ := hp_et
  obtain ⟨R_et, hR_et⟩ := hrep_et Z jZ
  obtain ⟨e_et, he_et⟩ := swapIso R_et
  have hq_et : Etale q_at := by
    rw [← holdsViaSome_etale_iff_scheme_etale_component]
    obtain ⟨π, hπ⟩ := hR_et
    refine ⟨⟨π.U, π.a ≫ e_et.hom, ?_⟩, ?_⟩
    · have preshIso : ∀ (P : MorphismProperty Scheme.{u})
          {F G H : SchemePresheaf.{u}} (f : F ⟶ G) (e : G ≅ H),
          MorphismProperty.presheaf P f → MorphismProperty.presheaf P (f ≫ e.hom) := by
        intro P F G H f e hf
        have hrep : yoneda.relativelyRepresentable (f ≫ e.hom) := fun {T} g =>
          let pb := hf.rep.isPullback (g ≫ e.inv)
          ⟨hf.rep.pullback (g ≫ e.inv), hf.rep.snd (g ≫ e.inv), hf.rep.fst (g ≫ e.inv),
            { w := by
                have hw := congrArg (· ≫ e.hom) pb.w
                simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hw
              isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
                (fun s => pb.lift s.fst s.snd (by
                  have hc := congrArg (· ≫ e.inv) s.condition
                  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc))
                (fun s => pb.lift_fst _ _ _)
                (fun s => pb.lift_snd _ _ _)
                (fun s m hm1 hm2 => pb.hom_ext (hm1.trans (pb.lift_fst _ _ _).symm)
                  (hm2.trans (pb.lift_snd _ _ _).symm))⟩ }⟩
        refine ⟨hrep, ?_⟩
        intro X' T g p₁ p₂ hpb
        exact hf.property (g ≫ e.inv) p₁ p₂
          { w := by
              have hw := congrArg (· ≫ e.inv) hpb.w
              simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hw
            isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
              (fun s => hpb.lift s.fst s.snd (by
                have hc := congrArg (· ≫ e.hom) s.condition
                simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc))
              (fun s => hpb.lift_fst _ _ _)
              (fun s => hpb.lift_snd _ _ _)
              (fun s m hm1 hm2 => hpb.hom_ext (hm1.trans (hpb.lift_fst _ _ _).symm)
                (hm2.trans (hpb.lift_snd _ _ _).symm))⟩ }
      exact ⟨preshIso @Etale π.a e_et π.isEtaleAtlas.etale,
        preshIso @Surjective π.a e_et π.isEtaleAtlas.surjective⟩
    · have hEq : π.a ≫ e_et.hom ≫ yoneda.map q_at = π.a ≫ R_et.toBase := by
        rw [he_et]
      rw [Category.assoc, hEq]
      exact hπ
  have _ : Flat q_at := inferInstance
  obtain ⟨-, -, hrep_surj⟩ := hp_surj
  obtain ⟨R_s, hR_s⟩ := hrep_surj Z jZ
  obtain ⟨e_s, he_s⟩ := swapIso R_s
  have hq_surj : Surjective q_at := by
    obtain ⟨π, hπ⟩ := hR_s
    let g_π : π.U ⟶ W_at := yoneda.preimage (π.a ≫ e_s.hom)
    have hg_π : yoneda.map g_π = π.a ≫ e_s.hom := yoneda.map_preimage _
    have hcomp : yoneda.preimage (π.a ≫ R_s.toBase) = g_π ≫ q_at := by
      apply yoneda.map_injective
      rw [Functor.map_preimage, Functor.map_comp, hg_π, Category.assoc, he_s]
    rw [hcomp] at hπ
    refine ⟨Function.Surjective.of_comp (g := g_π) ?_⟩
    simpa [Scheme.Hom.comp_apply] using hπ.surj
  have hstalk : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := by
    intro x
    obtain ⟨w, rfl⟩ := hq_surj.surj x
    let φ := (q_at.stalkMap w).hom
    let _ : Algebra (Z.presheaf.stalk (q_at w)) (W_at.presheaf.stalk w) := φ.toAlgebra
    have _ : Module.Flat (Z.presheaf.stalk (q_at w)) (W_at.presheaf.stalk w) := Flat.stalkMap q_at w
    have _ : IsLocalHom (algebraMap (Z.presheaf.stalk (q_at w)) (W_at.presheaf.stalk w)) :=
      show IsLocalHom (q_at.stalkMap w).hom from inferInstance
    have _ : Module.FaithfullyFlat (Z.presheaf.stalk (q_at w)) (W_at.presheaf.stalk w) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hinj : Function.Injective φ := FaithfulSMul.algebraMap_injective _ _
    have _ : _root_.IsReduced (W_at.presheaf.stalk w) := isReduced_stalk_of_isReduced W_at w
    exact ⟨fun a ⟨n, hn⟩ => hinj (by
      rw [map_zero]
      have hpow : (φ a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact IsNilpotent.eq_zero ⟨n, hpow⟩)⟩
  exact isReduced_of_isReduced_stalk Z

private theorem openImmersion_vcomp_representableOpenImmersion
    {V : StackInGroupoids.{u}} {W Z : Scheme.{u}} (u : W ⟶ Z) [IsOpenImmersion u]
    (jZ : StackInGroupoids.Hom (schemeStack Z) V)
    (hjZ : representableOpenImmersion _ _ jZ) :
    representableOpenImmersion _ _
      (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)) jZ) := by
  have discSub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro P b x y f g
    cases f with | mk f =>
    cases g with | mk g =>
    exact congrArg _ (Subsingleton.elim f g)
  let mkHom : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩},
      x.down.as = y.down.as → (x ⟶ y) := fun h => homOfEq _ h
  let u_jZ : StackInGroupoids.Hom (schemeStack W) V :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)) jZ
  obtain ⟨_, hVgrp, hrepZ⟩ := hjZ
  refine ⟨(schemeStack W).isGroupoid, hVgrp, fun T t => ?_⟩
  obtain ⟨R, Uz, eR, hιz⟩ := hrepZ T t
  let ιz : Uz ⟶ T := yoneda.preimage (eR.inv ≫ R.toBase)
  have _ : IsOpenImmersion ιz := hιz
  have hιz_eq : yoneda.map ιz = eR.inv ≫ R.toBase := yoneda.map_preimage _
  let r0 : R.space.obj (op Uz) := eR.inv.app (op Uz) (𝟙 Uz)
  let c0 := (R.equiv (op Uz)).obj ⟨⟨r0⟩⟩
  let pZ : Uz ⟶ Z := c0.fst.down.as
  have htoBase_app : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ Uz),
      ((R.equiv b).obj ⟨⟨eR.inv.app b k⟩⟩).snd.down.as = k ≫ ιz := fun b k => by
    have h1 : (eR.inv ≫ R.toBase).app b k = k ≫ ιz := by
      rw [← hιz_eq]; rfl
    exact h1
  have hpZ_app : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ Uz),
      ((R.equiv b).obj ⟨⟨eR.inv.app b k⟩⟩).fst.down.as = k ≫ pZ := fun b k => by
    have hnat := (R.naturality k.op).app ⟨⟨r0⟩⟩
    have hrk : R.space.map k.op r0 = eR.inv.app b k := by
      have h := NatTrans.naturality_apply eR.inv k.op (𝟙 Uz)
      change eR.inv.app b (k ≫ 𝟙 Uz) = R.space.map k.op r0 at h
      rw [Category.comp_id] at h
      exact h.symm
    have heq : ((R.equiv b).obj ⟨⟨eR.inv.app b k⟩⟩).fst.down.as =
        ((R.equiv b).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map k.op.toLoc).toFunctor.obj ⟨⟨r0⟩⟩)).fst.down.as := by
      exact congrArg (fun r => ((R.equiv b).obj ⟨⟨r⟩⟩).fst.down.as) hrk.symm
    exact heq.trans (hom_eq (yoneda.obj Z) hnat.hom.fst)
  have hPB_scheme : ∃ (Uw : Scheme.{u}) (q_u : Uw ⟶ Uz) (pW : Uw ⟶ W),
      IsOpenImmersion q_u ∧ pW ≫ u = q_u ≫ pZ ∧
      ∀ (S : Scheme.{u}) (f : S ⟶ W) (k₂ : S ⟶ Uz), f ≫ u = k₂ ≫ pZ →
        ∃ k : S ⟶ Uw, k ≫ q_u = k₂ ∧ k ≫ pW = f := by
    let O_u : Uz.Opens := pZ ⁻¹ᵁ u.opensRange
    let Uw : Scheme.{u} := O_u
    let q_u : Uw ⟶ Uz := O_u.ι
    have hrange_u : Set.range (q_u ≫ pZ) ⊆ Set.range u := by
      rintro _ ⟨x, rfl⟩
      exact Scheme.Hom.mem_opensRange.mp x.2
    let pW : Uw ⟶ W := IsOpenImmersion.lift u (q_u ≫ pZ) hrange_u
    have hcond : pW ≫ u = q_u ≫ pZ := IsOpenImmersion.lift_fac u (q_u ≫ pZ) hrange_u
    refine ⟨Uw, q_u, pW, inferInstance, hcond, fun S f k₂ hcomm => ?_⟩
    have hk₂_range : Set.range k₂ ⊆ Set.range q_u := by
      rintro _ ⟨s, rfl⟩
      have hmem : k₂ s ∈ O_u := by
        change pZ (k₂ s) ∈ u.opensRange
        rw [← Scheme.Hom.comp_apply k₂ pZ s, ← hcomm, Scheme.Hom.comp_apply]
        exact Scheme.Hom.mem_opensRange.mpr ⟨f s, rfl⟩
      exact ⟨⟨k₂ s, hmem⟩, rfl⟩
    let k : S ⟶ Uw := IsOpenImmersion.lift q_u k₂ hk₂_range
    have hk_q : k ≫ q_u = k₂ := IsOpenImmersion.lift_fac q_u k₂ hk₂_range
    have hk_pW : k ≫ pW = f := by
      apply (cancel_mono u).mp
      rw [Category.assoc, hcond, ← Category.assoc, hk_q, hcomm]
    exact ⟨k, hk_q, hk_pW⟩
  obtain ⟨Uw, q_u, pW, hq_open, hcond, hpb_lift⟩ := hPB_scheme
  have hobjEq : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ Uw),
      (u_jZ.app ⟨b⟩).toFunctor.obj ⟨⟨k ≫ pW⟩⟩ =
        (jZ.app ⟨b⟩).toFunctor.obj ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).fst := fun b k => by
    have h1 : (k ≫ pW) ≫ u = ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).fst.down.as := by
      rw [Category.assoc, hcond, ← Category.assoc, hpZ_app b (k ≫ q_u)]
    exact congrArg (jZ.app ⟨b⟩).toFunctor.obj (ULift.ext (Discrete.ext h1))
  have htoIso_eq : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ Uw),
      eqToHom (hobjEq b k) =
        (jZ.app ⟨b⟩).toFunctor.map (mkHom (by
          show (k ≫ pW) ≫ u = ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).fst.down.as
          rw [Category.assoc, hcond, ← Category.assoc, hpZ_app b (k ≫ q_u)]) :
          (⟨⟨(k ≫ pW) ≫ u⟩⟩ : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) ⟶
            ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).fst) := fun b k => by
    have hgen : ∀ {x y : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
        eqToHom (congrArg (jZ.app ⟨b⟩).toFunctor.obj h) =
          (jZ.app ⟨b⟩).toFunctor.map (mkHom (congrArg (fun z => z.down.as) h) : x ⟶ y) := by
      intro x y h; subst h
      have hid : (mkHom (P := yoneda.obj Z) rfl : x ⟶ x) = 𝟙 x := discSub (P := yoneda.obj Z) _ _
      rw [eqToHom_refl, hid, CategoryTheory.Functor.map_id]
    exact hgen (ULift.ext (Discrete.ext (by
      change (k ≫ pW) ≫ u = ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).fst.down.as
      rw [Category.assoc, hcond, ← Category.assoc, hpZ_app b (k ≫ q_u)])))
  let F_obj : ∀ (b : Scheme.{u}ᵒᵖ),
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).obj ⟨b⟩ →
        Limits.CategoricalPullback (u_jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b k =>
    let c := (R.equiv b).obj ⟨⟨eR.inv.app b (k.down.as ≫ q_u)⟩⟩
    ⟨⟨⟨k.down.as ≫ pW⟩⟩, c.snd, eqToIso (hobjEq b k.down.as) ≪≫ c.iso⟩
  let F : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (u_jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := F_obj b
      map := fun {k₁ k₂} h =>
        have hk : k₁ = k₂ := ULift.ext (Discrete.ext (hom_eq (yoneda.obj Uw) h))
        { fst := mkHom (congrArg (fun k => k.down.as ≫ pW) hk)
          snd := mkHom (congrArg (fun k => ((R.equiv b).obj ⟨⟨eR.inv.app b (k.down.as ≫ q_u)⟩⟩).snd.down.as) hk)
          w := by
            subst hk
            have hid1 : (mkHom (P := yoneda.obj W) rfl : (F_obj b k₁).fst ⟶ (F_obj b k₁).fst) = 𝟙 _ :=
              discSub (P := yoneda.obj W) _ _
            have hid2 : (mkHom (P := yoneda.obj T) rfl : (F_obj b k₁).snd ⟶ (F_obj b k₁).snd) = 𝟙 _ :=
              discSub (P := yoneda.obj T) _ _
            erw [hid1, hid2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id] }
      map_id := fun _ => by ext <;> exact discSub _ _
      map_comp := fun _ _ => by ext <;> exact discSub _ _ }
  let toZ : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (u_jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (jZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun c => ⟨⟨⟨c.fst.down.as ≫ u⟩⟩, c.snd, c.iso⟩
      map := fun {c₁ c₂} h =>
        { fst := mkHom (congrArg (· ≫ u) (hom_eq (yoneda.obj W) h.fst))
          snd := h.snd
          w := by
            have h1 : h.fst = mkHom (hom_eq (yoneda.obj W) h.fst) := discSub _ _
            have hw := h.w
            rw [h1] at hw
            exact hw }
      map_id := fun _ => by ext <;> exact discSub _ _
      map_comp := fun _ _ => by ext <;> exact discSub _ _ }
  -- isolate hnat_rw
  have hF_equiv : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := fun b => by
    have _ := R.isEquivalence b
    have hEss : (F b).EssSurj := ⟨fun c => by
      let cZ := (toZ b).obj c
      let rObj := (R.equiv b).asEquivalence.inverse.obj cZ
      let r : R.space.obj b := rObj.down.as
      let e_c : (R.equiv b).obj ⟨⟨r⟩⟩ ≅ cZ := (R.equiv b).asEquivalence.counitIso.app cZ
      let k₂ : b.unop ⟶ Uz := eR.hom.app b r
      have hk₂_r : eR.inv.app b k₂ = r := by
        have h := congrArg (fun τ : R.space ⟶ R.space => τ.app b r) eR.hom_inv_id
        exact h
      have hcomm : (c.fst.down.as : b.unop ⟶ W) ≫ u = k₂ ≫ pZ := by
        have h1 : ((R.equiv b).obj ⟨⟨r⟩⟩).fst.down.as = c.fst.down.as ≫ u :=
          hom_eq (yoneda.obj Z) e_c.hom.fst
        rw [← h1, ← hk₂_r]
        exact hpZ_app b k₂
      obtain ⟨k, hk_q, hk_pW⟩ := hpb_lift b.unop c.fst.down.as k₂ hcomm
      refine ⟨⟨⟨k⟩⟩, ?_⟩
      have he_r : eR.inv.app b (k ≫ q_u) = r := by rw [hk_q, hk₂_r]
      let e_r : (R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩ ≅ cZ :=
        eqToIso (congrArg (fun r' => (R.equiv b).obj ⟨⟨r'⟩⟩) he_r) ≪≫ e_c
      have hs : ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).snd.down.as = c.snd.down.as :=
        hom_eq (yoneda.obj T) e_r.hom.snd
      have hw_hom : (u_jZ.app ⟨b⟩).toFunctor.map (mkHom hk_pW :
              (⟨⟨k ≫ pW⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst) ≫ c.iso.hom =
            (eqToHom (hobjEq b k) ≫ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map (mkHom hs :
                ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).snd ⟶ c.snd) := by
        have hew := e_r.hom.w
        have hfs : e_r.hom.fst = mkHom (hom_eq (yoneda.obj Z) e_r.hom.fst) := discSub _ _
        have hss : e_r.hom.snd = mkHom hs := discSub _ _
        rw [hfs, hss] at hew
        rw [Category.assoc, ← hew, ← Category.assoc, htoIso_eq b k]
        erw [← CategoryTheory.Functor.map_comp]
        exact congrArg (fun m => (jZ.app ⟨b⟩).toFunctor.map m ≫ c.iso.hom) (discSub _ _)
      have hinv_w : (u_jZ.app ⟨b⟩).toFunctor.map (mkHom hk_pW.symm :
              c.fst ⟶ (⟨⟨k ≫ pW⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩)) ≫
            (eqToHom (hobjEq b k) ≫ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).iso.hom) =
          c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (mkHom hs.symm :
            c.snd ⟶ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).snd) := by
        let mf : (⟨⟨k ≫ pW⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst := mkHom hk_pW
        let mf' : c.fst ⟶ (⟨⟨k ≫ pW⟩⟩ : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩) := mkHom hk_pW.symm
        let ms : ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).snd ⟶ c.snd := mkHom hs
        let ms' : c.snd ⟶ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).snd := mkHom hs.symm
        have hL : (u_jZ.app ⟨b⟩).toFunctor.map mf' ≫ (u_jZ.app ⟨b⟩).toFunctor.map mf = 𝟙 _ := by
          erw [← CategoryTheory.Functor.map_comp, discSub (P := yoneda.obj W) (mf' ≫ mf) (𝟙 _),
            CategoryTheory.Functor.map_id]
        have hR : (t.app ⟨b⟩).toFunctor.map ms ≫ (t.app ⟨b⟩).toFunctor.map ms' = 𝟙 _ := by
          erw [← CategoryTheory.Functor.map_comp, discSub (P := yoneda.obj T) (ms ≫ ms') (𝟙 _),
            CategoryTheory.Functor.map_id]
        have h1 := congrArg (fun m => (u_jZ.app ⟨b⟩).toFunctor.map mf' ≫ m ≫ (t.app ⟨b⟩).toFunctor.map ms') hw_hom
        have hLHS : (u_jZ.app ⟨b⟩).toFunctor.map mf' ≫
            ((u_jZ.app ⟨b⟩).toFunctor.map mf ≫ c.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map ms' =
            c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ms' :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (t.app ⟨b⟩).toFunctor.map ms')
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL).trans (Category.id_comp _))))
        have hRHS : (u_jZ.app ⟨b⟩).toFunctor.map mf' ≫
            ((eqToHom (hobjEq b k) ≫ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map ms) ≫ (t.app ⟨b⟩).toFunctor.map ms' =
            (u_jZ.app ⟨b⟩).toFunctor.map mf' ≫
              (eqToHom (hobjEq b k) ≫ ((R.equiv b).obj ⟨⟨eR.inv.app b (k ≫ q_u)⟩⟩).iso.hom) :=
          congrArg ((u_jZ.app ⟨b⟩).toFunctor.map mf' ≫ ·)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hR).trans (Category.comp_id _)))
        exact hRHS.symm.trans (h1.symm.trans hLHS)
      exact ⟨{ hom := { fst := mkHom hk_pW, snd := mkHom hs, w := hw_hom }
               inv := { fst := mkHom hk_pW.symm, snd := mkHom hs.symm, w := hinv_w }
               hom_inv_id := by ext <;> exact discSub _ _
               inv_hom_id := by ext <;> exact discSub _ _ }⟩⟩
    have _ : (F b).EssSurj := hEss
    have _ : (F b).Faithful := ⟨fun {k₁ k₂} f g _ => discSub f g⟩
    have _ : (F b).Full := ⟨fun {k₁ k₂} h => by
      have hq_eq : k₁.down.as ≫ q_u = k₂.down.as ≫ q_u := by
        have h1 : ((R.equiv b).obj ⟨⟨eR.inv.app b (k₁.down.as ≫ q_u)⟩⟩).snd.down.as =
            ((R.equiv b).obj ⟨⟨eR.inv.app b (k₂.down.as ≫ q_u)⟩⟩).snd.down.as :=
          hom_eq (yoneda.obj T) h.snd
        rw [htoBase_app b (k₁.down.as ≫ q_u), htoBase_app b (k₂.down.as ≫ q_u)] at h1
        exact (cancel_mono ιz).mp h1
      have hk_eq : k₁.down.as = k₂.down.as := (cancel_mono q_u).mp hq_eq
      have hk : k₁ = k₂ := ULift.ext (Discrete.ext hk_eq)
      subst hk
      exact ⟨𝟙 k₁, by ext <;> exact discSub _ _⟩⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hnat_gen : ∀ (f₁ : (schemeStack W).toSchPseudofunctor.StrongTrans V.toSchPseudofunctor)
      (F' : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      (∀ b, (F' b).IsEquivalence) →
      (∀ b k, ((F' b).obj k).snd.down.as = (k.down.as ≫ q_u) ≫ ιz) →
      ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b'),
        Nonempty (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).map w.toLoc).toFunctor ⋙ F' b' ≅
          F' b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t w) := by
    intro f₁ F' hF' hsnd' b b' w
    have _ := hF' b'
    refine ⟨NatIso.ofComponents (fun k => ?_) (fun {k₁ k₂} f => by
      have hk : k₁ = k₂ := ULift.ext (Discrete.ext (hom_eq (yoneda.obj Uw) f))
      subst hk
      have hf : f = 𝟙 k₁ := discSub (P := yoneda.obj Uw) f (𝟙 k₁)
      rw [hf, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])⟩
    let c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t w).obj ((F' b).obj k)
    let k'Obj := (F' b').objPreimage c
    let e : (F' b').obj k'Obj ≅ c := (F' b').objObjPreimageIso c
    have hsnd : (k'Obj.down.as ≫ q_u) ≫ ιz = ((w.unop ≫ k.down.as) ≫ q_u) ≫ ιz := by
      have h1 : ((F' b').obj k'Obj).snd.down.as = c.snd.down.as := hom_eq (yoneda.obj T) e.hom.snd
      have hL : ((F' b').obj k'Obj).snd.down.as = (k'Obj.down.as ≫ q_u) ≫ ιz := hsnd' b' k'Obj
      have hR : c.snd.down.as = w.unop ≫ ((k.down.as ≫ q_u) ≫ ιz) := by
        change w.unop ≫ ((F' b).obj k).snd.down.as = _
        rw [hsnd' b k]
      rw [hL, hR] at h1
      simpa only [Category.assoc] using h1
    have hk'_eq : (w.unop ≫ k.down.as) = k'Obj.down.as :=
      ((cancel_mono q_u).mp ((cancel_mono ιz).mp hsnd)).symm
    have hk' : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).map w.toLoc).toFunctor.obj k = k'Obj :=
      ULift.ext (Discrete.ext hk'_eq)
    exact eqToIso (congrArg (F' b').obj hk') ≪≫ e
  have hnat_rw : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b'),
      Nonempty (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Uw)).map w.toLoc).toFunctor ⋙ F b' ≅
        F b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u_jZ t w) := fun w =>
    hnat_gen u_jZ F hF_equiv (fun b k => htoBase_app b (k.down.as ≫ q_u)) w
  let Rw : SpaceRep u_jZ t :=
    { space := yoneda.obj Uw
      isAlgebraicSpace := (AlgSpace.ofScheme.obj Uw).property
      equiv := F
      isEquivalence := hF_equiv
      naturality := fun {b b'} w => Classical.choice (hnat_rw w) }
  refine ⟨Rw, Uw, Iso.refl _, ?_⟩
  have hbase : yoneda.preimage ((Iso.refl (yoneda.obj Uw)).inv ≫ Rw.toBase) = q_u ≫ ιz := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b k
    exact htoBase_app b (k ≫ q_u)
  change IsOpenImmersion (yoneda.preimage ((Iso.refl (yoneda.obj Uw)).inv ≫ Rw.toBase))
  rw [hbase]
  infer_instance

private theorem exists_coarse_open_factor {S : Scheme.{u}} [S.IsSeparated]
    [CompactSpace S] [IsLocallyNoetherian S]
    {X Y : StackOver S}
    (D : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (r : StackOver.Hom (D.W.toStackOver X) (V.W.toStackOver Y))
    (A B : Scheme.{u}) (g : A ⟶ B) [AlgebraicGeometry.IsIntegral A] [IsDominant g]
    (f : (selectedCoarseDenseAffineOpen X D).1 ⟶ (selectedCoarseDenseAffineOpen Y V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X D).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen Y V).1.left.obj)
    (modf : Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen X D).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (r.left.vcomp (selectedCoarseDenseAffineOpen Y V).2.1.left))
    (hAAff : IsAffine A) (hANe : Nonempty A)
    (hjAOpen : (@IsOpenImmersion).presheaf jA) (hjADense : DenseRange (Points.map jA))
    (hsq : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (Z : Scheme.{u}) [AlgebraicGeometry.IsIntegral Z]
    (iZ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack)
    (jZ : StackInGroupoids.Hom (schemeStack Z) V.W.toStack)
    (erZ : ((show (schemeStack Z).toSchPseudofunctor ⟶ _ from iZ) ≫
        (show _ ⟶ V.W.toStack.toSchPseudofunctor from r.left)) ≅
      (show (schemeStack Z).toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from jZ))
    (hgen_D : ∀ O : Set (dmFiniteTypeProperStacks.points D.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) O →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) O →
      StackPoints.ofScheme iZ (genericPoint Z) ∈ O) :
    ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral W) (u : W ⟶ Z) (_ : IsOpenImmersion u)
      (α : W ⟶ A) (_ : IsDominant α) (β : W ⟶ B) (_ : IsDominant β),
      α ≫ g = β ∧
      yoneda.map β ≫ jB =
        homOfStrongTrans (X := yoneda.obj W) (Y := (selectedCoarseDenseAffineOpen Y V).1.left.obj)
          (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)) jZ)
            (selectedCoarseDenseAffineOpen Y V).2.1.left) := by
  classical
  let a := selectedCoarseDenseAffineOpen X D
  let b := selectedCoarseDenseAffineOpen Y V
  have discSub : ∀ {P : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨c⟩} (h₁ h₂ : x ⟶ y), h₁ = h₂ := by
    intro P c x y h₁ h₂
    cases h₁ with | mk h₁ =>
    cases h₂ with | mk h₂ =>
    exact congrArg _ (Subsingleton.elim h₁ h₂)
  have hspecField_pts : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K0, hK0, ⟨e0⟩⟩ := hS
    let _ := hK0.toField
    let e0 : S ≅ Spec (CommRingCat.of K0) := e0
    refine ⟨⟨fun x y => ?_⟩, ⟨e0.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e0 x, ← Scheme.hom_inv_apply e0 y,
      Subsingleton.elim (e0.hom x) (e0.hom y)]
  let φ_D : yoneda.obj Z ⟶ a.1.left.obj :=
    homOfStrongTrans (X := yoneda.obj Z) (Y := a.1.left.obj) (iZ.vcomp a.2.1.left)
  let φ_E : yoneda.obj Z ⟶ b.1.left.obj :=
    homOfStrongTrans (X := yoneda.obj Z) (Y := b.1.left.obj) (jZ.vcomp b.2.1.left)
  have hφ_comm : φ_D ≫ f.left.hom = φ_E := by
    ext c x
    have h1 := hom_eq b.1.left.obj ((modf.app ⟨c⟩).toNatTrans.app ((iZ.app ⟨c⟩).toFunctor.obj ⟨⟨x⟩⟩))
    have h2 := hom_eq b.1.left.obj
      ((b.2.1.left.app ⟨c⟩).toFunctor.map ((erZ.hom.as.app ⟨c⟩).toNatTrans.app ⟨⟨x⟩⟩))
    exact h1.trans h2
  let W : Scheme.{u} := hjAOpen.rep.pullback φ_D
  let u : W ⟶ Z := hjAOpen.rep.snd φ_D
  have huOpen : IsOpenImmersion u := hjAOpen.property_snd φ_D
  let α : W ⟶ A := hjAOpen.rep.fst' φ_D
  have hα_sq : yoneda.map α ≫ jA = yoneda.map u ≫ φ_D := by
    change yoneda.map (hjAOpen.rep.fst' φ_D) ≫ jA = yoneda.map (hjAOpen.rep.snd φ_D) ≫ φ_D
    rw [hjAOpen.rep.map_fst']
    exact hjAOpen.rep.w φ_D
  let β : W ⟶ B := α ≫ g
  have hMkEq : ∀ {p₁ p₂ : FieldPoint a.1.left.obj},
      (Points.mk p₁ : Points a.1.left.obj) = Points.mk p₂ →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ p₁.S) (i₂ : L ⟶ p₂.S),
          a.1.left.obj.map i₁.op p₁.x = a.1.left.obj.map i₂.op p₂.x := by
    have hRelTrans : ∀ {p₁ p₂ p₃ : FieldPoint a.1.left.obj},
        (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ p₁.S) (i₂ : L ⟶ p₂.S),
          a.1.left.obj.map i₁.op p₁.x = a.1.left.obj.map i₂.op p₂.x) →
        (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ p₂.S) (i₂ : L ⟶ p₃.S),
          a.1.left.obj.map i₁.op p₂.x = a.1.left.obj.map i₂.op p₃.x) →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ p₁.S) (i₂ : L ⟶ p₃.S),
          a.1.left.obj.map i₁.op p₁.x = a.1.left.obj.map i₂.op p₃.x := by
      rintro p₁ p₂ p₃ ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩
      let pt1 : L1 := Classical.choice (hspecField_pts hL1).2
      let pt2 : L2 := Classical.choice (hspecField_pts hL2).2
      have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hspecField_pts p₂.isSpecOfField).1 _ _
      obtain ⟨z', -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
      let Q := Limits.pullback j1 i2
      let t1 : Spec (Q.residueField z') ⟶ L1 := Q.fromSpecResidueField z' ≫ Limits.pullback.fst j1 i2
      let s1 : Spec (Q.residueField z') ⟶ L2 := Q.fromSpecResidueField z' ≫ Limits.pullback.snd j1 i2
      have hcomp : t1 ≫ j1 = s1 ≫ i2 := by
        simp [t1, s1, Category.assoc, Limits.pullback.condition]
      refine ⟨Spec (Q.residueField z'), ⟨Q.residueField z', Field.toIsField _, ⟨Iso.refl _⟩⟩,
        t1 ≫ i1, s1 ≫ j2, ?_⟩
      calc a.1.left.obj.map (t1 ≫ i1).op p₁.x
          = a.1.left.obj.map t1.op (a.1.left.obj.map i1.op p₁.x) := by simp [op_comp, CategoryTheory.Functor.map_comp]
        _ = a.1.left.obj.map t1.op (a.1.left.obj.map j1.op p₂.x) := by rw [e1]
        _ = a.1.left.obj.map (t1 ≫ j1).op p₂.x := by simp [op_comp, CategoryTheory.Functor.map_comp]
        _ = a.1.left.obj.map (s1 ≫ i2).op p₂.x := by rw [hcomp]
        _ = a.1.left.obj.map s1.op (a.1.left.obj.map i2.op p₂.x) := by simp [op_comp, CategoryTheory.Functor.map_comp]
        _ = a.1.left.obj.map s1.op (a.1.left.obj.map j2.op p₃.x) := by rw [e2]
        _ = a.1.left.obj.map (s1 ≫ j2).op p₃.x := by simp [op_comp, CategoryTheory.Functor.map_comp]
    intro p₁ p₂ h
    have hEq : _root_.Equivalence (fun q₁ q₂ : FieldPoint a.1.left.obj =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ q₁.S) (i₂ : L ⟶ q₂.S),
          a.1.left.obj.map i₁.op q₁.x = a.1.left.obj.map i₂.op q₂.x) :=
      { refl := fun q => ⟨q.S, q.isSpecOfField, 𝟙 q.S, 𝟙 q.S, rfl⟩
        symm := fun {q₁ q₂} ⟨L, hL, i₁, i₂, e⟩ => ⟨L, hL, i₂, i₁, e.symm⟩
        trans := hRelTrans }
    exact hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h)
  have hofScheme_eq := StackPoints.ofScheme_eq_ofObj iZ (genericPoint Z)
  have hpre_lift : ∀ (A₀ : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (iA : A₀.1 ⟶ A) [IsOpenImmersion iA],
      ∃ w : W, u w = genericPoint Z ∧ α w ∈ Set.range iA := by
    intro A₀ iA hiA
    have hOD := coarsePairPointPreimage_open_dense X D a.1.left
      a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.1.left a.2.2.2.2.2.2.2.1
      A ⟨hAAff, hANe, inferInstance⟩ jA hjAOpen hjADense A₀ iA
    have hmem : StackPoints.ofScheme iZ (genericPoint Z) ∈
        coarseOpenPointPreimage (M := a.1.left.obj) a.2.1.left (yoneda.map iA ≫ jA) :=
      hgen_D _ hOD.1 hOD.2
    rw [hofScheme_eq] at hmem
    have hmem' := (coarseOpenPointPreimage_ofObj
      (π := a.2.1.left) (j := yoneda.map iA ≫ jA) (T := Z)
      (z := (iZ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩)
      (t := genericPoint Z)).mp hmem
    obtain ⟨q, hq⟩ := hmem'
    revert hq
    refine Points.ind ?_ q
    intro fp hq
    let xy : Spec (Z.residueField (genericPoint Z)) ⟶ Z := Z.fromSpecResidueField (genericPoint Z)
    let idObj : (schemeStack Z).toSchPseudofunctor.obj ⟨op Z⟩ :=
      ULift.up (Discrete.mk (𝟙 Z))
    let cObj : (schemeStack Z).toSchPseudofunctor.obj ⟨op (Spec (Z.residueField (genericPoint Z)))⟩ :=
      ULift.up (Discrete.mk xy)
    have hcomp_id :
        ((schemeStack Z).toSchPseudofunctor.map xy.op.toLoc).toFunctor.obj idObj ≅ cObj :=
      ⟨homOfEq (yoneda.obj Z) (Category.comp_id xy),
        homOfEq (yoneda.obj Z) (Category.comp_id xy).symm, discSub _ _, discSub _ _⟩
    have hnat :=
      (Cat.Hom.toNatIso (iZ.naturality xy.op.toLoc)).inv.app idObj
    have hobj :
        ((D.W.toStack.toSchPseudofunctor.map xy.op.toLoc).toFunctor.obj
          ((iZ.app ⟨op Z⟩).toFunctor.obj idObj)) ⟶
          (iZ.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.obj cObj :=
      hnat ≫ (iZ.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.map hcomp_id.hom
    have hpoint_eq :
        Points.mk ⟨Spec (Z.residueField (genericPoint Z)),
          ⟨Z.residueField (genericPoint Z), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          pt a.1.left.obj ((a.2.1.left.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.obj
            ((D.W.toStack.toSchPseudofunctor.map xy.op.toLoc).toFunctor.obj
              ((iZ.app ⟨op Z⟩).toFunctor.obj idObj)))⟩ =
        Points.mk ⟨Spec (Z.residueField (genericPoint Z)),
          ⟨Z.residueField (genericPoint Z), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          φ_D.app (op (Spec (Z.residueField (genericPoint Z)))) xy⟩ := by
      congr 1
      refine congrArg (FieldPoint.mk (Spec (Z.residueField (genericPoint Z))) _) ?_
      change pt a.1.left.obj
          ((a.2.1.left.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.obj
            ((D.W.toStack.toSchPseudofunctor.map xy.op.toLoc).toFunctor.obj
              ((iZ.app ⟨op Z⟩).toFunctor.obj idObj))) =
        pt a.1.left.obj
          ((a.2.1.left.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.obj
            ((iZ.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.obj cObj))
      exact hom_eq a.1.left.obj
        ((a.2.1.left.app ⟨op (Spec (Z.residueField (genericPoint Z)))⟩).toFunctor.map hobj)
    obtain ⟨L, hL, k₁, k₂, he⟩ := hMkEq
      (p₁ := ⟨fp.S, fp.isSpecOfField, (yoneda.map iA ≫ jA).app _ fp.x⟩)
      (p₂ := ⟨Spec (Z.residueField (genericPoint Z)),
        ⟨Z.residueField (genericPoint Z), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        φ_D.app _ xy⟩)
      (by rw [Points.map_mk] at hq; exact hq.trans hpoint_eq)
    have hEq : jA.app (op L) (k₁ ≫ fp.x ≫ iA) = φ_D.app (op L) (k₂ ≫ xy) := by
      have hLHS : jA.app (op L) (k₁ ≫ fp.x ≫ iA) =
          a.1.left.obj.map k₁.op ((yoneda.map iA ≫ jA).app (op fp.S) fp.x) :=
        jA.naturality_apply k₁.op (fp.x ≫ iA : (yoneda.obj A).obj (op fp.S))
      have hRHS : a.1.left.obj.map k₂.op (φ_D.app _ xy) = φ_D.app (op L) (k₂ ≫ xy) :=
        (φ_D.naturality_apply k₂.op xy).symm
      exact hLHS.trans (he.trans hRHS)
    have hnat : yoneda.map (k₁ ≫ fp.x ≫ iA) ≫ jA = yoneda.map (k₂ ≫ xy) ≫ φ_D := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    let pb := hjAOpen.rep.isPullback φ_D
    let ℓ : L ⟶ W := yoneda.preimage (pb.lift (yoneda.map (k₁ ≫ fp.x ≫ iA)) (yoneda.map (k₂ ≫ xy)) hnat)
    have hℓ_u : ℓ ≫ u = k₂ ≫ xy := by
      apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage]
      exact pb.lift_snd _ _ _
    have hℓ_α : ℓ ≫ α = k₁ ≫ fp.x ≫ iA := by
      apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hjAOpen.rep.map_fst']
      exact pb.lift_fst _ _ _
    let pL : L := Classical.choice (hspecField_pts hL).2
    refine ⟨ℓ pL, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply ℓ u, hℓ_u, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply (genericPoint Z) (k₂ pL)
    · refine ⟨(k₁ ≫ fp.x) pL, ?_⟩
      rw [← Scheme.Hom.comp_apply (k₁ ≫ fp.x) iA, Category.assoc, ← hℓ_α, Scheme.Hom.comp_apply]
  obtain ⟨w₀, -, -⟩ := hpre_lift ⟨A, hAAff, hANe⟩ (𝟙 A)
  have hWNe : Nonempty W := ⟨w₀⟩
  have hWInt : AlgebraicGeometry.IsIntegral W := isIntegral_of_isOpenImmersion u
  have hαDom : IsDominant α := by
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro O hO ⟨x, hxO⟩
    rcases (Scheme.isBasis_affineOpens A).exists_subset_of_mem_open hxO hO with
      ⟨_, ⟨U_A, hU_aff, rfl⟩, hxU, hUO⟩
    let U_A' : A.Opens := U_A
    have hU_aff' : IsAffine (U_A' : Scheme.{u}) := hU_aff
    have hU_ne : Nonempty (U_A' : Scheme.{u}) := ⟨⟨x, hxU⟩⟩
    obtain ⟨w, -, ⟨y, hy⟩⟩ := hpre_lift ⟨(U_A' : Scheme.{u}), hU_aff', hU_ne⟩ U_A'.ι
    refine ⟨α w, hUO ?_, ⟨w, rfl⟩⟩
    rw [← hy]
    exact y.2
  have hβDom : IsDominant β := by
    refine ⟨?_⟩
    have h1 : DenseRange (g ∘ α) :=
      DenseRange.comp (inferInstance : IsDominant g).1 hαDom.1 g.continuous
    simpa only [β, Scheme.Hom.comp_base, TopCat.coe_comp] using h1
  refine ⟨W, hWInt, u, huOpen, α, hαDom, β, hβDom, rfl, ?_⟩
  have hfac1 : yoneda.map β ≫ jB = yoneda.map u ≫ φ_E := by
    calc yoneda.map (α ≫ g) ≫ jB
        = yoneda.map α ≫ yoneda.map g ≫ jB := by rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = yoneda.map α ≫ jA ≫ f.left.hom := by rw [hsq]
      _ = (yoneda.map α ≫ jA) ≫ f.left.hom := (Category.assoc _ _ _).symm
      _ = (yoneda.map u ≫ φ_D) ≫ f.left.hom := by rw [hα_sq]
      _ = yoneda.map u ≫ φ_D ≫ f.left.hom := Category.assoc _ _ _
      _ = yoneda.map u ≫ φ_E := by rw [hφ_comm]
  rw [hfac1]
  ext c x
  rfl

private theorem coarse_map_functionFieldMap_surjective {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))} (V : IntegralClosedSubstack Y)
    (B : Scheme.{u}) [AlgebraicGeometry.IsIntegral B] (hBAff : IsAffine B) (hBNe : Nonempty B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen Y V).1.left.obj)
    (hjBOpen : (@IsOpenImmersion).presheaf jB) (hjBDense : DenseRange (Points.map jB))
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W]
    (jW : StackInGroupoids.Hom (schemeStack W) V.W.toStack)
    (hjW : representableOpenImmersion _ _ jW)
    (β : W ⟶ B) [IsDominant β]
    (hβ_fac : yoneda.map β ≫ jB =
      homOfStrongTrans (X := yoneda.obj W) (Y := (selectedCoarseDenseAffineOpen Y V).1.left.obj)
        (jW.vcomp (selectedCoarseDenseAffineOpen Y V).2.1.left)) :
    Function.Surjective (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) := by
  classical
  let b := selectedCoarseDenseAffineOpen Y V
  have discSub : ∀ {P : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨c⟩} (h₁ h₂ : x ⟶ y), h₁ = h₂ := by
    intro P c x y h₁ h₂
    cases h₁ with | mk h₁ =>
    cases h₂ with | mk h₂ =>
    exact congrArg _ (Subsingleton.elim h₁ h₂)
  let mkHom : ∀ {P : SchemePresheaf.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨c⟩},
      x.down.as = y.down.as → (x ⟶ y) := fun h => homOfEq _ h
  let globalFunctionsOfTop : ∀ {S : Scheme.{u}}, Γ(S, ⊤) → globalFunctions (yoneda.obj S) :=
    fun {S} s =>
      ⟨fun j => j.2.appTop s, fun {j₁ j₂} f => by
        have hf : f.1.unop ≫ j₁.2 = j₂.2 := f.2
        change (f.1.unop.appTop (j₁.2.appTop s)) = j₂.2.appTop s
        rw [← hf]
        exact (congrArg (fun φ : Γ(S, ⊤) ⟶ _ => φ s) (Scheme.Hom.comp_appTop f.1.unop j₁.2)).symm⟩
  have ofScheme_openImmersion_etale : ∀ {S : Scheme.{u}}
      (jS : StackInGroupoids.Hom (schemeStack S) V.W.toStack),
      representableOpenImmersion _ _ jS → IsRepresentableWith (HoldsViaSome @Etale) jS := by
    intro S jS hjS
    obtain ⟨hGrpS, hGrpV, hrepS⟩ := hjS
    refine ⟨hGrpS, hGrpV, fun T t => ?_⟩
    obtain ⟨R, U_S, eR, hιS⟩ := hrepS T t
    have _ : IsOpenImmersion (yoneda.preimage (eR.inv ≫ R.toBase)) := hιS
    have preshOfIso : ∀ (P : MorphismProperty Scheme.{u})
        (hP : ∀ {A' B' : Scheme.{u}} (f : A' ⟶ B') [IsIso f], P f)
        {F G : SchemePresheaf.{u}} (e : F ≅ G),
        MorphismProperty.presheaf P e.inv := by
      intro P hP F G e
      have hrep : yoneda.relativelyRepresentable e.inv := fun {T'} g =>
        ⟨T', 𝟙 T', g ≫ e.hom,
          { w := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, yoneda.map_id, Category.id_comp]
            isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
              (fun s => s.snd)
              (fun s => by
                have hc := congrArg (· ≫ e.hom) s.condition
                simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc.symm)
              (fun s => by rw [yoneda.map_id, Category.comp_id])
              (fun s m _ hm2 => by simpa only [yoneda.map_id, Category.comp_id] using hm2)⟩ }⟩
      refine ⟨hrep, ?_⟩
      intro X' T' g p₁ p₂ hpb
      have hIsoY : IsIso (yoneda.map p₂) := by
        let invY : yoneda.obj X' ⟶ yoneda.obj T' := hpb.lift (g ≫ e.hom) (𝟙 _)
          (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        refine ⟨invY, ?_, ?_⟩
        · apply hpb.hom_ext
          · rw [Category.assoc, hpb.lift_fst, Category.id_comp]
            have h := congrArg (· ≫ e.hom) hpb.w
            simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm
          · rw [Category.assoc, hpb.lift_snd, Category.comp_id, Category.id_comp]
        · exact hpb.lift_snd _ _ _
      have _ : IsIso p₂ := isIso_of_reflects_iso p₂ yoneda
      exact hP p₂
    refine ⟨R, ⟨U_S, eR.inv, ⟨preshOfIso @Etale (fun _ => inferInstance) eR,
      preshOfIso @Surjective (fun _ => inferInstance) eR⟩⟩, inferInstance⟩
  have hofScheme_cont : ∀ {S : Scheme.{u}}
      (jS : StackInGroupoids.Hom (schemeStack S) V.W.toStack),
      @Continuous _ _ inferInstance (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (StackPoints.ofScheme jS) := by
    intro S jS
    change @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace V.W.toStack)
      (StackPoints.ofScheme jS)
    exact continuous_iSup_rng (i := S) (continuous_iSup_rng (i := jS) continuous_coinduced_rng)
  have hofScheme_range_open : ∀ {S : Scheme.{u}}
      (jS : StackInGroupoids.Hom (schemeStack S) V.W.toStack),
      representableOpenImmersion _ _ jS →
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (Set.range (StackPoints.ofScheme jS)) := by
    intro S jS hjS
    obtain ⟨fS, -, hfS_app⟩ := stackPoints_map_continuous jS
    have hfS_vcomp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (schemeStack S)) (s : T),
        fS (dmFiniteTypeProperStacks.pointOfScheme (schemeStack S) T t s) =
          dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T (Pseudofunctor.StrongTrans.vcomp t jS) s := by
      intro T t s
      change fS (Quot.mk _ ⟨Spec (T.residueField s), _, _⟩) =
        Quot.mk _ ⟨Spec (T.residueField s), _, _⟩
      rw [hfS_app ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩]
      refine Quot.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
        (Cat.Hom.toNatIso (jS.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).symm.app _
    have hrange_eq : (Set.range (StackPoints.ofScheme jS) : Set (dmFiniteTypeProperStacks.points V.W.toStack)) =
        Set.range fS := by
      ext q
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨dmFiniteTypeProperStacks.pointOfScheme (schemeStack S) S
            (Pseudofunctor.StrongTrans.id _) s, ?_⟩
        rw [hfS_vcomp S (Pseudofunctor.StrongTrans.id _) s]
        refine Quot.sound ⟨Spec (S.residueField s),
          ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
          (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).symm.app _
      · rintro ⟨a, rfl⟩
        induction a using Quot.ind with
        | mk p0 =>
          rw [hfS_app ⟨p0.S, p0.isSpecOfField, p0.x⟩]
          obtain ⟨K0, hK0, ⟨e0⟩⟩ := p0.isSpecOfField
          let _ := hK0.toField
          let e0 : p0.S ≅ Spec (CommRingCat.of K0) := e0
          let pt0 : p0.S := e0.inv default
          let f0 : p0.S ⟶ S := p0.x.down.as
          refine ⟨f0 pt0, ?_⟩
          refine Quot.sound ⟨Spec (p0.S.residueField pt0),
            ⟨p0.S.residueField pt0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            Spec.map (f0.residueFieldMap pt0), p0.S.fromSpecResidueField pt0, ⟨?_⟩⟩
          have hmapComp : ∀ {A' B' C' : Scheme.{u}} (f₁ : A' ⟶ B') (f₂ : B' ⟶ C')
              (o : V.W.toStack.toSchPseudofunctor.obj ⟨op C'⟩),
              (V.W.toStack.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                ((V.W.toStack.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) ≅
              (V.W.toStack.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o :=
            fun f₁ f₂ o =>
              ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o).symm
          have hptEq : (((schemeStack S).toSchPseudofunctor.map
              (Spec.map (f0.residueFieldMap pt0) ≫ S.fromSpecResidueField (f0 pt0)).op.toLoc).toFunctor.obj
                ⟨⟨𝟙 S⟩⟩).down.as =
              (((schemeStack S).toSchPseudofunctor.map
                (p0.S.fromSpecResidueField pt0).op.toLoc).toFunctor.obj p0.x).down.as := by
            change (Spec.map (f0.residueFieldMap pt0) ≫ S.fromSpecResidueField (f0 pt0)) ≫ 𝟙 S =
              p0.S.fromSpecResidueField pt0 ≫ f0
            rw [Category.comp_id]
            exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f0 pt0
          exact hmapComp (Spec.map (f0.residueFieldMap pt0)) (S.fromSpecResidueField (f0 pt0)) _ ≪≫
            (Cat.Hom.toNatIso (jS.naturality (Spec.map (f0.residueFieldMap pt0) ≫
              S.fromSpecResidueField (f0 pt0)).op.toLoc)).symm.app ⟨⟨𝟙 S⟩⟩ ≪≫
            (jS.app _).toFunctor.mapIso
              ⟨mkHom hptEq, mkHom hptEq.symm, discSub _ _, discSub _ _⟩ ≪≫
            (Cat.Hom.toNatIso (jS.naturality (p0.S.fromSpecResidueField pt0).op.toLoc)).app p0.x
    exact hrange_eq.symm ▸ representableOpenImmersion_points_range_isOpen jS hjS fS hfS_vcomp
  have hdom_open_ι : ∀ {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] (U : S.Opens) [Nonempty U],
      IsDominant U.ι := by
    intro S _ U hU
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro O hO hOne
    have hO_range : IsOpen (Set.range U.ι) := U.ι.isOpenEmbedding.isOpen_range
    have hU_ne : (Set.range U.ι).Nonempty := by
      obtain ⟨u⟩ := hU
      exact ⟨U.ι u, ⟨u, rfl⟩⟩
    obtain ⟨p, -, hpO, hpU⟩ := (inferInstance : IrreducibleSpace S).isPreirreducible_univ
      O (Set.range U.ι) hO hO_range (by simpa using hOne) (by simpa using hU_ne)
    exact ⟨p, hpO, hpU⟩
  -- Now prove surjectivity of β.functionFieldMap!
  intro x
  obtain ⟨U₀_raw, hgenU₀, s₀, hs₀⟩ := TopCat.Presheaf.exists_germ_eq W.presheaf (x := genericPoint W) x
  let U₀ : W.Opens := U₀_raw
  have hU₀Ne : Nonempty U₀ := ⟨⟨genericPoint W, hgenU₀⟩⟩
  let W₀ : Scheme.{u} := U₀
  let v₀ : W₀ ⟶ W := U₀.ι
  have hW₀Int : AlgebraicGeometry.IsIntegral W₀ := isIntegral_of_isOpenImmersion v₀
  have hv₀Dom : IsDominant v₀ := hdom_open_ι U₀
  have hv₀_pre : v₀ ⁻¹ᵁ U₀ = ⊤ := by
    ext p
    simp [v₀]
  let s₀_top : Γ(W₀, ⊤) := W₀.presheaf.map (eqToHom hv₀_pre.symm).op (v₀.app U₀ s₀)
  have hs₀_germ : W₀.germToFunctionField ⊤ s₀_top = (AlgebraicGeometry.Scheme.Hom.functionFieldMap v₀) x := by
    have h1 := congrArg (fun φ : Γ(W, U₀) ⟶ W₀.functionField => φ s₀)
      (v₀.germToFunctionField_functionFieldMap U₀)
    have h2 : W.germToFunctionField U₀ s₀ = x := hs₀
    rw [← h2]
    change W₀.germToFunctionField ⊤ (W₀.presheaf.map (eqToHom hv₀_pre.symm).op (v₀.app U₀ s₀)) =
      (W.germToFunctionField U₀ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap v₀)) s₀
    rw [h1]
    change W₀.presheaf.germ ⊤ (genericPoint W₀) trivial
        (W₀.presheaf.map (eqToHom hv₀_pre.symm).op (v₀.app U₀ s₀)) =
      W₀.presheaf.germ (v₀ ⁻¹ᵁ U₀) (genericPoint W₀) _ (v₀.app U₀ s₀)
    exact TopCat.Presheaf.germ_res_apply W₀.presheaf (eqToHom hv₀_pre.symm) _ _ _
  let jW₀ : StackInGroupoids.Hom (schemeStack W₀) V.W.toStack :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v₀)) jW
  have hjW₀ : representableOpenImmersion _ _ jW₀ :=
    openImmersion_vcomp_representableOpenImmersion v₀ jW hjW
  let A₀ : Set (dmFiniteTypeProperStacks.points V.W.toStack) := Set.range (StackPoints.ofScheme jW₀)
  have hA₀_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A₀ :=
    hofScheme_range_open jW₀ hjW₀
  have hA₀_ne : A₀.Nonempty := ⟨StackPoints.ofScheme jW₀ ⟨genericPoint W, hgenU₀⟩, ⟨_, rfl⟩⟩
  have hA₀_dense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A₀ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
    rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨q, -, hqO, hqA⟩ := (inferInstance : IrreducibleSpace _).isPreirreducible_univ
      O A₀ hO hA₀_open (by simpa using hOne) (by simpa using hA₀_ne)
    exact ⟨q, hqO, hqA⟩
  let A₀_sub : {s : Set (dmFiniteTypeProperStacks.points V.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) s} :=
    ⟨A₀, hA₀_open, hA₀_dense⟩
  let _ : Category (denseOpenEtaleSubcategory V.W.toStack A₀_sub) :=
    ObjectProperty.FullSubcategory.category _
  have hlift_ex : ∀ (S : denseOpenEtaleSubcategory V.W.toStack A₀_sub)
      (T : Scheme.{u}) (s_x : S.1.V.obj.obj (op T)),
      ∃! h : T ⟶ W₀, Nonempty ((jW₀.app ⟨op T⟩).toFunctor.obj ⟨⟨h⟩⟩ ≅
        (S.1.v.app ⟨op T⟩).toFunctor.obj ⟨⟨s_x⟩⟩) := by
    intro S T s_x
    let gx : yoneda.obj T ⟶ S.1.V.obj := yonedaEquiv.symm s_x
    let t_x : StackInGroupoids.Hom (schemeStack T) V.W.toStack :=
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom gx) S.1.v
    have hrep₀ := hjW₀.2.2
    obtain ⟨R_x, U_x, e_x, hpx⟩ := hrep₀ T t_x
    let p_x : U_x ⟶ T := yoneda.preimage (e_x.inv ≫ R_x.toBase)
    have _ : IsOpenImmersion p_x := hpx
    have hp_eq : yoneda.map p_x = e_x.inv ≫ R_x.toBase := yoneda.map_preimage _
    have hpx_app : ∀ (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ U_x),
        ((R_x.equiv c).obj ⟨⟨e_x.inv.app c k⟩⟩).snd.down.as = k ≫ p_x := fun c k => by
      have h1 : (e_x.inv ≫ R_x.toBase).app c k = k ≫ p_x := by rw [← hp_eq]; rfl
      exact h1
    have hgx_id : gx.app (op T) (𝟙 T) = s_x := Equiv.apply_symm_apply yonedaEquiv s_x
    have hpx_surj : Set.range (𝟙 T) ⊆ Set.range p_x := by
      rintro _ ⟨t, rfl⟩
      have hmem : dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t_x t ∈ A₀ :=
        S.2 T ⟨gx⟩ t
      obtain ⟨fW₀, -, hfW₀_app⟩ := stackPoints_map_continuous jW₀
      have hfW₀_vcomp : ∀ (T' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T') (schemeStack W₀)) (s' : T'),
          fW₀ (dmFiniteTypeProperStacks.pointOfScheme (schemeStack W₀) T' t' s') =
            dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T' (Pseudofunctor.StrongTrans.vcomp t' jW₀) s' := by
        intro T' t' s'
        change fW₀ (Quot.mk _ ⟨Spec (T'.residueField s'), _, _⟩) =
          Quot.mk _ ⟨Spec (T'.residueField s'), _, _⟩
        rw [hfW₀_app ⟨Spec (T'.residueField s'), ⟨T'.residueField s', Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩]
        refine Quot.sound ⟨Spec (T'.residueField s'),
          ⟨T'.residueField s', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
          (Cat.Hom.toNatIso (jW₀.naturality (T'.fromSpecResidueField s').op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).symm.app _
      have hmem_range : (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (t_x.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField t⟩⟩⟩) ∈
          Set.range fW₀ := by
        have h1 : dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t_x t =
            Quot.mk _ ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (t_x.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField t⟩⟩⟩ := by
          refine Quot.sound ⟨Spec (T.residueField t),
            ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          have hpt : (((schemeStack T).toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj
              ⟨⟨𝟙 T⟩⟩).down.as = T.fromSpecResidueField t := by
            change T.fromSpecResidueField t ≫ 𝟙 T = T.fromSpecResidueField t
            exact Category.comp_id _
          exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
            (Cat.Hom.toNatIso (t_x.naturality (T.fromSpecResidueField t).op.toLoc)).symm.app ⟨⟨𝟙 T⟩⟩ ≪≫
            (t_x.app _).toFunctor.mapIso ⟨mkHom hpt, mkHom hpt.symm, discSub _ _, discSub _ _⟩ ≪≫
            (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).symm.app _
        rw [← h1]
        obtain ⟨w, hw⟩ := hmem
        refine ⟨dmFiniteTypeProperStacks.pointOfScheme (schemeStack W₀) W₀
            (Pseudofunctor.StrongTrans.id _) w, ?_⟩
        rw [← hw, hfW₀_vcomp W₀ (Pseudofunctor.StrongTrans.id _) w]
        refine Quot.sound ⟨Spec (W₀.residueField w),
          ⟨W₀.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
          (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).symm.app _
      obtain ⟨wObj, ⟨ew⟩⟩ := representableOpenImmersion_lift_field_point jW₀ hjW₀ fW₀ hfW₀_vcomp
        (T.residueField t)
        ((t_x.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField t⟩⟩)
        hmem_range
      let K_t := Spec (T.residueField t)
      have _ := R_x.isEquivalence (op K_t)
      let c_t : Limits.CategoricalPullback (jW₀.app ⟨op K_t⟩).toFunctor (t_x.app ⟨op K_t⟩).toFunctor :=
        ⟨wObj, ⟨⟨T.fromSpecResidueField t⟩⟩, ew⟩
      let r_t := ((R_x.equiv (op K_t)).asEquivalence.inverse.obj c_t).down.as
      let e_t : (R_x.equiv (op K_t)).obj ⟨⟨r_t⟩⟩ ≅ c_t := (R_x.equiv (op K_t)).asEquivalence.counitIso.app c_t
      let ℓ : K_t ⟶ U_x := e_x.hom.app (op K_t) r_t
      have hℓ_r : e_x.inv.app (op K_t) ℓ = r_t :=
        congrArg (fun τ : R_x.space ⟶ R_x.space => τ.app (op K_t) r_t) e_x.hom_inv_id
      have hℓp : ℓ ≫ p_x = T.fromSpecResidueField t := by
        rw [← hpx_app (op K_t) ℓ, hℓ_r]
        exact hom_eq (yoneda.obj T) e_t.hom.snd
      refine ⟨ℓ default, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ p_x default, hℓp]
      exact Scheme.fromSpecResidueField_apply t default
    let sec_x : T ⟶ U_x := IsOpenImmersion.lift p_x (𝟙 T) hpx_surj
    have hsec : sec_x ≫ p_x = 𝟙 T := IsOpenImmersion.lift_fac p_x (𝟙 T) hpx_surj
    let c_x := (R_x.equiv (op T)).obj ⟨⟨e_x.inv.app (op T) sec_x⟩⟩
    have hc_snd : c_x.snd.down.as = 𝟙 T := (hpx_app (op T) sec_x).trans hsec
    have htx_eq : (t_x.app ⟨op T⟩).toFunctor.obj c_x.snd = (S.1.v.app ⟨op T⟩).toFunctor.obj ⟨⟨s_x⟩⟩ := by
      have h1 : gx.app (op T) c_x.snd.down.as = s_x := by rw [hc_snd, hgx_id]
      exact congrArg (S.1.v.app ⟨op T⟩).toFunctor.obj (ULift.ext (Discrete.ext h1))
    refine ⟨c_x.fst.down.as, ⟨c_x.iso ≪≫ eqToIso htx_eq⟩, fun h' ⟨eh'⟩ => ?_⟩
    have _ := R_x.isEquivalence (op T)
    have htx_id : (t_x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ = (S.1.v.app ⟨op T⟩).toFunctor.obj ⟨⟨s_x⟩⟩ :=
      congrArg (S.1.v.app ⟨op T⟩).toFunctor.obj (ULift.ext (Discrete.ext hgx_id))
    let c' : Limits.CategoricalPullback (jW₀.app ⟨op T⟩).toFunctor (t_x.app ⟨op T⟩).toFunctor :=
      ⟨⟨⟨h'⟩⟩, ⟨⟨𝟙 T⟩⟩, eh' ≪≫ eqToIso htx_id.symm⟩
    let r' := ((R_x.equiv (op T)).asEquivalence.inverse.obj c').down.as
    let ec' : (R_x.equiv (op T)).obj ⟨⟨r'⟩⟩ ≅ c' := (R_x.equiv (op T)).asEquivalence.counitIso.app c'
    let u' : T ⟶ U_x := e_x.hom.app (op T) r'
    have hu'_r : e_x.inv.app (op T) u' = r' :=
      congrArg (fun τ : R_x.space ⟶ R_x.space => τ.app (op T) r') e_x.hom_inv_id
    have hu'_p : u' ≫ p_x = 𝟙 T := by
      rw [← hpx_app (op T) u', hu'_r]
      exact hom_eq (yoneda.obj T) ec'.hom.snd
    have hu'_eq : u' = sec_x := (cancel_mono p_x).mp (hu'_p.trans hsec.symm)
    have hr'_eq : r' = e_x.inv.app (op T) sec_x := by rw [← hu'_r, hu'_eq]
    have hfst : ((R_x.equiv (op T)).obj ⟨⟨r'⟩⟩).fst.down.as = h' :=
      hom_eq (yoneda.obj W₀) ec'.hom.fst
    rw [← hfst, hr'_eq]
  let lift₀ : ∀ S : denseOpenEtaleSubcategory V.W.toStack A₀_sub, S.1.V.obj ⟶ yoneda.obj W₀ := fun S =>
    { app := fun T => TypeCat.ofHom fun s_x => (hlift_ex S T.unop s_x).choose
      naturality := fun {T T'} w => by
        ext s_x
        have h1 : Nonempty ((jW₀.app ⟨T⟩).toFunctor.obj ⟨⟨(hlift_ex S T.unop s_x).choose⟩⟩ ≅
            (S.1.v.app ⟨T⟩).toFunctor.obj ⟨⟨s_x⟩⟩) := (hlift_ex S T.unop s_x).choose_spec.1
        obtain ⟨e1⟩ := h1
        have h2 : Nonempty ((jW₀.app ⟨T'⟩).toFunctor.obj ⟨⟨w.unop ≫ (hlift_ex S T.unop s_x).choose⟩⟩ ≅
            (S.1.v.app ⟨T'⟩).toFunctor.obj ⟨⟨S.1.V.obj.map w s_x⟩⟩) :=
          ⟨(Cat.Hom.toNatIso (jW₀.naturality w.toLoc)).app ⟨⟨(hlift_ex S T.unop s_x).choose⟩⟩ ≪≫
            (V.W.toStack.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso e1 ≪≫
            (Cat.Hom.toNatIso (S.1.v.naturality w.toLoc)).symm.app ⟨⟨s_x⟩⟩⟩
        exact ((hlift_ex S T'.unop (S.1.V.obj.map w s_x)).choose_spec.2
          (w.unop ≫ (hlift_ex S T.unop s_x).choose) h2).symm }
  have lift₀_nat : ∀ {S S' : denseOpenEtaleSubcategory V.W.toStack A₀_sub} (f : S ⟶ S'),
      (EtaleSiteHom.φ f.hom).hom ≫ lift₀ S' = lift₀ S := by
    intro S S' f
    ext T s_x
    obtain ⟨e'⟩ := (hlift_ex S' T.unop ((EtaleSiteHom.φ f.hom).hom.app T s_x)).choose_spec.1
    have hcomp : Nonempty ((jW₀.app ⟨T⟩).toFunctor.obj
        ⟨⟨(hlift_ex S' T.unop ((EtaleSiteHom.φ f.hom).hom.app T s_x)).choose⟩⟩ ≅
        (S.1.v.app ⟨T⟩).toFunctor.obj ⟨⟨s_x⟩⟩) :=
      ⟨e' ≪≫ (EtaleSiteHom.α f.hom T s_x).symm⟩
    exact (hlift_ex S T.unop s_x).choose_spec.2 _ hcomp
  let s₀_gf : globalFunctions (yoneda.obj W₀) := globalFunctionsOfTop s₀_top
  let rep₁ : rationalSectionRepresentative V.W.toStack
      (SheafOfModules.unit (structureSheaf V.W.toStack.toSchPseudofunctor)) :=
    ⟨A₀_sub, ⟨fun S =>
      (toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
        (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op S.unop.1) (globalFunctionsMap (lift₀ S.unop) s₀_gf),
      fun {S S'} f => by
        change (structureSheaf V.W.toStack.toSchPseudofunctor).obj.map f.unop.hom.op
            ((toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
              (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
                (op S.unop.1) (globalFunctionsMap (lift₀ S.unop) s₀_gf)) = _
        erw [← NatTrans.naturality_apply
          (toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
            (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
        congr 1
        change globalFunctionsMap (EtaleSiteHom.φ f.unop.hom).hom
            (globalFunctionsMap (lift₀ S.unop) s₀_gf) = _
        rw [globalFunctionsMap_comp_apply]
        exact congrArg (fun k => globalFunctionsMap k s₀_gf) (lift₀_nat f.unop)⟩⟩
  obtain ⟨eB, heB, -⟩ := coarsePair_allRegularGerms Y V b.1.left
    b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.2.1.left b.2.2.2.2.2.2.2.1
    B ⟨hBAff, hBNe, inferInstance⟩ jB hjBOpen hjBDense
  let y : B.functionField := eB.symm (rationalSection.mk rep₁)
  obtain ⟨U_B, hgenUB, r_B, hr_B⟩ := TopCat.Presheaf.exists_germ_eq B.presheaf (x := genericPoint B) y
  rcases (Scheme.isBasis_affineOpens B).exists_subset_of_mem_open hgenUB U_B.isOpen with
    ⟨_, ⟨B₀_raw, hB₀_aff, rfl⟩, hgenB₀, hB₀_sub⟩
  let B₀ : B.Opens := B₀_raw
  have hB₀Ne : Nonempty (B₀ : Scheme.{u}) := ⟨⟨genericPoint B, hgenB₀⟩⟩
  have hB₀Aff : IsAffine (B₀ : Scheme.{u}) := hB₀_aff
  let iB : (B₀ : Scheme.{u}) ⟶ B := B₀.ι
  have hiB_open : IsOpenImmersion iB := inferInstance
  have hiB_dom : IsDominant iB := hdom_open_ι B₀
  have hB₀_int : AlgebraicGeometry.IsIntegral (B₀ : Scheme.{u}) := isIntegral_of_isOpenImmersion iB
  have hiB_range : iB.opensRange = B₀ := Scheme.Opens.opensRange_ι B₀
  have _ : Nonempty iB.opensRange := hiB_range.symm ▸ hB₀Ne
  let r₀ : Γ(B, B₀) := B.presheaf.map (homOfLE hB₀_sub).op r_B
  let r₀_range : Γ(B, iB.opensRange) := B.presheaf.map (homOfLE hiB_range.le).op r₀
  let r₀_top : Γ((B₀ : Scheme.{u}), ⊤) := (IsOpenImmersion.ΓIsoTop iB).inv r₀_range
  let t₀ : globalFunctions (yoneda.obj (B₀ : Scheme.{u})) := globalFunctionsOfTop r₀_top
  have hy_eq : B.germToFunctionField iB.opensRange
      ((IsOpenImmersion.ΓIsoTop iB).hom (t₀.1 ((yoneda.obj (B₀ : Scheme.{u})).elementsMk (op (B₀ : Scheme.{u})) (𝟙 _)))) = y := by
    have ht₀_id : t₀.1 ((yoneda.obj (B₀ : Scheme.{u})).elementsMk (op (B₀ : Scheme.{u})) (𝟙 _)) = r₀_top := by
      change (Scheme.Hom.appTop (𝟙 (B₀ : Scheme.{u}))) r₀_top = r₀_top
      simp
    rw [ht₀_id]
    have hinv : (IsOpenImmersion.ΓIsoTop iB).hom r₀_top = r₀_range :=
      congrArg (fun φ : Γ(B, iB.opensRange) ⟶ Γ(B, iB.opensRange) => φ r₀_range)
        (IsOpenImmersion.ΓIsoTop iB).inv_hom_id
    rw [hinv]
    change B.presheaf.germ iB.opensRange (genericPoint B) _
        (B.presheaf.map (homOfLE hiB_range.le).op (B.presheaf.map (homOfLE hB₀_sub).op r_B)) = y
    exact (TopCat.Presheaf.germ_res_apply B.presheaf (homOfLE hiB_range.le) (genericPoint B) _ _).trans
      ((TopCat.Presheaf.germ_res_apply B.presheaf (homOfLE hB₀_sub) (genericPoint B) hgenB₀ r_B).trans hr_B)
  have hOD_B := coarsePairPointPreimage_open_dense Y V b.1.left
    b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.2.1.left b.2.2.2.2.2.2.2.1
    B ⟨hBAff, hBNe, inferInstance⟩ jB hjBOpen hjBDense ⟨(B₀ : Scheme.{u}), hB₀Aff, hB₀Ne⟩ iB
  have hCont_B := coarsePairPullback_imageContainment Y V b.1.left
    b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.2.1.left b.2.2.2.2.2.2.2.1
    B ⟨hBAff, hBNe, inferInstance⟩ jB hjBOpen hjBDense ⟨(B₀ : Scheme.{u}), hB₀Aff, hB₀Ne⟩ iB hOD_B
  let jB₀ : yoneda.obj (B₀ : Scheme.{u}) ⟶ b.1.left.obj := yoneda.map iB ≫ jB
  have hjB₀Open : (@IsOpenImmersion).presheaf jB₀ :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.relative_map_iff.mpr hiB_open) hjBOpen
  have _ : Mono jB :=
    MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) (fun _ _ _ _ => inferInstance) hjBOpen
  have _ : Mono jB₀ :=
    MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) (fun _ _ _ _ => inferInstance) hjB₀Open
  let A_B : {s : Set (dmFiniteTypeProperStacks.points V.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) s} :=
    ⟨coarseOpenPointPreimage (M := b.1.left.obj) b.2.1.left jB₀, hOD_B⟩
  let _ : Category (denseOpenEtaleSubcategory V.W.toStack A_B) :=
    ObjectProperty.FullSubcategory.category _
  have himg_B (S : denseOpenEtaleSubcategory V.W.toStack A_B) :
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := b.1.left.obj) (S.1.v.vcomp b.2.1.left)) ≤
        Subfunctor.range jB₀ := by
    intro T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := b.1.left.obj) (S.1.v.vcomp b.2.1.left)
    let g : yoneda.obj T.unop ⟶ b.1.left.obj := yonedaEquiv.symm x ≫ c
    have _ : IsOpenImmersion (hjB₀Open.rep.snd g) := hjB₀Open.property_snd g
    let l := IsOpenImmersion.lift (hjB₀Open.rep.snd g) (𝟙 T.unop)
      (hCont_B hjB₀Open S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hjB₀Open.rep.snd g = 𝟙 T.unop := IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hjB₀Open.rep.fst' g) ≫ jB₀ = g := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc, hjB₀Open.rep.map_fst', hjB₀Open.rep.w,
        ← CategoryTheory.Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hjB₀Open.rep.fst' g, ?_⟩
    have h := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply] using h
  let lift_B : ∀ S : denseOpenEtaleSubcategory V.W.toStack A_B,
      S.1.V.obj ⟶ yoneda.obj (B₀ : Scheme.{u}) := fun S =>
    Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := b.1.left.obj) (S.1.v.vcomp b.2.1.left))
      (himg_B S) ≫ inv (Subfunctor.toRange jB₀)
  have hlift_B_fac (S : denseOpenEtaleSubcategory V.W.toStack A_B) :
      lift_B S ≫ jB₀ = homOfStrongTrans (X := S.1.V.obj) (Y := b.1.left.obj) (S.1.v.vcomp b.2.1.left) := by
    dsimp only [lift_B]
    rw [Category.assoc]
    have hinv_fac : inv (Subfunctor.toRange jB₀) ≫ jB₀ = (Subfunctor.range jB₀).ι := by
      calc inv (Subfunctor.toRange jB₀) ≫ jB₀
          = inv (Subfunctor.toRange jB₀) ≫ (Subfunctor.toRange jB₀ ≫ (Subfunctor.range jB₀).ι) :=
            congrArg (inv (Subfunctor.toRange jB₀) ≫ ·) (Subfunctor.toRange_ι jB₀).symm
        _ = (Subfunctor.range jB₀).ι := IsIso.inv_hom_id_assoc _ _
    rw [hinv_fac, Subfunctor.lift_ι]
  let rep₂ : rationalSectionRepresentative V.W.toStack
      (SheafOfModules.unit (structureSheaf V.W.toStack.toSchPseudofunctor)) :=
    ⟨A_B, ⟨fun S =>
      (toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
        (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op S.unop.1) (globalFunctionsMap (lift_B S.unop) t₀),
      fun {S S'} f => by
        change (structureSheaf V.W.toStack.toSchPseudofunctor).obj.map f.unop.hom.op
            ((toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
              (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
                (op S.unop.1) (globalFunctionsMap (lift_B S.unop) t₀)) = _
        erw [← NatTrans.naturality_apply
          (toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
            (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
        congr 1
        change globalFunctionsMap (EtaleSiteHom.φ f.unop.hom).hom
            (globalFunctionsMap (lift_B S.unop) t₀) = _
        rw [globalFunctionsMap_comp_apply]
        have hnat : (EtaleSiteHom.φ f.unop.hom).hom ≫ lift_B S.unop = lift_B S'.unop := by
          apply (cancel_mono jB₀).mp
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg ((EtaleSiteHom.φ f.unop.hom).hom ≫ ·)
            (hlift_B_fac S.unop)).trans ?_
          refine Eq.trans ?_ (hlift_B_fac S'.unop).symm
          ext T x
          exact (hom_eq b.1.left.obj ((b.2.1.left.app ⟨T⟩).toFunctor.map
            ((EtaleSiteHom.α f.unop.hom T x).hom))).symm
        exact congrArg (fun k => globalFunctionsMap k t₀) hnat⟩⟩
  have hrep₂_eq : coarsePairSectionToRationalGerm Y V b.1.left
      b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.2.1.left b.2.2.2.2.2.2.2.1
      B ⟨hBAff, hBNe, inferInstance⟩ jB hjBOpen hjBDense
      ⟨(B₀ : Scheme.{u}), hB₀Aff, hB₀Ne⟩ iB hOD_B hCont_B t₀ =
    rationalSection.mk rep₂ := rfl
  have hsec_eq : rationalSection.mk rep₁ = rationalSection.mk rep₂ := by
    rw [← hrep₂_eq]
    have h1 := heB ⟨(B₀ : Scheme.{u}), hB₀Aff, hB₀Ne⟩ iB t₀
    rw [hy_eq] at h1
    exact (eB.apply_symm_apply (rationalSection.mk rep₁)).symm.trans h1
  have hgerm_rel := rationalSectionGerm_eqvgen V.W.toStack
    (SheafOfModules.unit (structureSheaf V.W.toStack.toSchPseudofunctor)) rep₁ rep₂
    (rationalSection.mk_eq_mk.mp hsec_eq)
  obtain ⟨D_open, hDA, hAgree⟩ := hgerm_rel
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let O₁ : W₀.Opens := ⟨(StackPoints.ofScheme jW₀) ⁻¹' D_open.1,
    D_open.2.1.preimage (hofScheme_cont jW₀)⟩
  have hO₁Ne : Nonempty O₁ := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    obtain ⟨q, hqA, hqD⟩ := D_open.2.2.inter_open_nonempty A₀ hA₀_open hA₀_ne
    obtain ⟨w₁, rfl⟩ := hqA
    exact ⟨⟨w₁, hqD⟩⟩
  let W₁ : Scheme.{u} := O₁
  let v₁ : W₁ ⟶ W₀ := O₁.ι
  have hv₁Open : IsOpenImmersion v₁ := inferInstance
  have hW₁Int : AlgebraicGeometry.IsIntegral W₁ := isIntegral_of_isOpenImmersion v₁
  have hv₁Dom : IsDominant v₁ := hdom_open_ι O₁
  let jW₁ : StackInGroupoids.Hom (schemeStack W₁) V.W.toStack :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map v₁)) jW₀
  have hjW₁ : representableOpenImmersion _ _ jW₁ :=
    openImmersion_vcomp_representableOpenImmersion v₁ jW₀ hjW₀
  let S₁_obj : AlgebraicSpaceEtaleObject V.W.toStack.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W₁, jW₁, ofScheme_openImmersion_etale jW₁ hjW₁⟩
  have hS₁_mem : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ S₁_obj.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) S₁_obj.v) t ∈ D_open.1 := by
    intro T g t
    let g' : T ⟶ W₁ := yoneda.preimage g.hom
    have hg' : yoneda.map g' = g.hom := yoneda.map_preimage g.hom
    have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) S₁_obj.v) t =
        StackPoints.ofScheme jW₀ (v₁ (g' t)) := by
      refine Quot.sound ⟨Spec (T.residueField t),
        ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map ((g' ≫ v₁).residueFieldMap t), ⟨?_⟩⟩
      have hmapComp : ∀ {A' B' C' : Scheme.{u}} (f₁ : A' ⟶ B') (f₂ : B' ⟶ C')
          (o : V.W.toStack.toSchPseudofunctor.obj ⟨op C'⟩),
          (V.W.toStack.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
            ((V.W.toStack.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) ≅
          (V.W.toStack.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o :=
        fun f₁ f₂ o =>
          ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o).symm
      have hobj0 : (((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) S₁_obj.v).app ⟨op T⟩).toFunctor.obj
            ⟨⟨𝟙 T⟩⟩) = (jW₀.app ⟨op T⟩).toFunctor.obj ⟨⟨g' ≫ v₁⟩⟩ := by
        have h1 : g.hom.app (op T) (𝟙 T) ≫ v₁ = g' ≫ v₁ := by
          rw [← hg']
          change (𝟙 T ≫ g') ≫ v₁ = g' ≫ v₁
          rw [Category.id_comp]
        exact congrArg (jW₀.app ⟨op T⟩).toFunctor.obj (ULift.ext (Discrete.ext h1))
      have hpt1 : (((schemeStack W₀).toSchPseudofunctor.map
            (T.fromSpecResidueField t).op.toLoc).toFunctor.obj ⟨⟨g' ≫ v₁⟩⟩).down.as =
          (((schemeStack W₀).toSchPseudofunctor.map
            (Spec.map ((g' ≫ v₁).residueFieldMap t) ≫ W₀.fromSpecResidueField (v₁ (g' t))).op.toLoc).toFunctor.obj
              ⟨⟨𝟙 W₀⟩⟩).down.as := by
        change (T.fromSpecResidueField t) ≫ (g' ≫ v₁) =
          (Spec.map ((g' ≫ v₁).residueFieldMap t) ≫ W₀.fromSpecResidueField (v₁ (g' t))) ≫ 𝟙 W₀
        rw [Category.comp_id]
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (g' ≫ v₁) t).symm
      exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
        (V.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso (eqToIso hobj0) ≪≫
        (Cat.Hom.toNatIso (jW₀.naturality (T.fromSpecResidueField t).op.toLoc)).symm.app ⟨⟨g' ≫ v₁⟩⟩ ≪≫
        (jW₀.app _).toFunctor.mapIso ⟨mkHom hpt1, mkHom hpt1.symm, discSub _ _, discSub _ _⟩ ≪≫
        (Cat.Hom.toNatIso (jW₀.naturality (Spec.map ((g' ≫ v₁).residueFieldMap t) ≫
          W₀.fromSpecResidueField (v₁ (g' t))).op.toLoc)).app ⟨⟨𝟙 W₀⟩⟩ ≪≫
        (hmapComp (Spec.map ((g' ≫ v₁).residueFieldMap t)) (W₀.fromSpecResidueField (v₁ (g' t))) _).symm
    rw [hpt_eq]
    exact (g' t).2
  let S₁ : denseOpenEtaleSubcategory V.W.toStack D_open := ⟨S₁_obj, hS₁_mem⟩
  have hS₁_eq := hAgree (op S₁)
  -- Cancel toSheafify using structurePresheaf_isSheaf!
  have _ : IsIso (toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
      (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) :=
    CategoryTheory.isIso_toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
      (structurePresheaf_isSheaf V.W.toStack)
  have hsheaf_inj : Function.Injective
      ((toSheafify (etaleTopology V.W.toStack.toSchPseudofunctor)
        (structurePresheaf V.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op S₁_obj)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  let S₁_A₀ : denseOpenEtaleSubcategory V.W.toStack A₀_sub := ⟨S₁_obj, fun T g t => (hDA (hS₁_mem T g t)).1⟩
  let S₁_rep₂ : denseOpenEtaleSubcategory V.W.toStack A_B := ⟨S₁_obj, fun T g t => (hDA (hS₁_mem T g t)).2⟩
  let lift₂ : yoneda.obj W₁ ⟶ yoneda.obj (B₀ : Scheme.{u}) := lift_B S₁_rep₂
  have hlift₂_fac : lift₂ ≫ jB₀ =
      homOfStrongTrans (X := yoneda.obj W₁) (Y := b.1.left.obj) (jW₁.vcomp b.2.1.left) :=
    hlift_B_fac S₁_rep₂
  have hgf_eq : globalFunctionsMap (lift₀ S₁_A₀) s₀_gf = globalFunctionsMap lift₂ t₀ := by
    apply hsheaf_inj
    exact hS₁_eq
  have hlift₀_eq : lift₀ S₁_A₀ = yoneda.map v₁ := by
    ext T k
    exact ((hlift_ex S₁_A₀ T.unop k).choose_spec.2 (k ≫ v₁) ⟨Iso.refl _⟩).symm
  let γ : W₁ ⟶ (B₀ : Scheme.{u}) := yoneda.preimage lift₂
  have hγ_map : yoneda.map γ = lift₂ := yoneda.map_preimage lift₂
  have hγ_sq : γ ≫ iB = v₁ ≫ v₀ ≫ β := by
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    calc yoneda.map (γ ≫ iB) ≫ jB
        = lift₂ ≫ jB₀ := by rw [CategoryTheory.Functor.map_comp, hγ_map]; exact Category.assoc _ _ _
      _ = homOfStrongTrans (X := yoneda.obj W₁) (Y := b.1.left.obj) (jW₁.vcomp b.2.1.left) := hlift₂_fac
      _ = yoneda.map (v₁ ≫ v₀) ≫
            homOfStrongTrans (X := yoneda.obj W) (Y := b.1.left.obj) (jW.vcomp b.2.1.left) := by
          ext c k
          change pt b.1.left.obj ((b.2.1.left.app ⟨c⟩).toFunctor.obj ((jW.app ⟨c⟩).toFunctor.obj ⟨⟨(k ≫ v₁) ≫ v₀⟩⟩)) =
            pt b.1.left.obj ((b.2.1.left.app ⟨c⟩).toFunctor.obj ((jW.app ⟨c⟩).toFunctor.obj ⟨⟨k ≫ v₁ ≫ v₀⟩⟩))
          rw [Category.assoc]
      _ = yoneda.map (v₁ ≫ v₀) ≫ yoneda.map β ≫ jB := by rw [hβ_fac]
      _ = yoneda.map (v₁ ≫ v₀ ≫ β) ≫ jB := by simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hγDom : IsDominant γ := by
    have hcomp_dom : IsDominant (γ ≫ iB) := by
      rw [hγ_sq]
      refine ⟨?_⟩
      have h1 : DenseRange (β ∘ (v₀ ∘ v₁)) :=
        DenseRange.comp (inferInstance : IsDominant β).1
          (DenseRange.comp hv₀Dom.1 hv₁Dom.1 v₀.continuous) β.continuous
      exact h1
    refine ⟨?_⟩
    rw [DenseRange, dense_iff_inter_open]
    intro O hO ⟨p, hpO⟩
    have hO_im : IsOpen (iB '' O) := iB.isOpenEmbedding.isOpenMap O hO
    obtain ⟨q, ⟨p', hp'O, rfl⟩, ⟨w, hw⟩⟩ :=
      hcomp_dom.1.inter_open_nonempty (iB '' O) hO_im ⟨iB p, p, hpO, rfl⟩
    have hw' : γ w = p' := iB.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply γ iB w]; exact hw)
    exact ⟨p', hp'O, ⟨w, hw'⟩⟩
  have htop_eq : v₁.appTop s₀_top = γ.appTop r₀_top := by
    have h := congrArg (fun (f : globalFunctions (yoneda.obj W₁)) =>
      f.1 ((yoneda.obj W₁).elementsMk (op W₁) (𝟙 W₁))) hgf_eq
    rw [hlift₀_eq, ← hγ_map] at h
    erw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val] at h
    change (𝟙 W₁ ≫ v₁).appTop s₀_top = (𝟙 W₁ ≫ γ).appTop r₀_top at h
    simpa only [Category.id_comp] using h
  have hr₀_germ : (B₀ : Scheme.{u}).germToFunctionField ⊤ r₀_top = (AlgebraicGeometry.Scheme.Hom.functionFieldMap iB) y := by
    have h1 := congrArg (fun φ : Γ(B, B₀) ⟶ (B₀ : Scheme.{u}).functionField => φ r₀)
      (iB.germToFunctionField_functionFieldMap B₀)
    have h2 : B.germToFunctionField B₀ r₀ = y :=
      (TopCat.Presheaf.germ_res_apply B.presheaf (homOfLE hB₀_sub) (genericPoint B) hgenB₀ r_B).trans hr_B
    rw [← h2]
    have hiB_pre : iB ⁻¹ᵁ B₀ = ⊤ := by ext p; simp [iB]
    have htop_r₀ : r₀_top = (B₀ : Scheme.{u}).presheaf.map (homOfLE hiB_pre.symm.le).op (iB.app B₀ r₀) := by
      have hΓinv : (IsOpenImmersion.ΓIsoTop iB).inv =
          iB.appLE iB.opensRange ⊤ (by rw [← iB.image_top_eq_opensRange, iB.preimage_image_eq]) := by
        simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
          Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      change (B.presheaf.map (homOfLE hiB_range.le).op ≫ (IsOpenImmersion.ΓIsoTop iB).inv) r₀ =
        (iB.app B₀ ≫ (B₀ : Scheme.{u}).presheaf.map (homOfLE hiB_pre.symm.le).op) r₀
      congr 1
      rw [hΓinv, Scheme.Hom.map_appLE]
      rfl
    rw [htop_r₀]
    change (B₀ : Scheme.{u}).presheaf.germ ⊤ (genericPoint (B₀ : Scheme.{u})) trivial
        ((B₀ : Scheme.{u}).presheaf.map (homOfLE hiB_pre.symm.le).op (iB.app B₀ r₀)) =
      (B.germToFunctionField B₀ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap iB)) r₀
    rw [h1]
    exact TopCat.Presheaf.germ_res_apply (B₀ : Scheme.{u}).presheaf (homOfLE hiB_pre.symm.le) _ _ _
  have hgerm_eq : AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀) x = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀)) (AlgebraicGeometry.Scheme.Hom.functionFieldMap β y) := by
    have hL : W₁.germToFunctionField ⊤ (v₁.appTop s₀_top) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀)) x := by
      have h1 := congrArg (fun φ : Γ(W₀, ⊤) ⟶ W₁.functionField => φ s₀_top)
        (v₁.germToFunctionField_functionFieldMap ⊤)
      have h2 : W₁.germToFunctionField ⊤ (v₁.appTop s₀_top) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap v₁) (W₀.germToFunctionField ⊤ s₀_top) := by
        change _ = (W₀.germToFunctionField ⊤ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap v₁)) s₀_top
        rw [h1]
        rfl
      rw [h2, hs₀_germ]
      exact congrArg (fun φ : W.functionField ⟶ W₁.functionField => φ x)
        (Scheme.Hom.functionFieldMap_comp v₁ v₀).symm
    have hR : W₁.germToFunctionField ⊤ (γ.appTop r₀_top) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀)) (AlgebraicGeometry.Scheme.Hom.functionFieldMap β y) := by
      have h1 := congrArg (fun φ : Γ((B₀ : Scheme.{u}), ⊤) ⟶ W₁.functionField => φ r₀_top)
        (γ.germToFunctionField_functionFieldMap ⊤)
      have h2 : W₁.germToFunctionField ⊤ (γ.appTop r₀_top) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap γ) ((B₀ : Scheme.{u}).germToFunctionField ⊤ r₀_top) := by
        change _ = ((B₀ : Scheme.{u}).germToFunctionField ⊤ ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap γ)) r₀_top
        rw [h1]
        rfl
      have hff_congr : ∀ {f₁ f₂ : W₁ ⟶ B} [IsDominant f₁] [IsDominant f₂],
          f₁ = f₂ → AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁ y = (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) y := by
        rintro f₁ _ _ _ rfl; rfl
      rw [h2, hr₀_germ]
      calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap γ) (AlgebraicGeometry.Scheme.Hom.functionFieldMap iB y)
          = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (γ ≫ iB)) y :=
            congrArg (fun φ : B.functionField ⟶ W₁.functionField => φ y)
              (Scheme.Hom.functionFieldMap_comp γ iB).symm
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀ ≫ β)) y := hff_congr hγ_sq
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((v₁ ≫ v₀) ≫ β)) y := hff_congr (Category.assoc _ _ _).symm
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀)) (AlgebraicGeometry.Scheme.Hom.functionFieldMap β y) :=
            congrArg (fun φ : B.functionField ⟶ W₁.functionField => φ y)
              (Scheme.Hom.functionFieldMap_comp (v₁ ≫ v₀) β)
    rw [← hL, ← hR, htop_eq]
  have hv₁₀Dom : IsDominant (v₁ ≫ v₀) := by
    refine ⟨?_⟩
    have h1 : DenseRange (v₀ ∘ v₁) := DenseRange.comp hv₀Dom.1 hv₁Dom.1 v₀.continuous
    simpa only [Scheme.Hom.comp_base, TopCat.coe_comp] using h1
  exact ⟨y, (AlgebraicGeometry.Scheme.Hom.functionFieldMap (v₁ ≫ v₀)).hom.injective hgerm_eq.symm⟩

private theorem hasCoarseDegree_eq_one {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (U : Scheme.{u})
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (j : StackInGroupoids.Hom (schemeStack U) Y.X)
    (_hi : representableOpenImmersion _ _ i) (hj : representableOpenImmersion _ _ j)
    (hcomm : Nonempty
      (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from j)))
    (hi_prop : @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace X.X) (StackPoints.ofScheme i) ∧
      Function.Injective (StackPoints.ofScheme i) ∧
      @IsOpenMap _ _ inferInstance (StackPoints.instTopologicalSpace X.X) (StackPoints.ofScheme i))
    (hj_prop : @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace Y.X) (StackPoints.ofScheme j) ∧
      Function.Injective (StackPoints.ofScheme j) ∧
      @IsOpenMap _ _ inferInstance (StackPoints.instTopologicalSpace Y.X) (StackPoints.ofScheme j))
    (D : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (r : StackOver.Hom (D.W.toStackOver X) (V.W.toStackOver Y))
    (hr_comm : Nonempty
      (((show D.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from (V.W.inclusionOver Y).left)) ≅
        ((show D.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (D.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (z : U)
    (hD : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap))
    (hzV : IsGenericPoint (StackPoints.ofScheme j z) (Set.range V.W.pointsMap))
    {d : ℕ} (hr_deg : HasCoarseDegree D V r d) :
    d = 1 := by
  classical
  have discSub : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro P b x y f g
    cases f with | mk f =>
    cases g with | mk g =>
    exact congrArg _ (Subsingleton.elim f g)
  let mkHom : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩},
      x.down.as = y.down.as → (x ⟶ y) := fun h => homOfEq _ h
  have hspecField_pts : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K0, hK0, ⟨e0⟩⟩ := hS
    let _ := hK0.toField
    let e0 : S ≅ Spec (CommRingCat.of K0) := e0
    refine ⟨⟨fun a b => ?_⟩, ⟨e0.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e0 a, ← Scheme.hom_inv_apply e0 b,
      Subsingleton.elim (e0.hom a) (e0.hom b)]
  let a := selectedCoarseDenseAffineOpen X D
  let b := selectedCoarseDenseAffineOpen Y V
  obtain ⟨A, B, g, hAInt, hBInt, hgDom, f, jA, jB, hfDense, ⟨modf⟩,
    hAAff, hANe, hBAff, hBNe, hjAOpen, hjADense, hjBOpen, hjBDense, hsq, hdeg⟩ := hr_deg
  have hZ : ∃ (Z : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral Z) (ιZ : Z ⟶ U)
      (_ : AlgebraicGeometry.IsClosedImmersion ιZ) (zZ : Z)
      (iZ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack)
      (jZ : StackInGroupoids.Hom (schemeStack Z) V.W.toStack),
      ιZ zZ = z ∧
      representableOpenImmersion _ _ jZ ∧
      Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from jZ) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from (V.W.inclusionOver Y).left)) ≅
        ((show (schemeStack Z).toSchPseudofunctor ⟶ _ from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from j))) ∧
      Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from iZ) ≫
          (show _ ⟶ X.X.toSchPseudofunctor from (D.W.inclusionOver X).left)) ≅
        ((show (schemeStack Z).toSchPseudofunctor ⟶ _ from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) ≫
          (show _ ⟶ X.X.toSchPseudofunctor from i))) ∧
      Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from iZ) ≫
          (show _ ⟶ V.W.toStack.toSchPseudofunctor from r.left)) ≅
        (show (schemeStack Z).toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from jZ)) ∧
      zZ = genericPoint Z := by
    obtain ⟨Z, ιZ, hιZ_closed, jZ, hjZ_comp, hjZ_open, hιZ_lift⟩ :=
      representableOpenImmersion_pullback_closedSubstack V.W j hj
    have ejZ_ex : Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from jZ) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from (V.W.inclusionOver Y).left)) ≅
        ((show (schemeStack Z).toSchPseudofunctor ⟶ _ from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from j))) :=
      ⟨eqToIso hjZ_comp⟩
    have hz_in_V : V.W.objects.prop ⟨op (Spec (U.residueField z))⟩
        ((j.app ⟨op (Spec (U.residueField z))⟩).toFunctor.obj ⟨⟨U.fromSpecResidueField z⟩⟩) := by
      obtain ⟨q, hq⟩ := hzV.mem
      induction q using Quot.ind with
      | mk b =>
        have hpt : (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (j.app ⟨op (Spec (U.residueField z))⟩).toFunctor.obj ⟨⟨U.fromSpecResidueField z⟩⟩⟩) =
            (show dmFiniteTypeProperStacks.points Y.X from Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
          have h1 : StackPoints.ofScheme j z =
              Quot.mk _ ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                (j.app ⟨op (Spec (U.residueField z))⟩).toFunctor.obj ⟨⟨U.fromSpecResidueField z⟩⟩⟩ := by
            refine Quot.sound ⟨Spec (U.residueField z),
              ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            have hpt_eq :
                (((schemeStack U).toSchPseudofunctor.map (U.fromSpecResidueField z).op.toLoc).toFunctor.obj
                  ⟨⟨𝟙 U⟩⟩).down.as =
                (show (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (U.residueField z))⟩ from
                  ⟨⟨U.fromSpecResidueField z⟩⟩).down.as := by
              change U.fromSpecResidueField z ≫ 𝟙 U = U.fromSpecResidueField z
              exact Category.comp_id _
            exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
              (Cat.Hom.toNatIso (j.naturality (U.fromSpecResidueField z).op.toLoc)).symm.app ⟨⟨𝟙 U⟩⟩ ≪≫
              (j.app ⟨op (Spec (U.residueField z))⟩).toFunctor.mapIso
                ⟨mkHom hpt_eq, mkHom hpt_eq.symm, discSub _ _, discSub _ _⟩ ≪≫
              (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).symm.app _
          exact h1.symm.trans hq.symm
        exact ClosedSubstack.mem_of_points_eq V.W
          ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (j.app ⟨op (Spec (U.residueField z))⟩).toFunctor.obj ⟨⟨U.fromSpecResidueField z⟩⟩⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hpt b.x.property
    obtain ⟨gZ, hgZ, -⟩ := hιZ_lift (Spec (U.residueField z)) (U.fromSpecResidueField z) hz_in_V
    let ptSpec : Spec (U.residueField z) := default
    let zZ : Z := gZ ptSpec
    have hzZ_eq : ιZ zZ = z := by
      rw [show ιZ zZ = (gZ ≫ ιZ) ptSpec from (Scheme.Hom.comp_apply gZ ιZ ptSpec).symm, hgZ]
      exact Scheme.fromSpecResidueField_apply z ptSpec
    have hZ_cl : ∀ w : Z, w ∈ closure ({zZ} : Set Z) := by
      intro w
      have hjw : StackPoints.ofScheme j (ιZ w) ∈ Set.range V.W.pointsMap := by
        refine ⟨StackPoints.ofScheme jZ w, ?_⟩
        refine Quot.sound ⟨Spec (Z.residueField w),
          ⟨Z.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (ιZ.residueFieldMap w), ⟨?_⟩⟩
        have hmapComp : ∀ {A B C : Scheme.{u}} (f₁ : A ⟶ B) (f₂ : B ⟶ C)
            (o : Y.X.toSchPseudofunctor.obj ⟨op C⟩),
            (Y.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) ≅
            (Y.X.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o :=
          fun f₁ f₂ o =>
            ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o).symm
        have hstep0 : ((jZ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩).obj ≅
            (Y.X.toSchPseudofunctor.map ιZ.op.toLoc).toFunctor.obj ((j.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
          have heq1 : ((jZ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩).obj =
              (j.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z ≫ ιZ⟩⟩ :=
            congrArg (fun φ => (φ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩) hjZ_comp
          have hpt1 : (show (schemeStack U).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨𝟙 Z ≫ ιZ⟩⟩).down.as =
              (((schemeStack U).toSchPseudofunctor.map ιZ.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩).down.as := by
            change 𝟙 Z ≫ ιZ = ιZ ≫ 𝟙 U
            simp
          exact eqToIso heq1 ≪≫
            (j.app ⟨op Z⟩).toFunctor.mapIso ⟨mkHom hpt1, mkHom hpt1.symm, discSub _ _, discSub _ _⟩ ≪≫
            (Cat.Hom.toNatIso (j.naturality ιZ.op.toLoc)).app ⟨⟨𝟙 U⟩⟩
        exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
          (Y.X.toSchPseudofunctor.map (Z.fromSpecResidueField w).op.toLoc).toFunctor.mapIso hstep0 ≪≫
          hmapComp (Z.fromSpecResidueField w) ιZ _ ≪≫
          eqToIso (by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
          (hmapComp (Spec.map (ιZ.residueFieldMap w)) (U.fromSpecResidueField (ιZ w)) _).symm
      have hιZw_cl : ιZ w ∈ closure ({z} : Set U) := by
        have hjw' : StackPoints.ofScheme j (ιZ w) ∈ closure ({StackPoints.ofScheme j z} : Set (StackPoints Y.X)) := by
          rwa [hzV]
        rw [mem_closure_iff]
        intro O hO hwO
        obtain ⟨y, ⟨u', hu'O, rfl⟩, hyz⟩ :=
          mem_closure_iff.mp hjw' _ (hj_prop.2.2 O hO) ⟨ιZ w, hwO, rfl⟩
        rw [Set.mem_singleton_iff] at hyz
        exact ⟨u', hu'O, Set.mem_singleton_iff.mpr (hj_prop.2.1 hyz)⟩
      have hcl_eq : ιZ '' closure ({zZ} : Set Z) = closure ({z} : Set U) := by
        rw [← hιZ_closed.isClosedEmbedding.closure_image_eq, Set.image_singleton, hzZ_eq]
      obtain ⟨w', hw', hww'⟩ := hcl_eq.symm ▸ hιZw_cl
      exact (hιZ_closed.isClosedEmbedding.injective hww') ▸ hw'
    have hzZ_gen : IsGenericPoint zZ (Set.univ : Set Z) := by
      rw [IsGenericPoint, Set.eq_univ_iff_forall]
      exact hZ_cl
    have hZ_irr : IrreducibleSpace Z :=
      { isPreirreducible_univ := (hzZ_gen ▸ isIrreducible_singleton.closure).isPreirreducible
        toNonempty := ⟨zZ⟩ }
    have hzZ_gp : zZ = genericPoint Z := hzZ_gen.eq (genericPoint_spec Z)
    have hZ_red : AlgebraicGeometry.IsReduced Z :=
      isReduced_of_representableOpenImmersion_integralClosedSubstack V jZ hjZ_open
    have hZ_int : AlgebraicGeometry.IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
    let ιZ_i : StackInGroupoids.Hom (schemeStack Z) X.X :=
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) i
    have hiZ_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack Z).toSchPseudofunctor.obj T),
        D.W.objects.prop T ((ιZ_i.app T).toFunctor.obj w) := by
      refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints ιZ_i D.W (fun S hS g => ?_)
      let gZ' : S ⟶ Z := pt (yoneda.obj Z) g
      obtain ⟨s0⟩ := (hspecField_pts hS).2
      have hιZgs_cl : ιZ (gZ' s0) ∈ closure ({z} : Set U) := by
        have h1 : ιZ (gZ' s0) ∈ ιZ '' closure ({zZ} : Set Z) := ⟨gZ' s0, hZ_cl (gZ' s0), rfl⟩
        have h2 := image_closure_subset_closure_image ιZ.continuous h1
        simpa [Set.image_singleton, hzZ_eq] using h2
      have hi_mem : StackPoints.ofScheme i (ιZ (gZ' s0)) ∈ Set.range D.W.pointsMap := by
        let _ : TopologicalSpace (StackPoints X.X) := StackPoints.instTopologicalSpace X.X
        have hD_eq : closure ({StackPoints.ofScheme i z} : Set (StackPoints X.X)) =
            Set.range D.W.pointsMap := hD
        rw [← hD_eq]
        have h1 : StackPoints.ofScheme i (ιZ (gZ' s0)) ∈ StackPoints.ofScheme i '' closure ({z} : Set U) :=
          ⟨ιZ (gZ' s0), hιZgs_cl, rfl⟩
        have h2 := image_closure_subset_closure_image hi_prop.1 h1
        have h3 : StackPoints.ofScheme i (ιZ (gZ' s0)) ∈
            closure ({StackPoints.ofScheme i z} : Set (StackPoints X.X)) := by
          simpa [Set.image_singleton] using h2
        exact h3
      obtain ⟨q, hq⟩ := hi_mem
      induction q using Quot.ind with
      | mk b =>
        have hpt : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨S, hS, (ιZ_i.app ⟨op S⟩).toFunctor.obj g⟩) =
            (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) := by
          have h1 : (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨S, hS, (ιZ_i.app ⟨op S⟩).toFunctor.obj g⟩) =
              StackPoints.ofScheme i (ιZ (gZ' s0)) := by
            have hSpec_eq : pt (yoneda.obj U)
                (((schemeStack U).toSchPseudofunctor.map (S.fromSpecResidueField s0).op.toLoc).toFunctor.obj
                  ⟨⟨gZ' ≫ ιZ⟩⟩) =
                pt (yoneda.obj U)
                  (((schemeStack U).toSchPseudofunctor.map
                    (Spec.map ((gZ' ≫ ιZ).residueFieldMap s0) ≫
                      U.fromSpecResidueField (ιZ (gZ' s0))).op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
              change S.fromSpecResidueField s0 ≫ gZ' ≫ ιZ =
                (Spec.map ((gZ' ≫ ιZ).residueFieldMap s0) ≫ U.fromSpecResidueField (ιZ (gZ' s0))) ≫ 𝟙 U
              rw [Category.comp_id]
              exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (gZ' ≫ ιZ) s0).symm
            refine Quot.sound ⟨Spec (S.residueField s0),
              ⟨S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              S.fromSpecResidueField s0, Spec.map ((gZ' ≫ ιZ).residueFieldMap s0), ⟨?_⟩⟩
            have hmapComp : ∀ {A B C : Scheme.{u}} (f₁ : A ⟶ B) (f₂ : B ⟶ C)
                (o : X.X.toSchPseudofunctor.obj ⟨op C⟩),
                (X.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                  ((X.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) ≅
                (X.X.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o :=
              fun f₁ f₂ o =>
                ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o).symm
            exact (Cat.Hom.toNatIso (i.naturality (S.fromSpecResidueField s0).op.toLoc)).symm.app ⟨⟨gZ' ≫ ιZ⟩⟩ ≪≫
              (i.app _).toFunctor.mapIso
                ⟨homOfEq (yoneda.obj U) hSpec_eq, homOfEq (yoneda.obj U) hSpec_eq.symm,
                  discSub _ _, discSub _ _⟩ ≪≫
              (Cat.Hom.toNatIso (i.naturality (Spec.map ((gZ' ≫ ιZ).residueFieldMap s0) ≫
                U.fromSpecResidueField (ιZ (gZ' s0))).op.toLoc)).app ⟨⟨𝟙 U⟩⟩ ≪≫
              (hmapComp (Spec.map ((gZ' ≫ ιZ).residueFieldMap s0))
                (U.fromSpecResidueField (ιZ (gZ' s0))) _).symm
          exact h1.trans hq.symm
        exact ClosedSubstack.mem_of_points_eq D.W
          ⟨S, hS, (ιZ_i.app ⟨op S⟩).toFunctor.obj g⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hpt b.x.property
    let iZ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack := D.W.lift ιZ_i hiZ_mem
    have hiZ_comp : Pseudofunctor.StrongTrans.vcomp iZ (D.W.inclusionOver X).left = ιZ_i :=
      D.W.lift_comp_inclusion ιZ_i hiZ_mem
    have eiZ_ex : Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from iZ) ≫
          (show _ ⟶ X.X.toSchPseudofunctor from (D.W.inclusionOver X).left)) ≅
        ((show (schemeStack Z).toSchPseudofunctor ⟶ _ from
            HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)) ≫
          (show _ ⟶ X.X.toSchPseudofunctor from i))) :=
      ⟨eqToIso hiZ_comp⟩
    have erZ_ex : Nonempty (((show (schemeStack Z).toSchPseudofunctor ⟶ _ from iZ) ≫
          (show _ ⟶ V.W.toStack.toSchPseudofunctor from r.left)) ≅
        (show (schemeStack Z).toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from jZ)) := by
      obtain ⟨ecomm⟩ := hcomm
      obtain ⟨er⟩ := hr_comm
      let ιZ_map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιZ)
      have hmid_eq : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          ((p.left.app a).toFunctor.obj ((iZ.app a).toFunctor.obj w).obj) =
            ((p.left.app a).toFunctor.obj ((i.app a).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w))) :=
        fun _ _ => rfl
      have hcod_eq : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          ((j.app a).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w)) =
            ((jZ.app a).toFunctor.obj w).obj :=
        fun a w => (congrArg (fun φ => (φ.app a).toFunctor.obj w) hjZ_comp).symm
      let compHom : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          ((r.left.app a).toFunctor.obj ((iZ.app a).toFunctor.obj w)).obj ⟶
            ((jZ.app a).toFunctor.obj w).obj := fun a w =>
        (er.hom.as.app a).toNatTrans.app ((iZ.app a).toFunctor.obj w) ≫
          eqToHom (hmid_eq a w) ≫
          (ecomm.hom.as.app a).toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) ≫
          eqToHom (hcod_eq a w)
      let compInv : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          ((jZ.app a).toFunctor.obj w).obj ⟶
            ((r.left.app a).toFunctor.obj ((iZ.app a).toFunctor.obj w)).obj := fun a w =>
        eqToHom (hcod_eq a w).symm ≫
          (ecomm.inv.as.app a).toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) ≫
          eqToHom (hmid_eq a w).symm ≫
          (er.inv.as.app a).toNatTrans.app ((iZ.app a).toFunctor.obj w)
      have vcomp_nat_hom : ∀ {F₁ F₂ F₃ : SchPseudofunctor.{u}}
          (η : F₁.StrongTrans F₂) (θ : F₂.StrongTrans F₃) {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
          (x : F₁.obj a),
          ((η.vcomp θ).naturality f).hom.toNatTrans.app x =
            (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
              (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
        intro F₁ F₂ F₃ η θ a b f x
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        rfl
      have hcomp_nat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          (((Pseudofunctor.StrongTrans.vcomp iZ r.left).naturality f).hom.toNatTrans.app w).hom ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compHom a w) =
          compHom b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            ((jZ.naturality f).hom.toNatTrans.app w).hom := by
        intro a b f w
        have her_nat : ((r.left.naturality f).hom.toNatTrans.app ((iZ.app a).toFunctor.obj w)).hom ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map ((er.hom.as.app a).toNatTrans.app ((iZ.app a).toFunctor.obj w)) =
          (er.hom.as.app b).toNatTrans.app ((D.W.toStack.toSchPseudofunctor.map f).toFunctor.obj ((iZ.app a).toFunctor.obj w)) ≫
            (p.left.naturality f).hom.toNatTrans.app ((iZ.app a).toFunctor.obj w).obj := by
          have h := congrArg (fun τ => τ.toNatTrans.app ((iZ.app a).toFunctor.obj w)) (er.hom.as.naturality f)
          rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app] at h
          have hv1 := vcomp_nat_hom r.left (V.W.inclusionOver Y).left f ((iZ.app a).toFunctor.obj w)
          have hv2 := vcomp_nat_hom (D.W.inclusionOver X).left p.left f ((iZ.app a).toFunctor.obj w)
          erw [hv1, hv2] at h
          have hVnat : ((V.W.inclusionOver Y).left.naturality f).hom.toNatTrans.app
              ((r.left.app a).toFunctor.obj ((iZ.app a).toFunctor.obj w)) = 𝟙 _ := rfl
          have hDnat : ((D.W.inclusionOver X).left.naturality f).hom.toNatTrans.app
              ((iZ.app a).toFunctor.obj w) = 𝟙 _ := rfl
          erw [hVnat, hDnat, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
          exact h.symm
        have hec_nat : (p.left.app b).toFunctor.map ((i.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w)) ≫
            (p.left.naturality f).hom.toNatTrans.app ((i.app a).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w)) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map ((ecomm.hom.as.app a).toNatTrans.app ((ιZ_map.app a).toFunctor.obj w)) =
          (ecomm.hom.as.app b).toNatTrans.app (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w)) ≫
            (j.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) := by
          have h := congrArg (fun τ => τ.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w)) (ecomm.hom.as.naturality f)
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app] at h
          have hv := vcomp_nat_hom i p.left f ((ιZ_map.app a).toFunctor.obj w)
          erw [hv] at h
          erw [Category.assoc] at h
          exact h.symm
        have her_nat' := (er.hom.as.app b).toNatTrans.naturality ((iZ.naturality f).hom.toNatTrans.app w)
        have hiZ_nat : ((iZ.naturality f).hom.toNatTrans.app w).hom =
            (i.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) := by
          change (ιZ_i.naturality f).hom.toNatTrans.app w = _
          dsimp only [ιZ_i]
          erw [vcomp_nat_hom]
          have hid : (ιZ_map.naturality f).hom.toNatTrans.app w = 𝟙 _ := discSub (P := yoneda.obj U) _ _
          erw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
        have hjZ_nat : ((jZ.naturality f).hom.toNatTrans.app w).hom =
            eqToHom (hcod_eq b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w)).symm ≫
            (j.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcod_eq a w)) := by
          have h1 : ((jZ.vcomp (V.W.inclusionOver Y).left).naturality f).hom.toNatTrans.app w =
              ((jZ.naturality f).hom.toNatTrans.app w).hom := by
            erw [vcomp_nat_hom jZ (V.W.inclusionOver Y).left f w]; exact Category.comp_id _
          have h2 : ((ιZ_map.vcomp j).naturality f).hom.toNatTrans.app w =
              (j.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) := by
            erw [vcomp_nat_hom ιZ_map j f w]
            have hid : (ιZ_map.naturality f).hom.toNatTrans.app w = 𝟙 _ := discSub (P := yoneda.obj U) _ _
            erw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
          rw [← h1, ← h2]
          have h3 : ∀ {φ₁ φ₂ : (schemeStack Z).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor}
              (heq : φ₁ = φ₂),
              (φ₁.naturality f).hom.toNatTrans.app w =
                eqToHom (congrArg (fun φ => (φ.app b).toFunctor.obj (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w)) heq) ≫
                (φ₂.naturality f).hom.toNatTrans.app w ≫
                (Y.X.toSchPseudofunctor.map f).toFunctor.map
                  (eqToHom (congrArg (fun φ => (φ.app a).toFunctor.obj w) heq.symm)) := by
            intro φ₁ φ₂ heq; subst heq; simp
          exact h3 hjZ_comp
        erw [vcomp_nat_hom iZ r.left f w]
        change (((r.left.app b).toFunctor.map ((iZ.naturality f).hom.toNatTrans.app w)).hom ≫
            ((r.left.naturality f).hom.toNatTrans.app ((iZ.app a).toFunctor.obj w)).hom) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compHom a w) = _
        dsimp [compHom]
        rw [hjZ_nat]
        have hcod_cancel : eqToHom (hcod_eq b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w)) ≫
            eqToHom (hcod_eq b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w)).symm = 𝟙 _ := by
          rw [eqToHom_trans, eqToHom_refl]
        have her_nat'' : ((r.left.app b).toFunctor.map ((iZ.naturality f).hom.toNatTrans.app w)).hom ≫
            (er.hom.as.app b).toNatTrans.app ((D.W.toStack.toSchPseudofunctor.map f).toFunctor.obj ((iZ.app a).toFunctor.obj w)) =
          (er.hom.as.app b).toNatTrans.app ((iZ.app b).toFunctor.obj (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w)) ≫
            (p.left.app b).toFunctor.map ((iZ.naturality f).hom.toNatTrans.app w).hom := her_nat'
        erw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
        erw [← Category.assoc (((r.left.naturality f).hom.toNatTrans.app ((iZ.app a).toFunctor.obj w)).hom),
          her_nat, Category.assoc]
        erw [← Category.assoc (((r.left.app b).toFunctor.map ((iZ.naturality f).hom.toNatTrans.app w)).hom),
          her_nat'', hiZ_nat, Category.assoc]
        have hec' : (p.left.app b).toFunctor.map ((i.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w)) ≫
            (p.left.naturality f).hom.toNatTrans.app ((i.app a).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w)) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map ((ecomm.hom.as.app a).toNatTrans.app ((ιZ_map.app a).toFunctor.obj w)) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcod_eq a w)) =
          (ecomm.hom.as.app b).toNatTrans.app (((schemeStack U).toSchPseudofunctor.map f).toFunctor.obj ((ιZ_map.app a).toFunctor.obj w)) ≫
            (j.naturality f).hom.toNatTrans.app ((ιZ_map.app a).toFunctor.obj w) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcod_eq a w)) :=
          (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (Y.X.toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcod_eq a w))) hec_nat).trans
            (Category.assoc _ _ _)))
        erw [hec', ← Category.assoc (eqToHom (hcod_eq b _)), hcod_cancel, Category.id_comp]; rfl
      have hhi : ∀ (c : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack Z).toSchPseudofunctor.obj c),
          compHom c v ≫ compInv c v = 𝟙 _ := fun c v => by
        dsimp [compHom, compInv]
        have h1 : (ecomm.hom.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v) ≫
            (ecomm.inv.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v) = 𝟙 _ :=
          congrArg (fun (τ : _ ⟶ _) => (τ.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v)) ecomm.hom_inv_id
        have h2 : (er.hom.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v) ≫
            (er.inv.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v) = 𝟙 _ :=
          congrArg (fun (τ : _ ⟶ _) => (τ.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v)) er.hom_inv_id
        have hcod1 : eqToHom (hcod_eq c v) ≫ eqToHom (hcod_eq c v).symm = 𝟙 _ := by rw [eqToHom_trans, eqToHom_refl]
        erw [Category.id_comp, Category.id_comp]
        erw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom (hcod_eq c v)), hcod1, Category.id_comp]
        erw [← Category.assoc ((ecomm.hom.as.app c).toNatTrans.app _), h1, Category.id_comp, h2]; rfl
      have hih : ∀ (c : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack Z).toSchPseudofunctor.obj c),
          compInv c v ≫ compHom c v = 𝟙 _ := fun c v => by
        dsimp [compHom, compInv]
        have h1 : (er.inv.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v) ≫
            (er.hom.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v) = 𝟙 _ :=
          congrArg (fun (τ : _ ⟶ _) => (τ.as.app c).toNatTrans.app ((iZ.app c).toFunctor.obj v)) er.inv_hom_id
        have h2 : (ecomm.inv.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v) ≫
            (ecomm.hom.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v) = 𝟙 _ :=
          congrArg (fun (τ : _ ⟶ _) => (τ.as.app c).toNatTrans.app ((ιZ_map.app c).toFunctor.obj v)) ecomm.inv_hom_id
        have hcod2 : eqToHom (hcod_eq c v).symm ≫ eqToHom (hcod_eq c v) = 𝟙 _ := by rw [eqToHom_trans, eqToHom_refl]
        erw [Category.id_comp, Category.id_comp]
        erw [Category.assoc, Category.assoc, ← Category.assoc ((er.inv.as.app c).toNatTrans.app _), h1, Category.id_comp]
        erw [← Category.assoc ((ecomm.inv.as.app c).toNatTrans.app _), h2, Category.id_comp, hcod2]
      have hcomp_inv_nat : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
          (w : (schemeStack Z).toSchPseudofunctor.obj a),
          ((jZ.naturality f).hom.toNatTrans.app w).hom ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w) =
          compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            (((Pseudofunctor.StrongTrans.vcomp iZ r.left).naturality f).hom.toNatTrans.app w).hom := by
        intro a b f w
        have hnat := hcomp_nat f w
        have h1 := congrArg (fun m => compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            m ≫ (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w)) hnat
        have hmap_id : (Y.X.toSchPseudofunctor.map f).toFunctor.map (compHom a w) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, hhi, CategoryTheory.Functor.map_id]
        have hstep1 : compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            ((((Pseudofunctor.StrongTrans.vcomp iZ r.left).naturality f).hom.toNatTrans.app w).hom ≫
              (Y.X.toSchPseudofunctor.map f).toFunctor.map (compHom a w)) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w) =
            compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            (((Pseudofunctor.StrongTrans.vcomp iZ r.left).naturality f).hom.toNatTrans.app w).hom :=
          congrArg (compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫ ·)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmap_id).trans (Category.comp_id _)))
        have hstep2 : compInv b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
            (compHom b (((schemeStack Z).toSchPseudofunctor.map f).toFunctor.obj w) ≫
              ((jZ.naturality f).hom.toNatTrans.app w).hom) ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w) =
            ((jZ.naturality f).hom.toNatTrans.app w).hom ≫
            (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w) :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (Y.X.toSchPseudofunctor.map f).toFunctor.map (compInv a w))
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hih _ _)).trans (Category.id_comp _))))
        exact hstep2.symm.trans (h1.symm.trans hstep1)
      refine ⟨{
        hom := {
          as := {
            app := fun a => Cat.Hom₂.ofNatTrans
              { app := fun w => ObjectProperty.homMk (compHom a w)
                naturality := fun w₁ w₂ g => by
                  apply ObjectProperty.hom_ext
                  have hg : w₁ = w₂ := ULift.ext (Discrete.ext (hom_eq (yoneda.obj Z) g))
                  subst hg
                  rw [discSub (P := yoneda.obj Z) g (𝟙 w₁)]
                  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    Category.id_comp, Category.comp_id] }
            naturality := fun {a b} f => by
              ext w
              apply ObjectProperty.hom_ext
              exact (hcomp_nat f w).symm } }
        inv := {
          as := {
            app := fun a => Cat.Hom₂.ofNatTrans
              { app := fun w => ObjectProperty.homMk (compInv a w)
                naturality := fun w₁ w₂ g => by
                  apply ObjectProperty.hom_ext
                  have hg : w₁ = w₂ := ULift.ext (Discrete.ext (hom_eq (yoneda.obj Z) g))
                  subst hg
                  rw [discSub (P := yoneda.obj Z) g (𝟙 w₁)]
                  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    Category.id_comp, Category.comp_id] }
            naturality := fun {a b} f => by
              ext w
              apply ObjectProperty.hom_ext
              exact (hcomp_inv_nat f w).symm } }
        hom_inv_id := by
          ext a w
          apply ObjectProperty.hom_ext
          exact hhi a w
        inv_hom_id := by
          ext a w
          apply ObjectProperty.hom_ext
          exact hih a w }⟩
    exact ⟨Z, hZ_int, ιZ, hιZ_closed, zZ, iZ, jZ, hzZ_eq, hjZ_open, ejZ_ex, eiZ_ex, erZ_ex, hzZ_gp⟩
  obtain ⟨Z, hZInt, ιZ, hιZ_closed, zZ, iZ, jZ, hzZ_eq, hjZ_open, ⟨ejZ⟩, ⟨eiZ⟩, ⟨erZ⟩, hzZ_gp⟩ := hZ
  have hgen_D : ∀ O : Set (dmFiniteTypeProperStacks.points D.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) O →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack) O →
      StackPoints.ofScheme iZ (genericPoint Z) ∈ O := by
    intro O hO hOdense
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    obtain ⟨ιD, hιD_ce, hιD_eq⟩ := ClosedSubstack.exists_isClosedEmbedding_points D.W
    have hιD_pts : ιD = D.W.pointsMap := by
      funext x
      induction x using Quot.ind with
      | mk a => exact hιD_eq ⟨a.S, a.isSpecOfField, a.x⟩
    have hce : Topology.IsClosedEmbedding D.W.pointsMap := hιD_pts ▸ hιD_ce
    obtain ⟨O', hO'_open, hO'_pre⟩ := hce.isInducing.isOpen_iff.mp hO
    obtain ⟨q, -, hqO⟩ := hOdense.inter_open_nonempty Set.univ isOpen_univ
      ⟨StackPoints.ofScheme iZ (genericPoint Z), trivial⟩
    have hqO' : D.W.pointsMap q ∈ O' := by
      rw [← hO'_pre] at hqO
      exact hqO
    have hiz_in_O' : StackPoints.ofScheme i z ∈ O' := by
      have hq_cl : D.W.pointsMap q ∈ closure ({StackPoints.ofScheme i z} : Set (StackPoints X.X)) := by
        rw [hD]
        exact ⟨q, rfl⟩
      obtain ⟨y, hyO', hyz⟩ := mem_closure_iff.mp hq_cl O' hO'_open hqO'
      have hyz' : y = StackPoints.ofScheme i z := hyz
      exact hyz' ▸ hyO'
    have hpts_eq : D.W.pointsMap (StackPoints.ofScheme iZ (genericPoint Z)) = StackPoints.ofScheme i z := by
      have h1 : D.W.pointsMap (StackPoints.ofScheme iZ (genericPoint Z)) =
          StackPoints.ofScheme i (ιZ (genericPoint Z)) := by
        refine Quot.sound ⟨Spec (Z.residueField (genericPoint Z)),
          ⟨Z.residueField (genericPoint Z), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (ιZ.residueFieldMap (genericPoint Z)), ⟨?_⟩⟩
        have hmapComp : ∀ {A' B' C' : Scheme.{u}} (f₁ : A' ⟶ B') (f₂ : B' ⟶ C')
            (o : X.X.toSchPseudofunctor.obj ⟨op C'⟩),
            (X.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
              ((X.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) ≅
            (X.X.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o :=
          fun f₁ f₂ o =>
            ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o).symm
        have hstep0 : ((iZ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩).obj ≅
            (X.X.toSchPseudofunctor.map ιZ.op.toLoc).toFunctor.obj ((i.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
          have hpt1 : (show (schemeStack U).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨𝟙 Z ≫ ιZ⟩⟩).down.as =
              (((schemeStack U).toSchPseudofunctor.map ιZ.op.toLoc).toFunctor.obj ⟨⟨𝟙 U⟩⟩).down.as := by
            change 𝟙 Z ≫ ιZ = ιZ ≫ 𝟙 U
            simp
          let e0 : ((iZ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩).obj ≅
              (i.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z ≫ ιZ⟩⟩ :=
            { hom := (eiZ.hom.as.app ⟨op Z⟩).toNatTrans.app ⟨⟨𝟙 Z⟩⟩
              inv := (eiZ.inv.as.app ⟨op Z⟩).toNatTrans.app ⟨⟨𝟙 Z⟩⟩
              hom_inv_id := congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op Z⟩).toNatTrans.app ⟨⟨𝟙 Z⟩⟩) eiZ.hom_inv_id
              inv_hom_id := congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op Z⟩).toNatTrans.app ⟨⟨𝟙 Z⟩⟩) eiZ.inv_hom_id }
          exact e0 ≪≫
            (i.app ⟨op Z⟩).toFunctor.mapIso ⟨mkHom hpt1, mkHom hpt1.symm, discSub _ _, discSub _ _⟩ ≪≫
            (Cat.Hom.toNatIso (i.naturality ιZ.op.toLoc)).app ⟨⟨𝟙 U⟩⟩
        exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _ ≪≫
          (X.X.toSchPseudofunctor.map (Z.fromSpecResidueField (genericPoint Z)).op.toLoc).toFunctor.mapIso hstep0 ≪≫
          hmapComp (Z.fromSpecResidueField (genericPoint Z)) ιZ _ ≪≫
          eqToIso (by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
          (hmapComp (Spec.map (ιZ.residueFieldMap (genericPoint Z)))
            (U.fromSpecResidueField (ιZ (genericPoint Z))) _).symm
      rw [h1, ← hzZ_gp, hzZ_eq]
    rw [← hO'_pre]
    show D.W.pointsMap (StackPoints.ofScheme iZ (genericPoint Z)) ∈ O'
    rw [hpts_eq]
    exact hiz_in_O'
  have hW := exists_coarse_open_factor D V r A B g f jA jB modf hAAff hANe hjAOpen hjADense hsq
    Z iZ jZ erZ hgen_D
  obtain ⟨W, hWInt, u, huOpen, α, hαDom, β, hβDom, hαg, hβ_fac⟩ := hW
  let jW : StackInGroupoids.Hom (schemeStack W) V.W.toStack :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)) jZ
  have hjW : representableOpenImmersion _ _ jW :=
    openImmersion_vcomp_representableOpenImmersion u jZ hjZ_open
  have hβ_surj : Function.Surjective (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) :=
    coarse_map_functionFieldMap_surjective V B hBAff hBNe jB hjBOpen hjBDense W jW hjW β hβ_fac
  have hg_surj : Function.Surjective (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) := by
    have hcomp : AlgebraicGeometry.Scheme.Hom.functionFieldMap g ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) := by
      rw [← Scheme.Hom.functionFieldMap_comp α g]
      subst hαg
      rfl
    intro x
    obtain ⟨y, hy⟩ := hβ_surj (AlgebraicGeometry.Scheme.Hom.functionFieldMap α x)
    refine ⟨y, (AlgebraicGeometry.Scheme.Hom.functionFieldMap α).hom.injective ?_⟩
    calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) (AlgebraicGeometry.Scheme.Hom.functionFieldMap g y)
        = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g ≫ (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)) y := rfl
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) y := congrArg (fun φ => φ y) hcomp
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) x := hy
  let _ : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hg_bij : Function.Bijective (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom :=
    ⟨(AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.injective, hg_surj⟩
  let eLin : B.functionField ≃ₗ[B.functionField] A.functionField :=
    { toFun := fun b => (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) b
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r x => by
        change (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) (r * x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) r * (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x
        exact map_mul _ _ _
      invFun := Function.surjInv hg_surj
      left_inv := fun b => hg_bij.1 (Function.surjInv_eq hg_surj _)
      right_inv := fun a => Function.surjInv_eq hg_surj a }
  rw [← hdeg, ← eLin.finrank_eq, Module.finrank_self]

/-- Once the strict transform of a generic target point is fixed, it is the unique source
cycle generator contributing to that target generator under pushforward. -/
@[blueprint "birational_alg_space.coefficient_of_transform"]
theorem cyclePushforward_coeff_of_given_transform {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (U : Scheme.{u})
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (j : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hi : representableOpenImmersion _ _ i) (hj : representableOpenImmersion _ _ j)
    (hcomm : Nonempty
      (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from j)))
    (hpb : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence)
    (E : {E : IntegralClosedSubstack Y // E.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (z : U) (hz : IsGenericPoint (StackPoints.ofScheme j z) (Set.range E.1.W.pointsMap))
    (D : {D : IntegralClosedSubstack X // D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hD : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.1.W.pointsMap)) :
    ∀ D', cyclePushforward hX hY p hp k (Finsupp.single D' 1) E =
      (Finsupp.single D (1 : ℚ)) D' := by
  classical
  have hofScheme_vcomp : ∀ {A B : StackInGroupoids.{u}}
      (φ : StackInGroupoids.Hom A B)
      (f : dmFiniteTypeProperStacks.points A → dmFiniteTypeProperStacks.points B),
      (∀ a : StackFieldPoint A.toSchPseudofunctor,
        f (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) →
      ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) A) (s : T),
        f (dmFiniteTypeProperStacks.pointOfScheme A T t s) =
          dmFiniteTypeProperStacks.pointOfScheme B T (Pseudofunctor.StrongTrans.vcomp t φ) s := by
    intro A B φ f hf T t s
    change f (Quot.mk _ ⟨Spec (T.residueField s), _, _⟩) =
      Quot.mk _ ⟨Spec (T.residueField s), _, _⟩
    rw [hf ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩]
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (B.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (B.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField s)))))).symm.app _
  have hstab_one : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (W : IntegralClosedSubstack Z)
      (m : StackInGroupoids.Hom (schemeStack U) Z.X)
      (hm : representableOpenImmersion _ _ m),
      StackPoints.ofScheme m z ∈ Set.range W.W.pointsMap →
      genericStabilizerOrder Z W = 1 := by
    intro Z W m hm hmz
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.X) :=
      dmFiniteTypeProperStacks.pointsTopology Z.X
    have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
    obtain ⟨U', i', f', himm', hcompat', hdense', hn'⟩ :=
      Classical.epsilon_spec (genericStabilizerOrder_existsUnique Z W).exists
    have hopen' : IsOpen (Set.range f') :=
      representableOpenImmersion_points_range_isOpen i'.left himm'.2.2.2.2.2.2 f' hcompat'
    have hne' : (Set.range f').Nonempty :=
      haveI := hdense'.nonempty
      Set.range_nonempty f'
    obtain ⟨fm, hfm_cont, hfm_eq⟩ := stackPoints_map_continuous m
    have hfm_compat := hofScheme_vcomp m fm hfm_eq
    have hopen_m : IsOpen (Set.range fm) :=
      representableOpenImmersion_points_range_isOpen m hm fm hfm_compat
    obtain ⟨ιW, hιW_emb, hιW_eq⟩ := W.W.exists_isClosedEmbedding_points
    have hιW_eq_pm : ιW = W.W.pointsMap := by
      funext q
      induction q using Quot.ind with
      | mk b => exact hιW_eq ⟨b.S, b.isSpecOfField, b.x⟩
    have hpre_open : IsOpen (ιW ⁻¹' Set.range fm) := hopen_m.preimage hιW_emb.continuous
    have hpre_ne : (ιW ⁻¹' Set.range fm).Nonempty := by
      rw [hιW_eq_pm]
      obtain ⟨w0, hw0⟩ := hmz
      refine ⟨w0, ?_⟩
      change W.W.pointsMap w0 ∈ Set.range fm
      rw [hw0]
      let idU : StackInGroupoids.Hom (schemeStack U) (schemeStack U) :=
        Pseudofunctor.StrongTrans.id _
      refine ⟨StackPoints.ofScheme idU z, ?_⟩
      have h1 := hfm_compat U idU z
      refine h1.trans ?_
      change StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp idU m) z =
        StackPoints.ofScheme m z
      refine Quot.sound ⟨Spec (U.residueField z),
        ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (Z.X.toSchPseudofunctor.map (U.fromSpecResidueField z).op.toLoc).toFunctor.mapIso
          ((m.app _).toFunctor.mapIso (Iso.refl _)) ≪≫
        (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId _)).symm.app _
    obtain ⟨q, hq_m, hq'⟩ := (hopen'.dense hne').inter_open_nonempty _ hpre_open hpre_ne
    obtain ⟨⟨S, hS, y⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨k0, hk0, ⟨e0⟩⟩ := id hS
    let _ : Field k0 := hk0.toField
    let F : Type u := AlgebraicClosure k0
    let gF : Spec (.of F) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap k0 F)) ≫ e0.inv
    let w : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of F))⟩ :=
      (W.W.toStack.toSchPseudofunctor.map gF.op.toLoc).toFunctor.obj y
    have hclass : (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w⟩) =
        Quot.mk _ ⟨S, hS, y⟩ :=
      Quot.sound ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, 𝟙 _, gF,
        ⟨(Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (.of F)))))).app w⟩⟩
    obtain ⟨x', ⟨ex'⟩⟩ := representableOpenImmersion_lift_field_point i'.left himm'.2.2.2.2.2.2 f'
      hcompat' F w (Set.mem_of_eq_of_mem hclass hq')
    have hclass_Z : (show dmFiniteTypeProperStacks.points Z.X from
        Quot.mk _ ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w.obj⟩) ∈
        Set.range fm := by
      have h1 : ιW (Quot.mk _ ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w⟩) =
          Quot.mk _ ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w.obj⟩ :=
        hιW_eq ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w⟩
      have h2 : ιW (Quot.mk _ ⟨Spec (.of F), ⟨.of F, Field.toIsField F, ⟨Iso.refl _⟩⟩, w⟩) =
          ιW (Quot.mk _ ⟨S, hS, y⟩) := congrArg ιW hclass
      exact Set.mem_of_eq_of_mem (h1.symm.trans h2) hq_m
    obtain ⟨uF, ⟨euF⟩⟩ := representableOpenImmersion_lift_field_point m hm fm hfm_compat F w.obj
      hclass_Z
    have hsub_aut_m : Subsingleton (Aut ((m.app ⟨op (Spec (.of F))⟩).toFunctor.obj uF)) := by
      obtain ⟨-, -, hrep⟩ := hm
      obtain ⟨R, V, eR, hιR⟩ := hrep U m
      let b : Scheme.{u}ᵒᵖ := op (Spec (.of F))
      let ι : V ⟶ U := yoneda.preimage (eR.inv ≫ R.toBase)
      have _ : IsOpenImmersion ι := hιR
      have hιapp : ∀ x : R.space.obj b, eR.hom.app b x ≫ ι = R.toBase.app b x := fun x => by
        rw [show eR.hom.app b x ≫ ι = (yoneda.map ι).app b (eR.hom.app b x) from rfl,
          Functor.map_preimage]
        simp
      have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
      refine ⟨fun α β => ?_⟩
      have h_eq_one : ∀ γ : Aut ((m.app ⟨b⟩).toFunctor.obj uF), γ = Aut.of (Iso.refl _) := by
        intro γ
        let P₁ : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (m.app ⟨b⟩).toFunctor :=
          ⟨uF, uF, γ.asIso⟩
        let P₂ : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (m.app ⟨b⟩).toFunctor :=
          ⟨uF, uF, Iso.refl _⟩
        let r₁ := (R.equiv b).objPreimage P₁
        let r₂ := (R.equiv b).objPreimage P₂
        have hr₁ : R.toBase.app b r₁.down.as = uF.down.as :=
          hom_eq (yoneda.obj U) ((R.equiv b).objObjPreimageIso P₁).hom.snd
        have hr₂ : R.toBase.app b r₂.down.as = uF.down.as :=
          hom_eq (yoneda.obj U) ((R.equiv b).objObjPreimageIso P₂).hom.snd
        have hcomp : eR.hom.app b r₁.down.as ≫ ι = eR.hom.app b r₂.down.as ≫ ι :=
          (hιapp _).trans (hr₁.trans (hr₂.symm.trans (hιapp _).symm))
        have he_eq : eR.hom.app b r₁.down.as = eR.hom.app b r₂.down.as :=
          (cancel_mono ι).mp hcomp
        have hr_as : r₁.down.as = r₂.down.as := by
          have h := congrArg (eR.inv.app b) he_eq
          have h1 : eR.inv.app b (eR.hom.app b r₁.down.as) = r₁.down.as :=
            congrFun (congrArg (fun f => f.app b) eR.hom_inv_id) r₁.down.as
          have h2 : eR.inv.app b (eR.hom.app b r₂.down.as) = r₂.down.as :=
            congrFun (congrArg (fun f => f.app b) eR.hom_inv_id) r₂.down.as
          exact h1.symm.trans (h.trans h2)
        have hr_eq : r₁ = r₂ := by
          rcases r₁ with ⟨⟨a₁⟩⟩
          rcases r₂ with ⟨⟨a₂⟩⟩
          dsimp at hr_as
          subst hr_as
          rfl
        let k : P₁ ⟶ P₂ :=
          ((R.equiv b).objObjPreimageIso P₁).inv ≫
            eqToHom (congrArg (R.equiv b).obj hr_eq) ≫
            ((R.equiv b).objObjPreimageIso P₂).hom
        have hdisc_sub : ∀ (a c : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩)
            (f g : a ⟶ c), f = g := fun _ _ f g => Subsingleton.elim f g
        have hkf : (k.fst : uF ⟶ uF) = 𝟙 uF := hdisc_sub uF uF k.fst (𝟙 uF)
        have hks : (k.snd : uF ⟶ uF) = 𝟙 uF := hdisc_sub uF uF k.snd (𝟙 uF)
        have hkw := k.w
        change (m.app ⟨b⟩).toFunctor.map (k.fst : uF ⟶ uF) ≫ 𝟙 _ =
          γ.asIso.hom ≫ (m.app ⟨b⟩).toFunctor.map (k.snd : uF ⟶ uF) at hkw
        rw [hkf, hks, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hkw
        exact Aut.ext (Iso.ext hkw.symm)
      exact (h_eq_one α).trans (h_eq_one β).symm
    let equivAut : ∀ {C : Type (u + 1)} [Category.{u} C] {x y : C}, (x ≅ y) → (Aut x ≃ Aut y) :=
      fun e =>
        { toFun := fun α => Aut.of (e.symm ≪≫ α.asIso ≪≫ e)
          invFun := fun β => Aut.of (e ≪≫ β.asIso ≪≫ e.symm)
          left_inv := fun α => Aut.ext (Iso.ext (by simp))
          right_inv := fun β => Aut.ext (Iso.ext (by simp)) }
    have hsub_aut_w : Subsingleton (Aut w) := by
      have _ : Subsingleton (Aut w.obj) := (equivAut euF).symm.subsingleton
      refine ⟨fun α β => ?_⟩
      have hhom : α.asIso.hom.hom = β.asIso.hom.hom := by
        let α' : Aut w.obj := Aut.of (Iso.mk α.asIso.hom.hom α.asIso.inv.hom
          (congrArg (·.hom) α.asIso.hom_inv_id) (congrArg (·.hom) α.asIso.inv_hom_id))
        let β' : Aut w.obj := Aut.of (Iso.mk β.asIso.hom.hom β.asIso.inv.hom
          (congrArg (·.hom) β.asIso.hom_inv_id) (congrArg (·.hom) β.asIso.inv_hom_id))
        exact congrArg (fun a => a.asIso.hom) (Subsingleton.elim α' β')
      refine Aut.ext (Iso.ext ?_)
      generalize h1 : α.asIso.hom = f
      generalize h2 : β.asIso.hom = g
      rw [h1, h2] at hhom
      cases f
      cases g
      congr
    have _ : Unique (Aut w) := ⟨⟨Aut.of (Iso.refl w)⟩, fun a => Subsingleton.elim a _⟩
    have hcard_w : Nat.card (Aut w) = 1 := Nat.card_unique
    have hcard_eq : Nat.card (Aut ((i'.left.app ⟨op (Spec (.of F))⟩).toFunctor.obj x')) =
        Nat.card (Aut w) :=
      Nat.card_congr (equivAut ex')
    exact (hn' F x').2.symm.trans (hcard_eq.trans hcard_w)
  have hspecField_pts : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K0, hK0, ⟨e0⟩⟩ := hS
    let _ := hK0.toField
    let e0 : S ≅ Spec (CommRingCat.of K0) := e0
    refine ⟨⟨fun a b => ?_⟩, ⟨e0.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e0 a, ← Scheme.hom_inv_apply e0 b,
      Subsingleton.elim (e0.hom a) (e0.hom b)]
  have hofScheme_cont_inj_open : ∀ {Z : StackInGroupoids.{u}}
      (m : StackInGroupoids.Hom (schemeStack U) Z)
      (_ : representableOpenImmersion _ _ m),
      @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace Z) (StackPoints.ofScheme m) ∧
      Function.Injective (StackPoints.ofScheme m) ∧
      @IsOpenMap _ _ inferInstance (StackPoints.instTopologicalSpace Z) (StackPoints.ofScheme m) := by
    intro Z m hm
    let _ : TopologicalSpace (StackPoints Z) := StackPoints.instTopologicalSpace Z
    have hcont : Continuous (StackPoints.ofScheme m) :=
      continuous_iSup_rng (i := U) (continuous_iSup_rng (i := m) continuous_coinduced_rng)
    have hinj : Function.Injective (StackPoints.ofScheme m) := by
      intro u₁ u₂ hu
      obtain ⟨L, hL, iU₁, iU₂, hi₁, hi₂, ⟨e⟩⟩ :=
        pointedEtaleChartRefinementCommonFieldPoint m m u₁ u₂ hu
      obtain ⟨-, -, hrep⟩ := hm
      obtain ⟨R, V, eR, hιR⟩ := hrep U m
      let b : Scheme.{u}ᵒᵖ := op L
      let ι : V ⟶ U := yoneda.preimage (eR.inv ≫ R.toBase)
      have _ : IsOpenImmersion ι := hιR
      have hιapp : ∀ x : R.space.obj b, eR.hom.app b x ≫ ι = R.toBase.app b x := fun x => by
        rw [show eR.hom.app b x ≫ ι = (yoneda.map ι).app b (eR.hom.app b x) from rfl,
          Functor.map_preimage]
        simp
      have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
      let P₁ : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (m.app ⟨b⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk iU₁), ULift.up (Discrete.mk iU₂), e⟩
      let P₂ : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (m.app ⟨b⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk iU₂), ULift.up (Discrete.mk iU₂), Iso.refl _⟩
      let r₁ := (R.equiv b).objPreimage P₁
      let r₂ := (R.equiv b).objPreimage P₂
      have hr₁ : R.toBase.app b r₁.down.as = iU₂ :=
        hom_eq (yoneda.obj U) ((R.equiv b).objObjPreimageIso P₁).hom.snd
      have hr₂ : R.toBase.app b r₂.down.as = iU₂ :=
        hom_eq (yoneda.obj U) ((R.equiv b).objObjPreimageIso P₂).hom.snd
      have he_eq : eR.hom.app b r₁.down.as = eR.hom.app b r₂.down.as :=
        (cancel_mono ι).mp ((hιapp _).trans (hr₁.trans (hr₂.symm.trans (hιapp _).symm)))
      have hr_as : r₁.down.as = r₂.down.as := by
        have h := congrArg (eR.inv.app b) he_eq
        have h1 : eR.inv.app b (eR.hom.app b r₁.down.as) = r₁.down.as :=
          congrFun (congrArg (fun f => f.app b) eR.hom_inv_id) r₁.down.as
        have h2 : eR.inv.app b (eR.hom.app b r₂.down.as) = r₂.down.as :=
          congrFun (congrArg (fun f => f.app b) eR.hom_inv_id) r₂.down.as
        exact h1.symm.trans (h.trans h2)
      have hr_eq : r₁ = r₂ := by
        rcases r₁ with ⟨⟨a₁⟩⟩
        rcases r₂ with ⟨⟨a₂⟩⟩
        dsimp at hr_as
        subst hr_as
        rfl
      let k : P₁ ⟶ P₂ :=
        ((R.equiv b).objObjPreimageIso P₁).inv ≫
          eqToHom (congrArg (R.equiv b).obj hr_eq) ≫
          ((R.equiv b).objObjPreimageIso P₂).hom
      have hiU_eq : iU₁ = iU₂ := hom_eq (yoneda.obj U) k.fst
      obtain ⟨l⟩ := (hspecField_pts hL).2
      rw [← hi₁ l, hiU_eq, hi₂ l]
    have hopen : IsOpenMap (StackPoints.ofScheme m) := by
      intro W hW
      show @IsOpen _ (StackPoints.instTopologicalSpace Z) (StackPoints.ofScheme m '' W)
      simp only [isOpen_iSup_iff, isOpen_coinduced]
      intro T t
      obtain ⟨-, -, hrep⟩ := hm
      obtain ⟨R, V, eR, hιR⟩ := hrep T t
      let ι : V ⟶ T := yoneda.preimage (eR.inv ≫ R.toBase)
      have _ : IsOpenImmersion ι := hιR
      have hιapp : ∀ {A : Scheme.{u}} (x : R.space.obj (op A)),
          eR.hom.app (op A) x ≫ ι = R.toBase.app (op A) x := fun x => by
        rw [show eR.hom.app (op _) x ≫ ι = (yoneda.map ι).app (op _) (eR.hom.app (op _) x) from rfl,
          Functor.map_preimage]
        simp
      have _ : (R.equiv (op V)).IsEquivalence := R.isEquivalence (op V)
      let r0 : R.space.obj (op V) := eR.inv.app (op V) (𝟙 V)
      let P0 := (R.equiv (op V)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V))) from ⟨⟨r0⟩⟩)
      let fst : V ⟶ U := P0.fst.down.as
      have hfst_pt : ∀ v : V, StackPoints.ofScheme t (ι v) = StackPoints.ofScheme m (fst v) := by
        intro v
        have hι_eq : P0.snd.down.as = ι := by
          have h2 : eR.hom.app (op V) r0 = 𝟙 V := by
            simp only [r0]
            rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
            rfl
          have h3 := hιapp r0
          rw [h2, Category.id_comp] at h3
          exact h3.symm
        have discIso : ∀ {A : Scheme.{u}} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj A)).obj ⟨op V⟩},
            pt (yoneda.obj A) M = pt (yoneda.obj A) N → (M ≅ N) := fun h =>
          ⟨homOfEq _ h, homOfEq _ h.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        have pnat : ∀ {A : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack A) Z) (g : V ⟶ A),
            (q.app ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ A)) from ⟨⟨g⟩⟩) ≅
              (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                ((q.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)) :=
          fun q g => (q.app _).toFunctor.mapIso (discIso (by exact (Category.comp_id g).symm)) ≪≫
            (Cat.Hom.toNatIso (q.naturality g.op.toLoc)).app _
        have mapComp : ∀ {A B C : Scheme.{u}} (g₁ : A ⟶ B) (g₂ : B ⟶ C)
            (o : Z.toSchPseudofunctor.obj ⟨op C⟩),
            (Z.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
                ((Z.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj o) ≅
              (Z.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj o :=
          fun g₁ g₂ o =>
            ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app o).symm
        have ofObj_map : ∀ {A C : Scheme.{u}} (g : A ⟶ C) (o : Z.toSchPseudofunctor.obj ⟨op C⟩)
            (a : A),
            StackPoints.ofObj ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj o) a =
              StackPoints.ofObj o (g a) := by
          intro A C g o a
          apply Quot.sound
          refine ⟨Spec (A.residueField a), ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, Spec.map (g.residueFieldMap a), ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _ ≪≫ mapComp _ _ _ ≪≫
            eqToIso (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
            (mapComp _ _ _).symm
        have ofObj_iso : ∀ {o₁ o₂ : Z.toSchPseudofunctor.obj ⟨op V⟩},
            (o₁ ≅ o₂) → StackPoints.ofObj o₁ v = StackPoints.ofObj o₂ v := fun e =>
          Quot.sound ⟨Spec (V.residueField v),
            ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
            ⟨(Z.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
              ((Z.toSchPseudofunctor.map (V.fromSpecResidueField v).op.toLoc).toFunctor.mapIso e)⟩⟩
        have eIso : (Z.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ≅
            (Z.toSchPseudofunctor.map fst.op.toLoc).toFunctor.obj
              ((m.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) :=
          (pnat t ι).symm ≪≫ (t.app ⟨op V⟩).toFunctor.mapIso (discIso hι_eq.symm) ≪≫
            P0.iso.symm ≪≫ pnat m fst
        calc StackPoints.ofScheme t (ι v)
            = StackPoints.ofObj ((Z.toSchPseudofunctor.map ι.op.toLoc).toFunctor.obj
                ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) v := (ofObj_map ι _ v).symm
          _ = StackPoints.ofObj ((Z.toSchPseudofunctor.map fst.op.toLoc).toFunctor.obj
                ((m.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)) v := ofObj_iso eIso
          _ = StackPoints.ofScheme m (fst v) := ofObj_map fst _ v
      have hset : StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme m '' W) = ι '' (fst ⁻¹' W) := by
        ext s
        constructor
        · rintro ⟨u, huW, huEq⟩
          obtain ⟨L, hL, iU, jT, hiU, hjT, ⟨e⟩⟩ :=
            pointedEtaleChartRefinementCommonFieldPoint m t u s huEq
          have _ : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
          let PL : Limits.CategoricalPullback (m.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
            ⟨⟨⟨iU⟩⟩, ⟨⟨jT⟩⟩, e⟩
          let rL := (R.equiv (op L)).objPreimage PL
          have hrL : R.toBase.app (op L) rL.down.as = jT :=
            hom_eq (yoneda.obj T) ((R.equiv (op L)).objObjPreimageIso PL).hom.snd
          let gL : L ⟶ V := eR.hom.app (op L) rL.down.as
          have hgL : gL ≫ ι = jT := (hιapp _).trans hrL
          obtain ⟨l⟩ := (hspecField_pts hL).2
          have hιv : ι (gL l) = s := by
            rw [← Scheme.Hom.comp_apply gL ι l, hgL, hjT l]
          have hfstv : fst (gL l) = u := by
            apply hinj
            rw [← hfst_pt (gL l), hιv, huEq]
          exact ⟨gL l, show fst (gL l) ∈ W from hfstv.symm ▸ huW, hιv⟩
        · rintro ⟨v, hvW, rfl⟩
          exact ⟨fst v, hvW, (hfst_pt v).symm⟩
      rw [hset]
      exact ι.isOpenEmbedding.isOpenMap _ (hW.preimage fst.continuous)
    exact ⟨hcont, hinj, hopen⟩
  obtain ⟨fp, hfp_cont, hfp_eq⟩ := stackPoints_map_continuous p.left
  have hfp_compat := hofScheme_vcomp p.left fp hfp_eq
  have hfp_iff : ∀ (x : StackPoints X.X) (u : U),
      fp x = StackPoints.ofScheme j u ↔ x = StackPoints.ofScheme i u := by
    obtain ⟨ecomm⟩ := hcomm
    have hfp_i : ∀ u : U, fp (StackPoints.ofScheme i u) = StackPoints.ofScheme j u := by
      intro u
      have h1 := hfp_compat U i u
      refine h1.trans ?_
      refine Quot.sound ⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (Y.X.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.mapIso
          (Iso.mk ((ecomm.hom.as.app ⟨op U⟩).toNatTrans.app ⟨⟨𝟙 U⟩⟩)
            ((ecomm.inv.as.app ⟨op U⟩).toNatTrans.app ⟨⟨𝟙 U⟩⟩)
            (congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op U⟩).toNatTrans.app ⟨⟨𝟙 U⟩⟩) ecomm.hom_inv_id)
            (congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op U⟩).toNatTrans.app ⟨⟨𝟙 U⟩⟩) ecomm.inv_hom_id)) ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).symm.app _
    intro x u
    constructor
    · intro hfx
      induction x using Quot.ind with
      | mk a =>
        have pullComp : ∀ {Z : StackInGroupoids.{u}} {A B C : Scheme.{u}}
            (f₁ : A ⟶ B) (f₂ : B ⟶ C) (o : Z.toSchPseudofunctor.obj ⟨op C⟩),
            (Z.toSchPseudofunctor.map (f₁ ≫ f₂).op.toLoc).toFunctor.obj o ≅
              (Z.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
                ((Z.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj o) := by
          intro Z A B C f₁ f₂ o
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp f₂.op.toLoc f₁.op.toLoc)).app o
        have commonExt : ∀ (a₁ a₂ : StackFieldPoint Y.X.toSchPseudofunctor),
            (Quot.mk _ a₁ : StackPoints Y.X) = Quot.mk _ a₂ →
            ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (f₁ : L ⟶ a₁.S) (f₂ : L ⟶ a₂.S),
              Nonempty ((Y.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj a₁.x ≅
                (Y.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj a₂.x) := by
          intro a₁ a₂ h
          have he := Quot.eqvGen_exact h
          clear h
          induction he with
          | rel a₁ a₂ h => exact h
          | refl a₁ => exact ⟨a₁.S, a₁.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
          | symm a₁ a₂ _ ih =>
            obtain ⟨L, hL, f₁, f₂, ⟨e⟩⟩ := ih
            exact ⟨L, hL, f₂, f₁, ⟨e.symm⟩⟩
          | trans a₁ a₂ a₃ _ _ ih₁ ih₂ =>
            obtain ⟨L, hL, f₁, f₂, ⟨e₁⟩⟩ := ih₁
            obtain ⟨M, hM, g₁, g₂, ⟨e₂⟩⟩ := ih₂
            obtain ⟨ptL⟩ := (hspecField_pts hL).2
            obtain ⟨ptM⟩ := (hspecField_pts hM).2
            obtain ⟨w0, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
              (f := f₂) (g := g₁) ptL ptM ((hspecField_pts a₂.isSpecOfField).1.elim _ _)
            let P := Limits.pullback f₂ g₁
            let t₁ : Spec (P.residueField w0) ⟶ L := P.fromSpecResidueField w0 ≫ Limits.pullback.fst f₂ g₁
            let t₂ : Spec (P.residueField w0) ⟶ M := P.fromSpecResidueField w0 ≫ Limits.pullback.snd f₂ g₁
            have hcond : t₁ ≫ f₂ = t₂ ≫ g₁ := by
              simp [t₁, t₂, Category.assoc, Limits.pullback.condition]
            refine ⟨Spec (P.residueField w0), ⟨P.residueField w0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              t₁ ≫ f₁, t₂ ≫ g₂, ⟨?_⟩⟩
            exact pullComp t₁ f₁ a₁.x ≪≫
              (Y.X.toSchPseudofunctor.map t₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
              (pullComp t₁ f₂ a₂.x).symm ≪≫ eqToIso (by rw [hcond]) ≪≫
              pullComp t₂ g₁ a₂.x ≪≫
              (Y.X.toSchPseudofunctor.map t₂.op.toLoc).toFunctor.mapIso e₂ ≪≫
              (pullComp t₂ g₂ a₃.x).symm
        have hfx' : (Quot.mk _ ⟨a.S, a.isSpecOfField, (p.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ : StackPoints Y.X) =
            StackPoints.ofScheme j u := (hfp_eq ⟨a.S, a.isSpecOfField, a.x⟩).symm.trans hfx
        obtain ⟨L, hL, f₁, f₂, ⟨eY⟩⟩ := commonExt _ _ hfx'
        let uL : L ⟶ U := f₂ ≫ U.fromSpecResidueField u
        let uObj : (schemeStack U).toSchPseudofunctor.obj ⟨op L⟩ := ⟨⟨uL⟩⟩
        have natApp : ∀ {Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom (schemeStack U) Z)
            (g : L ⟶ U),
            (q.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
              (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := fun q g =>
          eqToIso (congrArg (q.app ⟨op L⟩).toFunctor.obj
              (show ULift.up (Discrete.mk g) = ULift.up (Discrete.mk (g ≫ 𝟙 U)) by simp)) ≪≫
            (Cat.Hom.toNatIso (q.naturality g.op.toLoc)).app ⟨⟨𝟙 U⟩⟩
        have eQ₁ : (p.left.app ⟨op L⟩).toFunctor.obj
              ((X.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj a.x) ≅
            (j.app ⟨op L⟩).toFunctor.obj uObj :=
          (Cat.Hom.toNatIso (p.left.naturality f₁.op.toLoc)).app a.x ≪≫ eY ≪≫
            (pullComp f₂ (U.fromSpecResidueField u) _).symm ≪≫ (natApp j uL).symm
        have eQ₂ : (p.left.app ⟨op L⟩).toFunctor.obj ((i.app ⟨op L⟩).toFunctor.obj uObj) ≅
            (j.app ⟨op L⟩).toFunctor.obj uObj :=
          Iso.mk ((ecomm.hom.as.app ⟨op L⟩).toNatTrans.app uObj)
            ((ecomm.inv.as.app ⟨op L⟩).toNatTrans.app uObj)
            (congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op L⟩).toNatTrans.app uObj) ecomm.hom_inv_id)
            (congrArg (fun (τ : _ ⟶ _) => (τ.as.app ⟨op L⟩).toNatTrans.app uObj) ecomm.inv_hom_id)
        let Q₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left j).obj ⟨op L⟩ :=
          ⟨(X.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj a.x, uObj, eQ₁⟩
        let Q₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left j).obj ⟨op L⟩ :=
          ⟨(i.app ⟨op L⟩).toFunctor.obj uObj, uObj, eQ₂⟩
        have _ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨op L⟩).toFunctor.IsEquivalence :=
          hpb (op L)
        let F := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨op L⟩).toFunctor
        let kQ : Q₁ ⟶ Q₂ := F.preimage (𝟙 uObj)
        have _ : IsIso kQ := isIso_of_reflects_iso kQ F
        let eX : (X.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj a.x ≅
            (i.app ⟨op L⟩).toFunctor.obj uObj :=
          ⟨kQ.fst, (inv kQ).fst,
            congrArg Limits.CategoricalPullback.Hom.fst (IsIso.hom_inv_id kQ),
            congrArg Limits.CategoricalPullback.Hom.fst (IsIso.inv_hom_id kQ)⟩
        refine Quot.sound ⟨L, hL, f₁, f₂, ⟨?_⟩⟩
        exact eX ≪≫ natApp i uL ≪≫ pullComp f₂ (U.fromSpecResidueField u) _
    · rintro rfl
      exact hfp_i u
  have hInt_eq_of_range : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (W₁ W₂ : IntegralClosedSubstack Z),
      Set.range W₁.W.pointsMap = Set.range W₂.W.pointsMap → W₁ = W₂ := by
    intro Z W₁ W₂ hrange
    have hle : ∀ (V₁ V₂ : IntegralClosedSubstack Z),
        Set.range V₁.W.pointsMap = Set.range V₂.W.pointsMap → V₁.W ≤ V₂.W := by
      intro V₁ V₂ hr
      apply ClosedSubstack.le_iff.mpr
      intro T s hs
      refine IntegralClosedSubstack.map_mem_of_fieldPoints V₁ (V₁.W.inclusionOver Z).left V₂.W
        (fun a => ?_) T ⟨s, hs⟩
      obtain ⟨q, hq⟩ : V₁.W.pointsMap (show dmFiniteTypeProperStacks.points V₁.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range V₂.W.pointsMap := hr ▸ ⟨_, rfl⟩
      induction q using Quot.ind with
      | mk b =>
        exact ClosedSubstack.mem_of_points_eq V₂.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
    have hW : W₁.W = W₂.W := le_antisymm (hle W₁ W₂ hrange) (hle W₂ W₁ hrange.symm)
    obtain ⟨s₁, f₁, d₁, C₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩ := W₁
    obtain ⟨s₂, f₂, d₂, C₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩ := W₂
    simp only at hW
    subst hW
    obtain ⟨U0, p0, he0, hs0⟩ := ex₁
    obtain rfl : dim₁ = dim₂ := (hdim₁ U0 p0 he0 hs0).symm.trans (hdim₂ U0 p0 he0 hs0)
    rfl
  intro D'
  obtain ⟨V, r, d, hr_proper, hr_comm, hr_dense, hr_deg, hpos, hneg⟩ :=
    cyclePushforward_single_spec hX hY p hp k D'
  have hVE_iff : V = E.1 ↔ D' = D := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      StackPoints.instTopologicalSpace X.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      StackPoints.instTopologicalSpace Y.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      StackPoints.instTopologicalSpace X.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
      StackPoints.instTopologicalSpace Y.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D'.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points D.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points E.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hD_cl : closure {StackPoints.ofScheme i z} = Set.range D.1.W.pointsMap := hD
    have hz_cl : closure {StackPoints.ofScheme j z} = Set.range E.1.W.pointsMap := hz
    obtain ⟨ιV, hιV_emb, hιV_eq⟩ := V.W.exists_isClosedEmbedding_points
    obtain ⟨ιD', hιD'_emb, hιD'_eq⟩ := D'.1.W.exists_isClosedEmbedding_points
    obtain ⟨ιD, hιD_emb, hιD_eq⟩ := D.1.W.exists_isClosedEmbedding_points
    obtain ⟨ιE, hιE_emb, hιE_eq⟩ := E.1.W.exists_isClosedEmbedding_points
    have hpmV : ιV = V.W.pointsMap := by
      funext q; induction q using Quot.ind with | mk b => exact hιV_eq ⟨b.S, b.isSpecOfField, b.x⟩
    have hpmD' : ιD' = D'.1.W.pointsMap := by
      funext q; induction q using Quot.ind with | mk b => exact hιD'_eq ⟨b.S, b.isSpecOfField, b.x⟩
    have hpmD : ιD = D.1.W.pointsMap := by
      funext q; induction q using Quot.ind with | mk b => exact hιD_eq ⟨b.S, b.isSpecOfField, b.x⟩
    have hpmE : ιE = E.1.W.pointsMap := by
      funext q; induction q using Quot.ind with | mk b => exact hιE_eq ⟨b.S, b.isSpecOfField, b.x⟩
    have hclV_isClosed : IsClosed (Set.range V.W.pointsMap) := hpmV ▸ hιV_emb.isClosed_range
    have hclD'_isClosed : IsClosed (Set.range D'.1.W.pointsMap) := hpmD' ▸ hιD'_emb.isClosed_range
    have hclD_isClosed : IsClosed (Set.range D.1.W.pointsMap) := hpmD ▸ hιD_emb.isClosed_range
    have hclE_isClosed : IsClosed (Set.range E.1.W.pointsMap) := hpmE ▸ hιE_emb.isClosed_range
    have hV_range : Set.range V.W.pointsMap = closure (fp '' Set.range D'.1.W.pointsMap) := by
      obtain ⟨er⟩ := hr_comm
      have hpt : ∀ a : StackFieldPoint D'.1.W.toStack.toSchPseudofunctor,
          V.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField,
              (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) =
            fp (D'.1.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := by
        intro a
        have hstep1 : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x).obj⟩ : StackPoints Y.X) =
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (p.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩ := by
          refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          let m : ((V.W.inclusionOver Y).left.app ⟨op a.S⟩).toFunctor.obj
                ((r.left.app ⟨op a.S⟩).toFunctor.obj a.x) ⟶
              (p.left.app ⟨op a.S⟩).toFunctor.obj
                (((D'.1.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
            (er.hom.as.app ⟨op a.S⟩).toNatTrans.app a.x
          have hm := (Y.X.isGroupoid a.S).all_isIso m
          exact (Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso (@asIso _ _ _ _ m hm)
        exact hstep1.trans (hfp_eq ⟨a.S, a.isSpecOfField, a.x.obj⟩).symm
      have himg : V.W.pointsMap '' {y | ∃ a : StackFieldPoint D'.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
          fp '' Set.range D'.1.W.pointsMap := by
        ext y
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨_, ⟨_, rfl⟩, (hpt a).symm⟩
        · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
          induction q using Quot.ind with
          | mk b =>
            exact ⟨_, ⟨⟨b.S, b.isSpecOfField, b.x⟩, rfl⟩, hpt ⟨b.S, b.isSpecOfField, b.x⟩⟩
      apply le_antisymm
      · rw [← himg, ← hpmV, ← Set.image_univ, ← hr_dense.closure_eq]
        exact image_closure_subset_closure_image hιV_emb.continuous
      · exact closure_minimal (himg ▸ Set.image_subset_range _ _) hclV_isClosed
    have hi_prop := hofScheme_cont_inj_open i hi
    have hj_prop := hofScheme_cont_inj_open j hj
    constructor
    · intro hVE
      have hV_eq_E : closure (fp '' Set.range D'.1.W.pointsMap) = Set.range E.1.W.pointsMap :=
        hV_range.symm.trans (congrArg (fun W : IntegralClosedSubstack Y => Set.range W.W.pointsMap) hVE)
      have hiz_mem : StackPoints.ofScheme i z ∈ Set.range D'.1.W.pointsMap := by
        let S' : Set U := StackPoints.ofScheme i ⁻¹' Set.range D'.1.W.pointsMap
        have hS'_closed : IsClosed S' := hclD'_isClosed.preimage hi_prop.1
        suffices hzS' : z ∈ closure S' by rwa [hS'_closed.closure_eq] at hzS'
        rw [mem_closure_iff]
        intro W hW hzW
        have hO_open : IsOpen (StackPoints.ofScheme j '' W) := hj_prop.2.2 W hW
        have hjz_mem : StackPoints.ofScheme j z ∈ (StackPoints.ofScheme j '' W) ∩
            closure (fp '' Set.range D'.1.W.pointsMap) :=
          ⟨⟨z, hzW, rfl⟩, hV_eq_E.symm ▸ hz.mem⟩
        obtain ⟨y, ⟨u, huW, rfl⟩, x, hxD', hfx⟩ :=
          mem_closure_iff.mp hjz_mem.2 _ hO_open hjz_mem.1
        have hx_eq : x = StackPoints.ofScheme i u := (hfp_iff x u).mp hfx
        exact ⟨u, huW, show StackPoints.ofScheme i u ∈ Set.range D'.1.W.pointsMap from hx_eq ▸ hxD'⟩
      have hD_sub_D' : Set.range D.1.W.pointsMap ⊆ Set.range D'.1.W.pointsMap := by
        rw [← hD_cl]
        exact closure_minimal (Set.singleton_subset_iff.mpr hiz_mem) hclD'_isClosed
      have hD'_sub_D : Set.range D'.1.W.pointsMap ⊆ Set.range D.1.W.pointsMap := by
        have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points D'.1.W.toStack) := D'.1.irreducible
        have hD'_irr : IsIrreducible (Set.range D'.1.W.pointsMap) := by
          rw [← hpmD', ← Set.image_univ]
          exact (IrreducibleSpace.isIrreducible_univ _).image ιD' hιD'_emb.continuous.continuousOn
        have hOi_open : IsOpen (Set.range (StackPoints.ofScheme i)) := by
          simpa [Set.image_univ] using hi_prop.2.2 Set.univ isOpen_univ
        have hD'_sub_cl : Set.range D'.1.W.pointsMap ⊆
            closure (Set.range D'.1.W.pointsMap ∩ Set.range (StackPoints.ofScheme i)) := by
          intro x hx
          rw [mem_closure_iff]
          intro O hO hxO
          obtain ⟨w, hwD', hwO, hwOi⟩ :=
            hD'_irr.2 O (Set.range (StackPoints.ofScheme i)) hO hOi_open
              ⟨x, hx, hxO⟩ ⟨StackPoints.ofScheme i z, hiz_mem, ⟨z, rfl⟩⟩
          exact ⟨w, hwO, hwD', hwOi⟩
        refine hD'_sub_cl.trans (closure_minimal ?_ hclD_isClosed)
        rintro x ⟨hxD', u, rfl⟩
        have hju_mem : StackPoints.ofScheme j u ∈ closure {StackPoints.ofScheme j z} := by
          rw [hz_cl, ← hV_eq_E]
          exact subset_closure ⟨StackPoints.ofScheme i u, hxD', (hfp_iff _ u).mpr rfl⟩
        have hu_cl : u ∈ closure ({z} : Set U) := by
          rw [mem_closure_iff]
          intro W hW huW
          have hO := hj_prop.2.2 W hW
          obtain ⟨y, ⟨w, hwW, rfl⟩, hyz⟩ :=
            mem_closure_iff.mp hju_mem _ hO ⟨u, huW, rfl⟩
          rw [Set.mem_singleton_iff] at hyz
          exact ⟨w, hwW, Set.mem_singleton_iff.mpr (hj_prop.2.1 hyz)⟩
        rw [← hD_cl]
        have h1 : StackPoints.ofScheme i u ∈ StackPoints.ofScheme i '' closure ({z} : Set U) :=
          ⟨u, hu_cl, rfl⟩
        have h2 := image_closure_subset_closure_image hi_prop.1 h1
        have h3 : StackPoints.ofScheme i u ∈
            closure ({StackPoints.ofScheme i z} : Set (StackPoints X.X)) := by
          simpa [Set.image_singleton] using h2
        exact h3
      exact Subtype.ext (hInt_eq_of_range D'.1 D.1 (le_antisymm hD'_sub_D hD_sub_D'))
    · rintro rfl
      have hE_sub_V : Set.range E.1.W.pointsMap ⊆ Set.range V.W.pointsMap := by
        rw [← hz_cl]
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) hclV_isClosed
        rw [hV_range]
        exact subset_closure ⟨StackPoints.ofScheme i z, hD.mem, (hfp_iff _ z).mpr rfl⟩
      have hV_sub_E : Set.range V.W.pointsMap ⊆ Set.range E.1.W.pointsMap := by
        rw [hV_range]
        refine closure_minimal ?_ hclE_isClosed
        have hpre : Set.range D'.1.W.pointsMap ⊆ fp ⁻¹' Set.range E.1.W.pointsMap := by
          rw [← hD_cl]
          refine closure_minimal (Set.singleton_subset_iff.mpr ?_) (hclE_isClosed.preimage hfp_cont)
          have hfz : fp (StackPoints.ofScheme i z) = StackPoints.ofScheme j z := (hfp_iff _ z).mpr rfl
          exact show fp (StackPoints.ofScheme i z) ∈ Set.range E.1.W.pointsMap from hfz ▸ hz.mem
        exact Set.image_subset_iff.mpr hpre
      exact hInt_eq_of_range V E.1 (le_antisymm hV_sub_E hE_sub_V)
  by_cases hD' : D' = D
  · subst hD'
    have hVE : V = E.1 := hVE_iff.mpr rfl
    have hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := hVE ▸ E.2
    rw [hpos hVdim, Finsupp.single_eq_same]
    have hEqSub : (⟨V, hVdim⟩ : {E : IntegralClosedSubstack Y //
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) = E := Subtype.ext hVE
    rw [hEqSub, Finsupp.single_eq_same]
    have hstabD : genericStabilizerOrder X D'.1 = 1 := hstab_one D'.1 i hi hD.mem
    have hstabV : genericStabilizerOrder Y V = 1 := hstab_one V j hj (hVE ▸ hz.mem)
    have hd : d = 1 := hasCoarseDegree_eq_one p U i j hi hj hcomm
      (hofScheme_cont_inj_open i hi) (hofScheme_cont_inj_open j hj)
      D'.1 V r hr_comm z hD (hVE ▸ hz) hr_deg
    rw [hd, hstabV, hstabD]
    norm_num
  · rw [Finsupp.single_eq_of_ne (Ne.symm hD').symm]
    have hVne : V ≠ E.1 := mt hVE_iff.mp hD'
    by_cases hVdim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [hpos hVdim]
      exact Finsupp.single_eq_of_ne (fun h => hVne (congrArg Subtype.val h).symm)
    · rw [hneg hVdim]
      rfl

end HodgeAtoms.Stack
