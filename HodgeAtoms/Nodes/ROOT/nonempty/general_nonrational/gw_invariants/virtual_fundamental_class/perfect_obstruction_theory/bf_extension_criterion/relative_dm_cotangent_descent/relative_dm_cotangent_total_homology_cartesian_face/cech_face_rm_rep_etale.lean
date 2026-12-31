module

public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representable étale map `U₀ ⟶ X ×_S V₀` over `V₀` along a morphism
of algebraic spaces `q : V'₀ ⟶ V₀` over `S` yields a representable étale map
`U₀ ×_{V₀} V'₀ ⟶ X ×_S V'₀`. -/
theorem cechFace_rm'_repEtale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {U₀ V₀ V'₀ : AlgSpace.{u}} (dm : U₀ ⟶ V₀) (q : V'₀ ⟶ V₀)
    (πm : (ofAlgSpace V₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (πn : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (qNat : SpaceMap q ≫ πm ≅ πn)
    (εm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (θm : εm ≫ f ≅ SpaceMap dm ≫ πm)
    (hrm : IsRepresentableWith (HoldsViaSome @Etale)
      (twoFibreProductLift.{u, u + 1} f πm εm (SpaceMap dm) θm))
    (θZ : (SpaceMap (ObjectProperty.homMk (pullback.fst dm.hom q.hom) :
        (⟨pullback dm.hom q.hom,
          isAlgebraicSpace_pullback dm.hom q.hom U₀.property V'₀.property V₀.property⟩ : AlgSpace.{u}) ⟶ U₀) ≫ εm) ≫ f ≅
      SpaceMap (ObjectProperty.homMk (pullback.snd dm.hom q.hom) :
        (⟨pullback dm.hom q.hom,
          isAlgebraicSpace_pullback dm.hom q.hom U₀.property V'₀.property V₀.property⟩ : AlgSpace.{u}) ⟶ V'₀) ≫ πn)
    (hθZ : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (z : (⟨pullback dm.hom q.hom,
          isAlgebraicSpace_pullback dm.hom q.hom U₀.property V'₀.property V₀.property⟩ : AlgSpace.{u}).obj.obj W.as),
      (θZ.hom.as.app W).toNatTrans.app ⟨⟨z⟩⟩ =
        (θm.hom.as.app W).toNatTrans.app ⟨⟨(pullback.fst dm.hom q.hom).app W.as z⟩⟩ ≫
        (πm.app W).toFunctor.map
          (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t))
            (congrFun (congrArg (fun t => t.app W.as) (pullback.condition (f := dm.hom) (g := q.hom))) z))) ≫
        (qNat.hom.as.app W).toNatTrans.app ⟨⟨(pullback.snd dm.hom q.hom).app W.as z⟩⟩) :
    let Z₀ : AlgSpace.{u} := ⟨pullback dm.hom q.hom,
      isAlgebraicSpace_pullback dm.hom q.hom U₀.property V'₀.property V₀.property⟩
    let pr1 : Z₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst dm.hom q.hom)
    let pr2 : Z₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd dm.hom q.hom)
    IsRepresentableWith (HoldsViaSome @Etale)
      (twoFibreProductLift.{u, u + 1} f πn (SpaceMap pr1 ≫ εm) (SpaceMap pr2) θZ) := by
  intro Z₀ pr1 pr2
  let rm := twoFibreProductLift.{u, u + 1} f πm εm (SpaceMap dm) θm
  let rm' : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (twoFibreProductStack f πn).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} f πn (SpaceMap pr1 ≫ εm) (SpaceMap pr2) θZ
  let qX : (twoFibreProductStack f πn).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f πm :=
    twoFibreProductLift.{u, u + 1} f πm
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f πn)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f πn ≫ SpaceMap q)
      (twoFibreProductComm.{u, u + 1} f πn ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f πn) qNat.symm ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f πn)
          (SpaceMap q) πm).symm)
  have hZcomp : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Z₀.obj.obj W.as),
      dm.hom.app W.as (pr1.hom.app W.as z) = q.hom.app W.as (pr2.hom.app W.as z) := fun W z =>
    congrFun (congrArg (fun t => t.app W.as) (pullback.condition (f := dm.hom) (g := q.hom))) z
  have hqX_iso : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (twoFibreProductStack f πn).toSchPseudofunctor.obj W),
      ((qX.app W).toFunctor.obj w).iso.hom =
        w.iso.hom ≫ (qNat.inv.as.app W).toNatTrans.app w.snd := by
    intro W w
    change w.iso.hom ≫ ((qNat.inv.as.app W).toNatTrans.app w.snd ≫ 𝟙 _) = _
    rw [Category.comp_id]
  let eComm : rm' ≫ qX ≅ SpaceMap pr1 ≫ rm :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents
        (fun z => CategoricalPullback.mkIso (Iso.refl _)
          (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) (hZcomp W z.down.as).symm))
          (by
            have hq := hqX_iso W ((rm'.app W).toFunctor.obj z)
            have hqinv : (qNat.hom.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z.down.as⟩⟩ ≫
                (qNat.inv.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z.down.as⟩⟩ = 𝟙 _ :=
              congrArg (fun t : SpaceMap q ≫ πm ⟶ SpaceMap q ≫ πm =>
                (t.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z.down.as⟩⟩) qNat.hom_inv_id
            change (f.app W).toFunctor.map (𝟙 _) ≫
                (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as z.down.as⟩⟩ =
              ((qX.app W).toFunctor.obj ((rm'.app W).toFunctor.obj z)).iso.hom ≫
                (πm.app W).toFunctor.map
                  (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) (hZcomp W z.down.as).symm))
            rw [CategoryTheory.Functor.map_id, Category.id_comp, hq]
            change (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as z.down.as⟩⟩ =
              ((θZ.hom.as.app W).toNatTrans.app ⟨⟨z.down.as⟩⟩ ≫
                (qNat.inv.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z.down.as⟩⟩) ≫
                (πm.app W).toFunctor.map
                  (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) (hZcomp W z.down.as).symm))
            rw [hθZ W z.down.as, Category.assoc, Category.assoc, Category.assoc]
            erw [reassoc_of% hqinv]
            rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm))
        (fun {z₁ z₂} g => by
          cases z₁ with | up z₁ => cases z₂ with | up z₂ =>
          cases z₁ with | mk z₁ => cases z₂ with | mk z₂ =>
          obtain rfl : z₁ = z₂ := Discrete.eq_of_hom g
          have hg : g = 𝟙 _ := rfl
          subst hg; simp)))
      (fun {W V} u => by
        apply Cat.Hom₂.ext
        ext z
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ (((SpaceMap pr1 ≫ rm).naturality u).hom.toNatTrans.app z).fst =
            (((rm' ≫ qX).naturality u).hom.toNatTrans.app z).fst ≫
              (X.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
          rw [Category.id_comp, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
          simp only [rm, rm', qX, twoFibreProductLift,
            Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          change (εm.app V).toFunctor.map (((SpaceMap pr1).naturality u).hom.toNatTrans.app z) ≫
              (εm.naturality u).hom.toNatTrans.app (((SpaceMap pr1).app W).toFunctor.obj z) =
            ((SpaceMap pr1 ≫ εm).naturality u).hom.toNatTrans.app z ≫ 𝟙 _
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.comp_id]
        · exact Subsingleton.elim _ _)
  let Φ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} qX rm :=
    twoFibreProductLift.{u, u + 1} qX rm rm' (SpaceMap pr1) eComm
  have hΦeq : ∀ W, (Φ.app W).toFunctor.IsEquivalence := by
    intro W
    let F := (Φ.app W).toFunctor
    let isoZ := pullbackObjIso dm.hom q.hom W.as ≪≫
      Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)
    let mkZ (u : U₀.obj.obj W.as) (v : V'₀.obj.obj W.as)
        (h : dm.hom.app W.as u = q.hom.app W.as v) : Z₀.obj.obj W.as :=
      isoZ.inv ⟨⟨u, v⟩, h⟩
    have hmkZ_fst : ∀ u v h, pr1.hom.app W.as (mkZ u v h) = u := by
      intro u v h
      change ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).inv ≫
        (pullbackObjIso dm.hom q.hom W.as).inv ≫ (pullback.fst dm.hom q.hom).app W.as) ⟨⟨u, v⟩, h⟩ = u
      rw [pullbackObjIso_inv_comp_fst]
      exact congrArg (fun f : Types.PullbackObj (dm.hom.app W.as) (q.hom.app W.as) ⟶ U₀.obj.obj W.as =>
        f ⟨⟨u, v⟩, h⟩) (Types.pullbackIsoPullback_inv_fst (dm.hom.app W.as) (q.hom.app W.as))
    have hmkZ_snd : ∀ u v h, pr2.hom.app W.as (mkZ u v h) = v := by
      intro u v h
      change ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).inv ≫
        (pullbackObjIso dm.hom q.hom W.as).inv ≫ (pullback.snd dm.hom q.hom).app W.as) ⟨⟨u, v⟩, h⟩ = v
      rw [pullbackObjIso_inv_comp_snd]
      exact congrArg (fun f : Types.PullbackObj (dm.hom.app W.as) (q.hom.app W.as) ⟶ V'₀.obj.obj W.as =>
        f ⟨⟨u, v⟩, h⟩) (Types.pullbackIsoPullback_inv_snd (dm.hom.app W.as) (q.hom.app W.as))
    have hZ_ext : ∀ {z₁ z₂ : Z₀.obj.obj W.as},
        pr1.hom.app W.as z₁ = pr1.hom.app W.as z₂ →
        pr2.hom.app W.as z₁ = pr2.hom.app W.as z₂ → z₁ = z₂ := by
      intro z₁ z₂ h1 h2
      apply isoZ.toEquiv.injective
      apply Subtype.ext
      apply Prod.ext
      · change ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).hom
            ((pullbackObjIso dm.hom q.hom W.as).hom z₁)).1.1 =
          ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).hom
            ((pullbackObjIso dm.hom q.hom W.as).hom z₂)).1.1
        rw [Types.pullbackIsoPullback_hom_fst, Types.pullbackIsoPullback_hom_fst]
        have hf1 := congrArg (fun t : (pullback dm.hom q.hom).obj W.as ⟶ U₀.obj.obj W.as => t z₁)
          (pullbackObjIso_hom_comp_fst dm.hom q.hom W.as)
        have hf2 := congrArg (fun t : (pullback dm.hom q.hom).obj W.as ⟶ U₀.obj.obj W.as => t z₂)
          (pullbackObjIso_hom_comp_fst dm.hom q.hom W.as)
        exact hf1.trans (h1.trans hf2.symm)
      · change ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).hom
            ((pullbackObjIso dm.hom q.hom W.as).hom z₁)).1.2 =
          ((Types.pullbackIsoPullback (dm.hom.app W.as) (q.hom.app W.as)).hom
            ((pullbackObjIso dm.hom q.hom W.as).hom z₂)).1.2
        rw [Types.pullbackIsoPullback_hom_snd, Types.pullbackIsoPullback_hom_snd]
        have hs1 := congrArg (fun t : (pullback dm.hom q.hom).obj W.as ⟶ V'₀.obj.obj W.as => t z₁)
          (pullbackObjIso_hom_comp_snd dm.hom q.hom W.as)
        have hs2 := congrArg (fun t : (pullback dm.hom q.hom).obj W.as ⟶ V'₀.obj.obj W.as => t z₂)
          (pullbackObjIso_hom_comp_snd dm.hom q.hom W.as)
        exact hs1.trans (h2.trans hs2.symm)
    let G : (TauCeti.Stack.twoFiberProduct.{u + 1, u} qX rm).obj W ⥤
        (ofAlgSpace Z₀).toSchPseudofunctor.obj W :=
      { obj := fun w =>
          let u := w.snd.down.as
          let v := w.fst.snd.down.as
          have hEq : dm.hom.app W.as u = q.hom.app W.as v :=
            (Discrete.eq_of_hom w.iso.hom.snd).symm
          ULift.up (Discrete.mk (mkZ u v hEq))
        map := fun {w₁ w₂} k =>
          have h1 : w₁.snd.down.as = w₂.snd.down.as := Discrete.eq_of_hom k.snd
          have h2 : w₁.fst.snd.down.as = w₂.fst.snd.down.as := Discrete.eq_of_hom k.fst.snd
          have hZeq : mkZ w₁.snd.down.as w₁.fst.snd.down.as (Discrete.eq_of_hom w₁.iso.hom.snd).symm =
              mkZ w₂.snd.down.as w₂.fst.snd.down.as (Discrete.eq_of_hom w₂.iso.hom.snd).symm :=
            hZ_ext (by rw [hmkZ_fst, hmkZ_fst, h1]) (by rw [hmkZ_snd, hmkZ_snd, h2])
          eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hZeq)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    let η : 𝟭 _ ≅ F ⋙ G :=
      NatIso.ofComponents
        (fun z => eqToIso (congrArg (fun t => ULift.up (Discrete.mk t))
          (hZ_ext (hmkZ_fst _ _ _).symm (hmkZ_snd _ _ _).symm)))
        (fun _ => Subsingleton.elim _ _)
    let ε : G ⋙ F ≅ 𝟭 _ :=
      NatIso.ofComponents
        (fun w =>
          let u := w.snd.down.as
          let v := w.fst.snd.down.as
          have hEq : dm.hom.app W.as u = q.hom.app W.as v :=
            (Discrete.eq_of_hom w.iso.hom.snd).symm
          let z := mkZ u v hEq
          have hz1 : pr1.hom.app W.as z = u := hmkZ_fst u v hEq
          have hz2 : pr2.hom.app W.as z = v := hmkZ_snd u v hEq
          let isoFst : (rm'.app W).toFunctor.obj (ULift.up (Discrete.mk z)) ≅ w.fst :=
            CategoricalPullback.mkIso
              ((εm.app W).toFunctor.mapIso
                  (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hz1)) ≪≫
                { hom := w.iso.inv.fst
                  inv := w.iso.hom.fst
                  hom_inv_id := congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id
                  inv_hom_id := congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id })
              (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hz2))
              (by
                have hwcomm := w.iso.hom.w
                have hq := hqX_iso W w.fst
                rw [hq] at hwcomm
                change (f.app W).toFunctor.map
                    ((εm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz1)) ≫
                      w.iso.inv.fst) ≫
                    w.fst.iso.hom =
                  (θZ.hom.as.app W).toNatTrans.app ⟨⟨z⟩⟩ ≫
                    (πn.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz2))
                rw [CategoryTheory.Functor.map_comp, Category.assoc, hθZ W z]
                have hqinv : (qNat.inv.as.app W).toNatTrans.app w.fst.snd ≫
                    (qNat.hom.as.app W).toNatTrans.app w.fst.snd = 𝟙 _ :=
                  congrArg (fun t : πn ⟶ πn =>
                    (t.as.app W).toNatTrans.app w.fst.snd) qNat.inv_hom_id
                have _ : IsIso ((f.app W).toFunctor.map w.iso.hom.fst) :=
                  (S.isGroupoid W.as.unop).all_isIso _
                have hstep : (f.app W).toFunctor.map w.iso.inv.fst ≫ w.fst.iso.hom =
                    (θm.hom.as.app W).toNatTrans.app w.snd ≫
                    (πm.app W).toFunctor.map w.iso.inv.snd ≫
                    (qNat.hom.as.app W).toNatTrans.app w.fst.snd := by
                  apply (cancel_epi ((f.app W).toFunctor.map w.iso.hom.fst)).1
                  have hfhi : w.iso.hom.fst ≫ w.iso.inv.fst = 𝟙 _ :=
                    congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id
                  have hshi : w.iso.hom.snd ≫ w.iso.inv.snd = 𝟙 _ :=
                    congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id
                  rw [← CategoryTheory.Functor.map_comp_assoc, hfhi,
                    CategoryTheory.Functor.map_id, Category.id_comp]
                  have hwcomm' : (f.app W).toFunctor.map w.iso.hom.fst ≫
                      (θm.hom.as.app W).toNatTrans.app w.snd =
                    (w.fst.iso.hom ≫ (qNat.inv.as.app W).toNatTrans.app w.fst.snd) ≫
                      (πm.app W).toFunctor.map w.iso.hom.snd := hwcomm
                  rw [reassoc_of% hwcomm', ← CategoryTheory.Functor.map_comp_assoc, hshi]
                  erw [CategoryTheory.Functor.map_id, Category.id_comp, hqinv, Category.comp_id]
                rw [hstep, Category.assoc, Category.assoc]
                have hθm_nat' : (f.app W).toFunctor.map
                    ((εm.app W).toFunctor.map (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz1))) ≫
                    (θm.hom.as.app W).toNatTrans.app w.snd =
                  (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as z⟩⟩ ≫
                    (πm.app W).toFunctor.map
                      (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (dm.hom.app W.as t))) hz1)) :=
                  (θm.hom.as.app W).toNatTrans.naturality
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz1))
                have hqNat_nat' : (πm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk (q.hom.app W.as t))) hz2)) ≫
                    (qNat.hom.as.app W).toNatTrans.app w.fst.snd =
                  (qNat.hom.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z⟩⟩ ≫
                    (πn.app W).toFunctor.map
                      (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz2)) :=
                  (qNat.hom.as.app W).toNatTrans.naturality
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz2))
                change (f.app W).toFunctor.map ((εm.app W).toFunctor.map (eqToHom _)) ≫
                    (θm.hom.as.app W).toNatTrans.app w.snd ≫
                    (πm.app W).toFunctor.map w.iso.inv.snd ≫
                    (qNat.hom.as.app W).toNatTrans.app w.fst.snd =
                  (θm.hom.as.app W).toNatTrans.app ⟨⟨pr1.hom.app W.as z⟩⟩ ≫
                    (πm.app W).toFunctor.map (eqToHom _) ≫
                    (qNat.hom.as.app W).toNatTrans.app ⟨⟨pr2.hom.app W.as z⟩⟩ ≫
                    (πn.app W).toFunctor.map (eqToHom _)
                erw [← hqNat_nat', ← Category.assoc, hθm_nat', Category.assoc]
                congr 1
                rw [← Category.assoc, ← Category.assoc]
                congr 1
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg (πm.app W).toFunctor.map (Subsingleton.elim _ _))
          CategoricalPullback.mkIso isoFst
            (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hz1))
            (by
              apply CategoricalPullback.hom_ext
              · change ((εm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz1)) ≫
                    w.iso.inv.fst) ≫ w.iso.hom.fst =
                  𝟙 _ ≫ (εm.app W).toFunctor.map
                    (eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hz1))
                have hfih : w.iso.inv.fst ≫ w.iso.hom.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id
                rw [Category.assoc, hfih]
                erw [Category.comp_id, Category.id_comp]
              · exact Subsingleton.elim _ _))
        (fun {w₁ w₂} k => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · have hk := congrArg CategoricalPullback.Hom.fst k.w
              have h1 : w₁.snd.down.as = w₂.snd.down.as := Discrete.eq_of_hom k.snd
              have _ : IsIso w₁.iso.hom.fst := (X.isGroupoid W.as.unop).all_isIso _
              have hkeq : w₁.iso.inv.fst ≫ k.fst.fst =
                  (εm.app W).toFunctor.map k.snd ≫ w₂.iso.inv.fst := by
                apply (cancel_epi w₁.iso.hom.fst).1
                have hfhi1 : w₁.iso.hom.fst ≫ w₁.iso.inv.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst w₁.iso.hom_inv_id
                have hfhi2 : w₂.iso.hom.fst ≫ w₂.iso.inv.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst w₂.iso.hom_inv_id
                have hk' : k.fst.fst ≫ w₂.iso.hom.fst =
                    w₁.iso.hom.fst ≫ (εm.app W).toFunctor.map k.snd := hk
                rw [← Category.assoc, hfhi1, Category.id_comp, ← Category.assoc, ← hk',
                  Category.assoc, hfhi2]
                exact (Category.comp_id _).symm
              have hEq1 : dm.hom.app W.as w₁.snd.down.as = q.hom.app W.as w₁.fst.snd.down.as :=
                (Discrete.eq_of_hom w₁.iso.hom.snd).symm
              have hEq2 : dm.hom.app W.as w₂.snd.down.as = q.hom.app W.as w₂.fst.snd.down.as :=
                (Discrete.eq_of_hom w₂.iso.hom.snd).symm
              let p1 := congrArg (fun t => ULift.up (Discrete.mk t))
                (hmkZ_fst w₁.snd.down.as w₁.fst.snd.down.as hEq1)
              let p2 := congrArg (fun t => ULift.up (Discrete.mk t))
                (hmkZ_fst w₂.snd.down.as w₂.fst.snd.down.as hEq2)
              let p12 := congrArg (fun t => ULift.up (Discrete.mk t))
                (by rw [hmkZ_fst, hmkZ_fst, h1] :
                  pr1.hom.app W.as (mkZ w₁.snd.down.as w₁.fst.snd.down.as hEq1) =
                  pr1.hom.app W.as (mkZ w₂.snd.down.as w₂.fst.snd.down.as hEq2))
              have hksnd : (εm.app W).toFunctor.map (eqToHom p1) ≫
                  (εm.app W).toFunctor.map k.snd =
                  (εm.app W).toFunctor.map (eqToHom p12) ≫
                  (εm.app W).toFunctor.map (eqToHom p2) := by
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg (εm.app W).toFunctor.map (Subsingleton.elim _ _)
              change (εm.app W).toFunctor.map (eqToHom p12) ≫
                  ((εm.app W).toFunctor.map (eqToHom p2) ≫ w₂.iso.inv.fst) =
                ((εm.app W).toFunctor.map (eqToHom p1) ≫ w₁.iso.inv.fst) ≫ k.fst.fst
              symm
              rw [Category.assoc, hkeq, ← Category.assoc, hksnd, Category.assoc]
            · exact Subsingleton.elim _ _
          · exact Subsingleton.elim _ _)
    exact (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor
  have hGrpN : IsGroupoidValued (twoFibreProductStack f πn).toSchPseudofunctor :=
    (twoFibreProductStack f πn).isGroupoid
  have hFstEt := isRepresentableEtale_twoFiberProduct_fst hrm hGrpN qX
  have h1 := IsRepresentableWith.comp_equivalence Φ.equivalenceOfIsEquivalence hFstEt
  rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h1
  exact isRepresentableWith_of_iso
    (twoFibreProductLift_fstIso.{u, u + 1} qX rm rm' (SpaceMap pr1) eComm) h1


end HodgeAtoms.Stack
