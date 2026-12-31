module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import Mathlib.Topology.Homeomorph.Defs

/-!
# Compact preimages under base change of proper morphisms

First condition of the base-change stability of proper morphisms of Deligne–Mumford stacks:
for every scheme `T` and `t' : h_T ⟶ Y'`, the point map of the base-changed projection
`X ×_Y Y' ⟶ Y'` pulls quasi-compact open subsets of `|T|` back to quasi-compact subsets. This is
the first of four children of `def.stack_layer.users.vector_bundle_homotopy.pullback_proper`.
-/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X`, `Y`, `Y'` be Deligne–Mumford stacks, separated and of finite type over `B`, let
`p : X ⟶ Y` be proper and `g : Y' ⟶ Y` a morphism over `B`. Then for every scheme `T` and
`t' : h_T ⟶ Y'`, the point map of the second projection `X ×_Y Y' ⟶ Y'` base-changed along
`t'` pulls quasi-compact open subsets of `|T|` back to quasi-compact sets. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.pullback_proper_compact"]
theorem pullback_proper_compact {B : Scheme.{u}} {X Y Y' : StackOver B} (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hp : IsProperMorphismDMStacks hX hY p) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) Y'.X)
      (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
        ((Classical.choose (points_map_continuous
          (X := twoFibreProductStack (StackOver.twoFibreProductSnd p g).left t')
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd p g).left t'))) ⁻¹'
          V) := by
  have _ := hY'
  intro T t' V hVopen hVcompact
  let pL : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gL : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let t'L : (schemeStack T).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor := t'
  let p'L : (twoFibreProductStack pL gL).toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd p g).left
  let tg : (schemeStack T).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := t'L ≫ gL
  let S : StackInGroupoids.{u} := twoFibreProductStack pL tg
  let S' : StackInGroupoids.{u} := twoFibreProductStack p'L t'L
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points S) :=
    dmFiniteTypeProperStacks.pointsTopology S
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points S') :=
    dmFiniteTypeProperStacks.pointsTopology S'
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  let π₁S : S.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL tg
  let π₂S : S.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pL tg
  let π₁S' : S'.toSchPseudofunctor ⟶ (twoFibreProductStack pL gL).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p'L t'L
  let π₂S' : S'.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p'L t'L
  let θL₁ : π₁S ≫ pL ≅ (π₂S ≫ t'L) ≫ gL :=
    twoFibreProductComm.{u, u + 1} pL tg ≪≫ (α_ π₂S t'L gL).symm
  let L₁ : S.toSchPseudofunctor ⟶ (twoFibreProductStack pL gL).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} pL gL π₁S (π₂S ≫ t'L) θL₁
  let θΦ : L₁ ≫ p'L ≅ π₂S ≫ t'L :=
    twoFibreProductLift_sndIso.{u, u + 1} pL gL π₁S (π₂S ≫ t'L) θL₁
  let Φ : S.toSchPseudofunctor ⟶ S'.toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} p'L t'L L₁ π₂S θΦ
  let θΨ : (π₁S' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) ≫ pL ≅ π₂S' ≫ tg :=
    α_ π₁S' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) pL ≪≫
      Bicategory.whiskerLeftIso π₁S' (twoFibreProductComm.{u, u + 1} pL gL) ≪≫
      (α_ π₁S' p'L gL).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} p'L t'L) gL ≪≫
      α_ π₂S' t'L gL
  let Ψ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} pL tg (π₁S' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) π₂S' θΨ
  let f : dmFiniteTypeProperStacks.points S →
      dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := S) (Y := schemeStack T) π₂S)
  let f' : dmFiniteTypeProperStacks.points S' →
      dmFiniteTypeProperStacks.points (schemeStack T) :=
    Classical.choose (points_map_continuous (X := S') (Y := schemeStack T) π₂S')
  let eFun : dmFiniteTypeProperStacks.points S → dmFiniteTypeProperStacks.points S' :=
    Classical.choose (points_map_continuous (X := S) (Y := S') Φ)
  let eInv : dmFiniteTypeProperStacks.points S' → dmFiniteTypeProperStacks.points S :=
    Classical.choose (points_map_continuous (X := S') (Y := S) Ψ)
  have heFun_cont : Continuous eFun :=
    (Classical.choose_spec (points_map_continuous (X := S) (Y := S') Φ)).1
  have heInv_cont : Continuous eInv :=
    (Classical.choose_spec (points_map_continuous (X := S') (Y := S) Ψ)).1
  have heFun_field : ∀ a : StackFieldPoint S.toSchPseudofunctor,
      eFun (show dmFiniteTypeProperStacks.points S from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints S)) =
        (show dmFiniteTypeProperStacks.points S' from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (Φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints S')) := by
    intro a
    dsimp [eFun]
    rw [pointsMaps_choose_eq (X := S) (Y := S') Φ]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := S) (Y := S') Φ)).2 a
  have heInv_field : ∀ a : StackFieldPoint S'.toSchPseudofunctor,
      eInv (show dmFiniteTypeProperStacks.points S' from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints S')) =
        (show dmFiniteTypeProperStacks.points S from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (Ψ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints S)) := by
    intro a
    dsimp [eInv]
    rw [pointsMaps_choose_eq (X := S') (Y := S) Ψ]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := S') (Y := S) Ψ)).2 a
  have hf_field : ∀ a : StackFieldPoint S.toSchPseudofunctor,
      f (show dmFiniteTypeProperStacks.points S from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints S)) =
        (show dmFiniteTypeProperStacks.points (schemeStack T) from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (π₂S.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints (schemeStack T))) := by
    intro a
    dsimp [f]
    rw [pointsMaps_choose_eq (X := S) (Y := schemeStack T) π₂S]
    exact (Classical.choose_spec (stackPoints_map_continuous (X := S) (Y := schemeStack T) π₂S)).2 a
  have hf'_field : ∀ a : StackFieldPoint S'.toSchPseudofunctor,
      f' (show dmFiniteTypeProperStacks.points S' from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints S')) =
        (show dmFiniteTypeProperStacks.points (schemeStack T) from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (π₂S'.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints (schemeStack T))) := by
    intro a
    dsimp [f']
    rw [pointsMaps_choose_eq (X := S') (Y := schemeStack T) π₂S']
    exact (Classical.choose_spec (stackPoints_map_continuous (X := S') (Y := schemeStack T) π₂S')).2 a
  let liftIso : ∀ {F G H K : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (f : F ⟶ G) (g : H ⟶ G) (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g)
      (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.obj b),
      ((twoFibreProductLift.{u, u + 1} f g A B θ).app b).toFunctor.obj k ≅
        { fst := (A.app b).toFunctor.obj k
          snd := (B.app b).toFunctor.obj k
          iso :=
            { hom := (θ.hom.as.app b).toNatTrans.app k
              inv := (θ.inv.as.app b).toNatTrans.app k
              hom_inv_id := congrArg (fun (t : (A ≫ f) ⟶ (A ≫ f)) =>
                (t.as.app b).toNatTrans.app k) θ.hom_inv_id
              inv_hom_id := congrArg (fun (t : (B ≫ g) ⟶ (B ≫ g)) =>
                (t.as.app b).toNatTrans.app k) θ.inv_hom_id } } :=
    fun f g A B θ ⟨b⟩ k =>
      let eFst := twoFibreProductLift_fstIso.{u, u + 1} f g A B θ
      let eSnd := twoFibreProductLift_sndIso.{u, u + 1} f g A B θ
      let isoFst : (((twoFibreProductLift.{u, u + 1} f g A B θ).app ⟨b⟩).toFunctor.obj k).fst ≅
          (A.app ⟨b⟩).toFunctor.obj k :=
        { hom := (eFst.hom.as.app ⟨b⟩).toNatTrans.app k
          inv := (eFst.inv.as.app ⟨b⟩).toNatTrans.app k
          hom_inv_id := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app k) eFst.hom_inv_id
          inv_hom_id := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app k) eFst.inv_hom_id }
      let isoSnd : (((twoFibreProductLift.{u, u + 1} f g A B θ).app ⟨b⟩).toFunctor.obj k).snd ≅
          (B.app ⟨b⟩).toFunctor.obj k :=
        { hom := (eSnd.hom.as.app ⟨b⟩).toNatTrans.app k
          inv := (eSnd.inv.as.app ⟨b⟩).toNatTrans.app k
          hom_inv_id := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app k) eSnd.hom_inv_id
          inv_hom_id := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app k) eSnd.inv_hom_id }
      Limits.CategoricalPullback.mkIso isoFst isoSnd (by
        have hcomm := congrArg (fun t => (t.as.app ⟨b⟩).toNatTrans.app k)
          (twoFibreProductLift_comm.{u, u + 1} f g A B θ)
        change (f.app ⟨b⟩).toFunctor.map isoFst.hom ≫ (θ.hom.as.app ⟨b⟩).toNatTrans.app k =
          𝟙 _ ≫ (((twoFibreProductLift.{u, u + 1} f g A B θ).app ⟨b⟩).toFunctor.obj k).iso.hom ≫
            𝟙 _ ≫ (g.app ⟨b⟩).toFunctor.map isoSnd.hom at hcomm
        erw [Category.id_comp, Category.id_comp] at hcomm
        exact hcomm)
  have hleft : Function.LeftInverse eInv eFun := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      have h1 := heFun_field ⟨a.S, a.isSpecOfField, a.x⟩
      have h2 := heInv_field ⟨a.S, a.isSpecOfField, (Φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      rw [h1, h2]
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      refine (S.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso ?_
      let U : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op a.S⟩
      let x₀ : S.toSchPseudofunctor.obj U := a.x
      let l₀ : (twoFibreProductStack pL gL).toSchPseudofunctor.obj U :=
        { fst := x₀.fst
          snd := (t'L.app U).toFunctor.obj x₀.snd
          iso := x₀.iso }
      let eL₁ : (L₁.app U).toFunctor.obj x₀ ≅ l₀ :=
        liftIso pL gL π₁S (π₂S ≫ t'L) θL₁ U x₀ ≪≫
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change (pL.app U).toFunctor.map (𝟙 _) ≫ x₀.iso.hom =
              (x₀.iso.hom ≫ 𝟙 _) ≫ (gL.app U).toFunctor.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id, Category.comp_id])
      let y₀ : S'.toSchPseudofunctor.obj U :=
        { fst := l₀
          snd := x₀.snd
          iso := Iso.refl _ }
      let eΦ : (Φ.app U).toFunctor.obj x₀ ≅ y₀ :=
        liftIso p'L t'L L₁ π₂S θΦ U x₀ ≪≫
          Limits.CategoricalPullback.mkIso eL₁ (Iso.refl _) (by
            change ((θΦ.hom.as.app U).toNatTrans.app x₀ ≫ 𝟙 _) ≫ 𝟙 _ =
              (θΦ.hom.as.app U).toNatTrans.app x₀ ≫ (t'L.app U).toFunctor.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id])
      refine (Ψ.app U).toFunctor.mapIso eΦ ≪≫
        liftIso pL tg (π₁S' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) π₂S' θΨ U y₀ ≪≫
        Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      change (pL.app U).toFunctor.map (𝟙 _) ≫ x₀.iso.hom =
        (𝟙 _ ≫ x₀.iso.hom ≫ 𝟙 _ ≫ (gL.app U).toFunctor.map (𝟙 _) ≫ 𝟙 _) ≫
          (tg.app U).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
        Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]
  have hright : Function.RightInverse eInv eFun := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      have h1 := heInv_field ⟨a.S, a.isSpecOfField, a.x⟩
      have h2 := heFun_field ⟨a.S, a.isSpecOfField, (Ψ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      rw [h1, h2]
      refine Quot.sound ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      refine (S'.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso ?_
      let U : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op a.S⟩
      let a₀ : S'.toSchPseudofunctor.obj U := a.x
      let w₀ : S.toSchPseudofunctor.obj U :=
        { fst := a₀.fst.fst
          snd := a₀.snd
          iso := a₀.fst.iso ≪≫ (gL.app U).toFunctor.mapIso a₀.iso }
      let eΨ : (Ψ.app U).toFunctor.obj a₀ ≅ w₀ :=
        liftIso pL tg (π₁S' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL gL) π₂S' θΨ U a₀ ≪≫
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change (pL.app U).toFunctor.map (𝟙 _) ≫
                (a₀.fst.iso.hom ≫ (gL.app U).toFunctor.map a₀.iso.hom) =
              (𝟙 _ ≫ a₀.fst.iso.hom ≫ 𝟙 _ ≫ (gL.app U).toFunctor.map a₀.iso.hom ≫ 𝟙 _) ≫
                (tg.app U).toFunctor.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.id_comp, Category.id_comp,
              Category.comp_id, Category.comp_id])
      let eL₁ : (L₁.app U).toFunctor.obj w₀ ≅ a₀.fst :=
        liftIso pL gL π₁S (π₂S ≫ t'L) θL₁ U w₀ ≪≫
          Limits.CategoricalPullback.mkIso (Iso.refl _) a₀.iso.symm (by
            change (pL.app U).toFunctor.map (𝟙 _) ≫ a₀.fst.iso.hom =
              ((a₀.fst.iso.hom ≫ (gL.app U).toFunctor.map a₀.iso.hom) ≫ 𝟙 _) ≫
                (gL.app U).toFunctor.map a₀.iso.inv
            erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
              Category.assoc, ← CategoryTheory.Functor.map_comp, a₀.iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id])
      refine (Φ.app U).toFunctor.mapIso eΨ ≪≫
        liftIso p'L t'L L₁ π₂S θΦ U w₀ ≪≫
        Limits.CategoricalPullback.mkIso eL₁ (Iso.refl _) ?_
      change ((θΦ.hom.as.app U).toNatTrans.app w₀ ≫ a₀.iso.inv) ≫ a₀.iso.hom =
        (θΦ.hom.as.app U).toNatTrans.app w₀ ≫ (t'L.app U).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, a₀.iso.inv_hom_id,
        Category.comp_id]
  let e : dmFiniteTypeProperStacks.points S ≃ₜ dmFiniteTypeProperStacks.points S' :=
    { toFun := eFun
      invFun := eInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := heFun_cont
      continuous_invFun := heInv_cont }
  have he : f' ∘ e = f := by
    funext z
    induction z using Quot.ind with
    | _ a =>
      change f' (eFun _) = f _
      rw [heFun_field ⟨a.S, a.isSpecOfField, a.x⟩,
        hf'_field ⟨a.S, a.isSpecOfField, (Φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩,
        hf_field ⟨a.S, a.isSpecOfField, a.x⟩]
      have hpt : (π₂S'.app ⟨op a.S⟩).toFunctor.obj ((Φ.app ⟨op a.S⟩).toFunctor.obj a.x) =
          (π₂S.app ⟨op a.S⟩).toFunctor.obj a.x := by
        exact twoFibreProductLift_app_obj_snd.{u, u + 1} p'L t'L L₁ π₂S θΦ ⟨op a.S⟩ a.x
      rw [hpt]
  have hpreimage : IsCompact (f ⁻¹' V) := hp.1 T tg V hVopen hVcompact
  have himage : e '' (f ⁻¹' V) = f' ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← congrFun he y] using hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have h1 : f' x = f (e.symm x) := by simpa [Function.comp_apply] using congrFun he (e.symm x)
      simpa [← h1] using hx
  change IsCompact (f' ⁻¹' V)
  rw [← himage]
  exact hpreimage.image e.continuous

end HodgeAtoms.Stack
