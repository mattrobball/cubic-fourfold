module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

/-!
# Closedness of point maps under base change of proper morphisms

Fourth condition of the base-change stability of proper morphisms of Deligne–Mumford stacks:
for every scheme `T` and `t' : h_T ⟶ Y'`, the point map of the base-changed projection
`X ×_Y Y' ⟶ Y'` is closed. This is the fourth of four children of
`def.stack_layer.users.vector_bundle_homotopy.pullback_proper`.
-/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X`, `Y`, `Y'` be Deligne–Mumford stacks, separated and of finite type over `B`, let
`p : X ⟶ Y` be proper and `g : Y' ⟶ Y` a morphism over `B`. Then for every scheme `T` and
`t' : h_T ⟶ Y'`, the point map of the second projection `X ×_Y Y' ⟶ Y'` base-changed along
`t'` is a closed map. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.pullback_proper_closed"]
theorem pullback_proper_closed {B : Scheme.{u}} {X Y Y' : StackOver B} (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hp : IsProperMorphismDMStacks hX hY p) :
    ∀ (T : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T) Y'.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (StackOver.twoFibreProductSnd p g).left t')
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd p g).left t'))) := by
  let _ := hY'
  rcases hp with ⟨_, _, _, hclosed⟩
  intro T t'
  let t : StackInGroupoids.Hom (schemeStack T) Y.X := Pseudofunctor.StrongTrans.vcomp t' g.left
  let p' : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X Y'.X :=
    (StackOver.twoFibreProductSnd p g).left
  let Z₁ : StackInGroupoids.{u} := twoFibreProductStack p' t'
  let Z₂ : StackInGroupoids.{u} := twoFibreProductStack p.left t
  let q₁ : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
  let q₂ : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left
  let κ₁ : q₁ ≫ p.left ≅ q₂ ≫ g.left :=
    twoFibreProductComm.{u, u + 1} p.left g.left
  let r₁ : Z₁.toSchPseudofunctor ⟶ (StackOver.twoFibreProduct p g).X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' t'
  let r₂ : Z₁.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' t'
  let κ₂ : r₁ ≫ p' ≅ r₂ ≫ t' :=
    twoFibreProductComm.{u, u + 1} p' t'
  let s₁ : Z₂.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t
  let s₂ : Z₂.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t
  let κ₃ : s₁ ≫ p.left ≅ s₂ ≫ t :=
    twoFibreProductComm.{u, u + 1} p.left t
  -- Build Φ : Z₁ ⟶ Z₂ via the 2-universal property of Z₂ = X ×_Y h_T.
  let θ₁ : (r₁ ≫ q₁) ≫ p.left ≅ r₂ ≫ t :=
    (α_ r₁ q₁ p.left) ≪≫
      Bicategory.whiskerLeftIso r₁ κ₁ ≪≫
      (α_ r₁ q₂ g.left).symm ≪≫
      Bicategory.whiskerRightIso κ₂ g.left ≪≫
      (α_ r₂ t' g.left)
  obtain ⟨Φ, eΦ₁, eΦ₂, hΦ⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p.left t Z₁.toSchPseudofunctor).1 (r₁ ≫ q₁) r₂ θ₁
  -- Build Ψ₀ : Z₂ ⟶ X ×_Y Y' and Ψ : Z₂ ⟶ Z₁ via the 2-universal property.
  let θ₀ : s₁ ≫ p.left ≅ (s₂ ≫ t') ≫ g.left :=
    κ₃ ≪≫ (α_ s₂ t' g.left).symm
  obtain ⟨Ψ₀, eΨ₀₁, eΨ₀₂, hΨ₀⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p.left g.left Z₂.toSchPseudofunctor).1 s₁ (s₂ ≫ t') θ₀
  obtain ⟨Ψ, eΨ₁, eΨ₂, hΨ⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p' t' Z₂.toSchPseudofunctor).1 Ψ₀ s₂ eΨ₀₂
  -- Helper: every point of a stack comes from a scheme point via `pointTrans`.
  have hsurj : ∀ (Z : StackInGroupoids.{u}) (x : dmFiniteTypeProperStacks.points Z),
      ∃ (S : Scheme.{u}) (φ : StackInGroupoids.Hom (schemeStack S) Z) (s : S),
        x = dmFiniteTypeProperStacks.pointOfScheme Z S φ s := by
    intro Z x
    induction x using Quot.ind with
    | _ a =>
      obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
      let _ : Field K := hK.toField
      obtain ⟨m, hm⟩ := Ideal.exists_maximal K
      let φ : StackInGroupoids.Hom (schemeStack a.S) Z :=
        pointTrans Z.toSchPseudofunctor a.S a.x
      have eφ : (φ.app (.mk (op a.S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (a.S ⟶ a.S)) from ⟨⟨𝟙 a.S⟩⟩) ≅ a.x :=
        (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op a.S)))).app a.x
      let s : a.S := eS.inv.base ⟨m, hm.isPrime⟩
      refine ⟨a.S, φ, s, ?_⟩
      refine Quot.sound ⟨Spec (a.S.residueField s),
        ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        a.S.fromSpecResidueField s, 𝟙 _, ⟨?_⟩⟩
      exact (Z.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          eφ.symm ≪≫
        (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).symm.app _
  -- Helper: pointwise isomorphism on the identity over S gives equality of `StackPoints.ofScheme`.
  have hofScheme_ptIso : ∀ {S : Scheme.{u}} {Z : StackInGroupoids.{u}}
      {φ ψ : StackInGroupoids.Hom (schemeStack S) Z}
      (_ : (φ.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅
        (ψ.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))
      (s : S),
      StackPoints.ofScheme (X := Z) φ s = StackPoints.ofScheme (X := Z) ψ s := by
    intro S Z φ ψ η s
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Z.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Z.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso η)
  -- Pointwise equations from hΦ, hΨ₀, hΨ.
  have hΦ_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Z₁.toSchPseudofunctor.obj b),
      (p.left.app b).toFunctor.map ((eΦ₁.hom.as.app b).toNatTrans.app z) ≫
          z.fst.iso.hom ≫ (g.left.app b).toFunctor.map z.iso.hom =
        ((Φ.app b).toFunctor.obj z).iso.hom ≫
          (t.app b).toFunctor.map ((eΦ₂.hom.as.app b).toNatTrans.app z) := by
    intro b z
    have h := congrArg (fun τ => (τ.as.app b).toNatTrans.app z) hΦ
    change (p.left.app b).toFunctor.map ((eΦ₁.hom.as.app b).toNatTrans.app z) ≫
        (𝟙 _ ≫ z.fst.iso.hom ≫ 𝟙 _ ≫ (g.left.app b).toFunctor.map z.iso.hom ≫ 𝟙 _) =
      𝟙 _ ≫ ((Φ.app b).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
        (t.app b).toFunctor.map ((eΦ₂.hom.as.app b).toNatTrans.app z) at h
    repeat erw [Category.id_comp] at h
    repeat erw [Category.comp_id] at h
    exact h
  have hΨ₀_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : Z₂.toSchPseudofunctor.obj b),
      (p.left.app b).toFunctor.map ((eΨ₀₁.hom.as.app b).toNatTrans.app w) ≫ w.iso.hom =
        ((Ψ₀.app b).toFunctor.obj w).iso.hom ≫
          (g.left.app b).toFunctor.map ((eΨ₀₂.hom.as.app b).toNatTrans.app w) := by
    intro b w
    have h := congrArg (fun τ => (τ.as.app b).toNatTrans.app w) hΨ₀
    change (p.left.app b).toFunctor.map ((eΨ₀₁.hom.as.app b).toNatTrans.app w) ≫
        (w.iso.hom ≫ 𝟙 _) =
      𝟙 _ ≫ ((Ψ₀.app b).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
        (g.left.app b).toFunctor.map ((eΨ₀₂.hom.as.app b).toNatTrans.app w) at h
    repeat erw [Category.id_comp] at h
    repeat erw [Category.comp_id] at h
    exact h
  have hΨ_app : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : Z₂.toSchPseudofunctor.obj b),
      ((eΨ₁.hom.as.app b).toNatTrans.app w).snd ≫
          (eΨ₀₂.hom.as.app b).toNatTrans.app w =
        ((Ψ.app b).toFunctor.obj w).iso.hom ≫
          (t'.app b).toFunctor.map ((eΨ₂.hom.as.app b).toNatTrans.app w) := by
    intro b w
    have h := congrArg (fun τ => (τ.as.app b).toNatTrans.app w) hΨ
    change ((eΨ₁.hom.as.app b).toNatTrans.app w).snd ≫
        (eΨ₀₂.hom.as.app b).toNatTrans.app w =
      𝟙 _ ≫ ((Ψ.app b).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
        (t'.app b).toFunctor.map ((eΨ₂.hom.as.app b).toNatTrans.app w) at h
    repeat erw [Category.id_comp] at h
    exact h
  -- Helper: pointwise isomorphism extracted from a modification isomorphism.
  let isoOfMod : ∀ {F G : SchPseudofunctor.{u}} {A B : F ⟶ G} (_ : A ≅ B)
      (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj b),
      (A.app b).toFunctor.obj x ≅ (B.app b).toFunctor.obj x := fun e b x =>
    { hom := (e.hom.as.app b).toNatTrans.app x
      inv := (e.inv.as.app b).toNatTrans.app x
      hom_inv_id := congrArg (fun τ => (τ.as.app b).toNatTrans.app x) e.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app b).toNatTrans.app x) e.inv_hom_id }
  -- Objectwise isomorphism `Ψ (Φ z) ≅ z` in `Z₁(b)`.
  have hΨΦ : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Z₁.toSchPseudofunctor.obj b),
      (Ψ.app b).toFunctor.obj ((Φ.app b).toFunctor.obj z) ≅ z := by
    intro b z
    let w := (Φ.app b).toFunctor.obj z
    let u := (Ψ₀.app b).toFunctor.obj w
    let z' := (Ψ.app b).toFunctor.obj w
    let α₁ : w.fst ≅ z.fst.fst := isoOfMod eΦ₁ b z
    let α₂ : w.snd ≅ z.snd := isoOfMod eΦ₂ b z
    let β₁ : u.fst ≅ w.fst := isoOfMod eΨ₀₁ b w
    let β₂ : u.snd ≅ (t'.app b).toFunctor.obj w.snd := isoOfMod eΨ₀₂ b w
    let γ₁ : z'.fst ≅ u := isoOfMod eΨ₁ b w
    let γ₂ : z'.snd ≅ w.snd := isoOfMod eΨ₂ b w
    let γ₁_fst : z'.fst.fst ≅ u.fst :=
      { hom := γ₁.hom.fst
        inv := γ₁.inv.fst
        hom_inv_id := congrArg (fun f => f.fst) γ₁.hom_inv_id
        inv_hom_id := congrArg (fun f => f.fst) γ₁.inv_hom_id }
    let γ₁_snd : z'.fst.snd ≅ u.snd :=
      { hom := γ₁.hom.snd
        inv := γ₁.inv.snd
        hom_inv_id := congrArg (fun f => f.snd) γ₁.hom_inv_id
        inv_hom_id := congrArg (fun f => f.snd) γ₁.inv_hom_id }
    let iso_fst : z'.fst ≅ z.fst :=
      Limits.CategoricalPullback.mkIso
        (γ₁_fst ≪≫ β₁ ≪≫ α₁)
        (γ₁_snd ≪≫ β₂ ≪≫ (t'.app b).toFunctor.mapIso α₂ ≪≫ z.iso.symm)
        (by
          have h1 : (p.left.app b).toFunctor.map α₁.hom ≫
              z.fst.iso.hom ≫ (g.left.app b).toFunctor.map z.iso.hom =
              w.iso.hom ≫ (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) :=
            hΦ_app b z
          have h2 : (p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom =
              u.iso.hom ≫ (g.left.app b).toFunctor.map β₂.hom :=
            hΨ₀_app b w
          have h3 : (p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom =
              z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map γ₁.hom.snd :=
            γ₁.hom.w
          refine (cancel_mono ((g.left.app b).toFunctor.map z.iso.hom)).1 ?_
          change ((p.left.app b).toFunctor.map (γ₁.hom.fst ≫ β₁.hom ≫ α₁.hom) ≫ z.fst.iso.hom) ≫
              (g.left.app b).toFunctor.map z.iso.hom =
            (z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map
              (γ₁.hom.snd ≫ β₂.hom ≫ (t'.app b).toFunctor.map α₂.hom ≫ z.iso.inv)) ≫
              (g.left.app b).toFunctor.map z.iso.hom
          have e1 : ((p.left.app b).toFunctor.map (γ₁.hom.fst ≫ β₁.hom ≫ α₁.hom) ≫ z.fst.iso.hom) ≫
                (g.left.app b).toFunctor.map z.iso.hom =
              (p.left.app b).toFunctor.map γ₁.hom.fst ≫
                (p.left.app b).toFunctor.map β₁.hom ≫
                ((p.left.app b).toFunctor.map α₁.hom ≫
                  z.fst.iso.hom ≫ (g.left.app b).toFunctor.map z.iso.hom) := by
            erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
          have e2 : (p.left.app b).toFunctor.map γ₁.hom.fst ≫
                (p.left.app b).toFunctor.map β₁.hom ≫
                ((p.left.app b).toFunctor.map α₁.hom ≫
                  z.fst.iso.hom ≫ (g.left.app b).toFunctor.map z.iso.hom) =
              (p.left.app b).toFunctor.map γ₁.hom.fst ≫
                ((p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom) ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) := by
            rw [h1]
            erw [Category.assoc]
          have e3 : (p.left.app b).toFunctor.map γ₁.hom.fst ≫
                ((p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom) ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) =
              ((p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom) ≫
                (g.left.app b).toFunctor.map β₂.hom ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) := by
            rw [h2]
            erw [Category.assoc, Category.assoc]
            rfl
          have e4 : ((p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom) ≫
                (g.left.app b).toFunctor.map β₂.hom ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) =
              z'.fst.iso.hom ≫
                (g.left.app b).toFunctor.map γ₁.hom.snd ≫
                (g.left.app b).toFunctor.map β₂.hom ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) := by
            rw [h3]
            erw [Category.assoc]
          have e5 : z'.fst.iso.hom ≫
                (g.left.app b).toFunctor.map γ₁.hom.snd ≫
                (g.left.app b).toFunctor.map β₂.hom ≫
                (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) =
              (z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map
                (γ₁.hom.snd ≫ β₂.hom ≫ (t'.app b).toFunctor.map α₂.hom ≫ z.iso.inv)) ≫
                (g.left.app b).toFunctor.map z.iso.hom := by
            erw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
              Category.assoc, Category.assoc, Category.assoc, Category.assoc,
              ← Functor.map_comp ((g.left.app b).toFunctor) z.iso.inv z.iso.hom,
              Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
          exact e1.trans (e2.trans (e3.trans (e4.trans e5))))
    exact Limits.CategoricalPullback.mkIso iso_fst (γ₂ ≪≫ α₂) (by
      have h4 : γ₁.hom.snd ≫ β₂.hom = z'.iso.hom ≫ (t'.app b).toFunctor.map γ₂.hom :=
        hΨ_app b w
      change (γ₁.hom.snd ≫ β₂.hom ≫ (t'.app b).toFunctor.map α₂.hom ≫ z.iso.inv) ≫ z.iso.hom =
        z'.iso.hom ≫ (t'.app b).toFunctor.map (γ₂.hom ≫ α₂.hom)
      have e1 : (γ₁.hom.snd ≫ β₂.hom ≫ (t'.app b).toFunctor.map α₂.hom ≫ z.iso.inv) ≫ z.iso.hom =
          (γ₁.hom.snd ≫ β₂.hom) ≫ (t'.app b).toFunctor.map α₂.hom := by
        erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc]
      have e2 : (γ₁.hom.snd ≫ β₂.hom) ≫ (t'.app b).toFunctor.map α₂.hom =
          z'.iso.hom ≫ (t'.app b).toFunctor.map (γ₂.hom ≫ α₂.hom) := by
        rw [h4]
        erw [Functor.map_comp, Category.assoc]
        rfl
      exact e1.trans e2)
  -- Objectwise isomorphism `Φ (Ψ w) ≅ w` in `Z₂(b)`.
  have hΦΨ : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : Z₂.toSchPseudofunctor.obj b),
      (Φ.app b).toFunctor.obj ((Ψ.app b).toFunctor.obj w) ≅ w := by
    intro b w
    let u := (Ψ₀.app b).toFunctor.obj w
    let z' := (Ψ.app b).toFunctor.obj w
    let w' := (Φ.app b).toFunctor.obj z'
    let α₁ : w'.fst ≅ z'.fst.fst := isoOfMod eΦ₁ b z'
    let α₂ : w'.snd ≅ z'.snd := isoOfMod eΦ₂ b z'
    let β₁ : u.fst ≅ w.fst := isoOfMod eΨ₀₁ b w
    let β₂ : u.snd ≅ (t'.app b).toFunctor.obj w.snd := isoOfMod eΨ₀₂ b w
    let γ₁ : z'.fst ≅ u := isoOfMod eΨ₁ b w
    let γ₂ : z'.snd ≅ w.snd := isoOfMod eΨ₂ b w
    let γ₁_fst : z'.fst.fst ≅ u.fst :=
      { hom := γ₁.hom.fst
        inv := γ₁.inv.fst
        hom_inv_id := congrArg (fun f => f.fst) γ₁.hom_inv_id
        inv_hom_id := congrArg (fun f => f.fst) γ₁.inv_hom_id }
    exact Limits.CategoricalPullback.mkIso (α₁ ≪≫ γ₁_fst ≪≫ β₁) (α₂ ≪≫ γ₂) (by
      have h1 : (p.left.app b).toFunctor.map α₁.hom ≫
          z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map z'.iso.hom =
          w'.iso.hom ≫ (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map α₂.hom) :=
        hΦ_app b z'
      have h2 : (p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom =
          u.iso.hom ≫ (g.left.app b).toFunctor.map β₂.hom :=
        hΨ₀_app b w
      have h3 : (p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom =
          z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map γ₁.hom.snd :=
        γ₁.hom.w
      have h4 : γ₁.hom.snd ≫ β₂.hom = z'.iso.hom ≫ (t'.app b).toFunctor.map γ₂.hom :=
        hΨ_app b w
      change (p.left.app b).toFunctor.map (α₁.hom ≫ γ₁.hom.fst ≫ β₁.hom) ≫ w.iso.hom =
        w'.iso.hom ≫ (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map (α₂.hom ≫ γ₂.hom))
      have e1 : (p.left.app b).toFunctor.map (α₁.hom ≫ γ₁.hom.fst ≫ β₁.hom) ≫ w.iso.hom =
          (p.left.app b).toFunctor.map α₁.hom ≫
            (p.left.app b).toFunctor.map γ₁.hom.fst ≫
            ((p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom) := by
        erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      have e2 : (p.left.app b).toFunctor.map α₁.hom ≫
            (p.left.app b).toFunctor.map γ₁.hom.fst ≫
            ((p.left.app b).toFunctor.map β₁.hom ≫ w.iso.hom) =
          (p.left.app b).toFunctor.map α₁.hom ≫
            ((p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom) ≫
            (g.left.app b).toFunctor.map β₂.hom := by
        rw [h2]
        erw [Category.assoc]
        rfl
      have e3 : (p.left.app b).toFunctor.map α₁.hom ≫
            ((p.left.app b).toFunctor.map γ₁.hom.fst ≫ u.iso.hom) ≫
            (g.left.app b).toFunctor.map β₂.hom =
          (p.left.app b).toFunctor.map α₁.hom ≫
            z'.fst.iso.hom ≫
            (g.left.app b).toFunctor.map (γ₁.hom.snd ≫ β₂.hom) := by
        rw [h3]
        erw [Functor.map_comp, Category.assoc]
      have e4 : (p.left.app b).toFunctor.map α₁.hom ≫
            z'.fst.iso.hom ≫
            (g.left.app b).toFunctor.map (γ₁.hom.snd ≫ β₂.hom) =
          ((p.left.app b).toFunctor.map α₁.hom ≫
            z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map z'.iso.hom) ≫
            (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map γ₂.hom) := by
        erw [h4, Functor.map_comp, Category.assoc, Category.assoc]
      have e5 : ((p.left.app b).toFunctor.map α₁.hom ≫
            z'.fst.iso.hom ≫ (g.left.app b).toFunctor.map z'.iso.hom) ≫
            (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map γ₂.hom) =
          w'.iso.hom ≫
            (g.left.app b).toFunctor.map ((t'.app b).toFunctor.map (α₂.hom ≫ γ₂.hom)) := by
        rw [h1]
        erw [Functor.map_comp, Functor.map_comp, Category.assoc]
        rfl
      exact e1.trans (e2.trans (e3.trans (e4.trans e5))))
  -- Induced continuous maps on point spaces form a homeomorphism commuting with projections.
  let f₁ := Classical.choose (points_map_continuous (X := Z₁) (Y := schemeStack T) r₂)
  let f₂ := Classical.choose (points_map_continuous (X := Z₂) (Y := schemeStack T) s₂)
  let eTo := Classical.choose (points_map_continuous (X := Z₁) (Y := Z₂) Φ)
  let eInv := Classical.choose (points_map_continuous (X := Z₂) (Y := Z₁) Ψ)
  have hf₁_spec := (Classical.choose_spec (points_map_continuous (X := Z₁) (Y := schemeStack T) r₂)).2
  have hf₂_spec := (Classical.choose_spec (points_map_continuous (X := Z₂) (Y := schemeStack T) s₂)).2
  have heTo_cont := (Classical.choose_spec (points_map_continuous (X := Z₁) (Y := Z₂) Φ)).1
  have heTo_spec := (Classical.choose_spec (points_map_continuous (X := Z₁) (Y := Z₂) Φ)).2
  have heInv_cont := (Classical.choose_spec (points_map_continuous (X := Z₂) (Y := Z₁) Ψ)).1
  have heInv_spec := (Classical.choose_spec (points_map_continuous (X := Z₂) (Y := Z₁) Ψ)).2
  have hleft : Function.LeftInverse eInv eTo := by
    intro x
    obtain ⟨S, φ, s, rfl⟩ := hsurj Z₁ x
    dsimp only [eTo, eInv]
    rw [heTo_spec S φ s, heInv_spec S (Pseudofunctor.StrongTrans.vcomp φ Φ) s]
    exact hofScheme_ptIso (hΨΦ (.mk (op S)) ((φ.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) s
  have hright : Function.RightInverse eInv eTo := by
    intro y
    obtain ⟨S, φ, s, rfl⟩ := hsurj Z₂ y
    dsimp only [eTo, eInv]
    rw [heInv_spec S φ s, heTo_spec S (Pseudofunctor.StrongTrans.vcomp φ Ψ) s]
    exact hofScheme_ptIso (hΦΨ (.mk (op S)) ((φ.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) s
  have hfe : ∀ z, f₁ z = f₂ (eTo z) := by
    intro x
    obtain ⟨S, φ, s, rfl⟩ := hsurj Z₁ x
    dsimp only [f₁, f₂, eTo]
    rw [hf₁_spec S φ s, heTo_spec S φ s, hf₂_spec S (Pseudofunctor.StrongTrans.vcomp φ Φ) s]
    exact (hofScheme_ptIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eΦ₂ (.mk (op S)))).app
        ((φ.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) s).symm
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z₁) :=
    dmFiniteTypeProperStacks.pointsTopology Z₁
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z₂) :=
    dmFiniteTypeProperStacks.pointsTopology Z₂
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  let e : dmFiniteTypeProperStacks.points Z₁ ≃ₜ dmFiniteTypeProperStacks.points Z₂ :=
    { toFun := eTo
      invFun := eInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := heTo_cont
      continuous_invFun := heInv_cont }
  have hf₂ : IsClosedMap f₂ := hclosed T t
  have hcomp : f₁ = f₂ ∘ e := funext hfe
  change IsClosedMap f₁
  rw [hcomp]
  exact hf₂.comp e.isClosedMap

end HodgeAtoms.Stack
