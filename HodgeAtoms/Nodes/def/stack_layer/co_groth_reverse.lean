module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans.api
import Mathlib.CategoryTheory.Groupoid.Basic

/-! # Reversing arrows from `CoGrothendieck` to `Grothendieck` and twisted transformations

For a groupoid-valued pseudofunctor `Z` on `Cᵒᵖ`, inverting fiber morphisms reverses any arrow
`f : x ⟶ y` in `Z.CoGrothendieck` to `coGrothReverse Z f : ⟨op y.base, y.fiber⟩ ⟶ ⟨op x.base, x.fiber⟩`
in `Z.Grothendieck`. When `q = twistedQuotientTrans` is built from a compatible family of vertical
endomorphisms `T` in `Z.CoGrothendieck`, the action of `Grothendieck.map q` (forgetting group
labels) on any morphism `φ` in the Grothendieck category of the trivial coherent action agrees
with `coGrothReverse Z` applied to the twisted image of the reversed morphism in
`Z.CoGrothendieck`. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w z r

namespace HodgeAtoms.Stack

section Reverse

variable {C : Type u} [Category.{v} C]
  (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) [∀ U, IsGroupoid (Z.obj U)]

private theorem map₂_app_eq_eqToHom_rev {D : Type*} [Category* D]
    (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z}) {a b : LocallyDiscrete D}
    {f g : a ⟶ b} (t : f ⟶ g) (x : P.obj a) :
    (P.map₂ t).toNatTrans.app x = eqToHom (by rw [LocallyDiscrete.eq_of_hom t]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom t
  obtain rfl : t = 𝟙 f := Subsingleton.elim _ _
  simp

private theorem grpd_inv_comp_map {M N : Type*} [Category* M] [IsGroupoid M]
    [Category* N] [IsGroupoid N] (F : N ⥤ M) {x z : M} {y v : N}
    (f : x ⟶ F.obj y) (g : y ⟶ v) (c : z ⟶ F.obj v) (d : F.obj v ⟶ z) (h : d ≫ c = 𝟙 _) :
    inv (f ≫ F.map g ≫ d) = c ≫ F.map (inv g) ≫ inv f := by
  apply IsIso.inv_eq_of_hom_inv_id
  simp only [Category.assoc, reassoc_of% h]
  rw [← F.map_comp_assoc]
  simp

/-- Reverse a morphism in `Z.CoGrothendieck` to a morphism in `Z.Grothendieck` by inverting its
fiber isomorphism. -/
def coGrothReverse {x y : Z.CoGrothendieck} (f : x ⟶ y) :
    (⟨op y.base, y.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base, x.fiber⟩ :=
  ⟨f.base.op, inv f.fiber⟩

/-- Unfolding equation for `coGrothReverse`. -/
theorem coGrothReverse_eq {x y : Z.CoGrothendieck} (f : x ⟶ y) :
    coGrothReverse Z f = ⟨f.base.op, inv f.fiber⟩ := by
  rfl

/-- `coGrothReverse` preserves identities. -/
theorem coGrothReverse_id (x : Z.CoGrothendieck) :
    coGrothReverse Z (𝟙 x) = 𝟙 (⟨op x.base, x.fiber⟩ : Z.Grothendieck) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.id_comp]
  exact IsIso.inv_eq_of_hom_inv_id (Cat.Hom.inv_hom_id_toNatTrans_app (Z.mapId ⟨op x.base⟩) _)

/-- `coGrothReverse` reverses composition. -/
theorem coGrothReverse_comp {x y z : Z.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z) :
    coGrothReverse Z (f ≫ g) = coGrothReverse Z g ≫ coGrothReverse Z f := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.id_comp]
  exact grpd_inv_comp_map (Z.map f.base.op.toLoc).toFunctor f.fiber g.fiber
    ((Z.mapComp g.base.op.toLoc f.base.op.toLoc).hom.toNatTrans.app z.fiber)
    ((Z.mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app z.fiber)
    (Cat.Hom.inv_hom_id_toNatTrans_app _ _)

/-- Reversing a vertical endomorphism `φ` with `φ.base = 𝟙 U` gives the inverse of
`verticalFiber φ` precomposed with `Z.mapId`. -/
theorem coGrothReverse_vertical {U : C} {y : Z.obj ⟨op U⟩}
    (φ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩) (hφ : φ.base = 𝟙 U) :
    coGrothReverse Z φ =
      ⟨𝟙 (op U), (Z.mapId ⟨op U⟩).hom.toNatTrans.app y ≫ inv (verticalFiber φ hφ)⟩ := by
  rcases φ with ⟨b, f⟩
  dsimp only at hφ
  subst hφ
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.id_comp]
  apply IsIso.inv_eq_of_hom_inv_id
  have hv : verticalFiber (Z := Z) (⟨𝟙 U, f⟩ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩) rfl =
      f ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y := by
    rw [verticalFiber_eq, eqToHom_refl, Category.id_comp]
  change f ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y ≫ inv (verticalFiber _ rfl) = 𝟙 _
  rw [← Category.assoc, ← hv, IsIso.hom_inv_id]

end Reverse

section TwistedReverse

variable {C : Type u} [Category.{v} C]
  (P : Cᵒᵖ ⥤ GrpCat.{r})
  (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
  [∀ U, IsGroupoid (F.obj U)] [∀ U, IsGroupoid (Z.obj U)]
  (j : F ⟶ Z)

omit [∀ U, IsGroupoid (F.obj U)] [∀ U, IsGroupoid (Z.obj U)] in
/-- The object of `Z.Grothendieck` obtained by applying `Grothendieck.map (twistedQuotientTrans ...)`
and forgetting labels is `(w.base.base, j(w.fiber))`. -/
theorem twistedQuotientTrans_forget_obj
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    (w : (trivialCoherentAction P F).action.Grothendieck) :
    let τ := verticalEndoNatIso P F Z j T hBase hOne hMul hNat
    let q := twistedQuotientTrans P F Z j τ
      (verticalEndoNatIso_one P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_mul P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_nat P F Z j T hBase hOne hMul hNat)
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) Z
    K.obj ((Pseudofunctor.Grothendieck.map q).obj w) =
      (⟨op w.base.base.unop, (j.app ⟨op w.base.base.unop⟩).toFunctor.obj w.fiber⟩ :
        Z.Grothendieck) := by
  intro τ q K
  refine Pseudofunctor.Grothendieck.ext rfl ?_
  change HEq ((q.app ⟨w.base⟩).toFunctor.obj w.fiber)
    ((j.app ⟨w.base.base⟩).toFunctor.obj w.fiber)
  rw [twistedQuotientTrans_app]

/-- Reversing `T V₂ g x₂ ≫ (CoGrothendieck.map j).map k` recovers the action of
`Grothendieck.map (twistedQuotientTrans ...)` (with group labels forgotten) on any morphism `φ`
in the Grothendieck category of the trivial coherent action. -/
theorem coGrothReverse_twistedQuotientTrans
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    {w₁ w₂ : (trivialCoherentAction P F).action.Grothendieck} (φ : w₁ ⟶ w₂) :
    let τ := verticalEndoNatIso P F Z j T hBase hOne hMul hNat
    let q := twistedQuotientTrans P F Z j τ
      (verticalEndoNatIso_one P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_mul P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_nat P F Z j T hBase hOne hMul hNat)
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) Z
    let k : (⟨w₂.base.base.unop, w₂.fiber⟩ : F.CoGrothendieck) ⟶ ⟨w₁.base.base.unop, w₁.fiber⟩ :=
      ⟨φ.base.base.unop, inv φ.fiber⟩
    eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm ≫
      K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
      eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂) =
      coGrothReverse Z
        (T w₂.base.base.unop φ.base.fiber w₂.fiber ≫
          (Pseudofunctor.CoGrothendieck.map j).map k) := by
  intro τ q K k
  let V₁ : C := w₁.base.base.unop
  let V₂ : C := w₂.base.base.unop
  let u : V₂ ⟶ V₁ := φ.base.base.unop
  let g : P.obj (op V₂) := φ.base.fiber
  let x₁ : F.obj ⟨op V₁⟩ := w₁.fiber
  let x₂ : F.obj ⟨op V₂⟩ := w₂.fiber
  rw [coGrothReverse_comp, coGrothReverse_vertical Z (T V₂ g x₂) (hBase V₂ g x₂)]
  have hbase_lhs :
      (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm ≫
        K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
        eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)).base =
      u.op := by
    change Pseudofunctor.Grothendieck.Hom.base
        (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm) ≫
      u.op ≫
      Pseudofunctor.Grothendieck.Hom.base
        (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)) = u.op
    have hb1 : Pseudofunctor.Grothendieck.Hom.base
        (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm) =
        𝟙 (op V₁) := by
      have aux : ∀ {a b : Z.Grothendieck} (h : a = b) (hb : a.base = b.base),
          (eqToHom h).base = eqToHom hb := by rintro a _ rfl _; rfl
      exact (aux (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm rfl).trans
        (eqToHom_refl _ rfl)
    have hb2 : Pseudofunctor.Grothendieck.Hom.base
        (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)) =
        𝟙 (op V₂) := by
      have aux : ∀ {a b : Z.Grothendieck} (h : a = b) (hb : a.base = b.base),
          (eqToHom h).base = eqToHom hb := by rintro a _ rfl _; rfl
      exact (aux (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂) rfl).trans
        (eqToHom_refl _ rfl)
    rw [hb1, hb2, Category.id_comp, Category.comp_id]
  have hbase_rhs :
      (coGrothReverse Z ((Pseudofunctor.CoGrothendieck.map j).map k) ≫
        (⟨𝟙 (op V₂), (Z.mapId ⟨op V₂⟩).hom.toNatTrans.app ((j.app ⟨op V₂⟩).toFunctor.obj x₂) ≫
          inv (verticalFiber (T V₂ g x₂) (hBase V₂ g x₂))⟩ :
          (⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.Grothendieck) ⟶
            ⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩)).base =
      u.op := by
    change u.op ≫ 𝟙 (op V₂) = u.op
    exact Category.comp_id _
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (hbase_lhs.trans hbase_rhs.symm) ?_
  have hmc :
      (Z.mapComp u.op.toLoc (𝟙 (⟨op V₂⟩ : LocallyDiscrete Cᵒᵖ))).hom.toNatTrans.app
          ((j.app ⟨op V₁⟩).toFunctor.obj x₁) =
        eqToHom (by rw [Category.comp_id]; rfl) ≫
          (Z.mapId ⟨op V₂⟩).inv.toNatTrans.app
            ((Z.map u.op.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁)) := by
    have h := Z.mapComp_id_right_hom_app u.op.toLoc ((j.app ⟨op V₁⟩).toFunctor.obj x₁)
    rw [map₂_app_eq_eqToHom_rev] at h
    exact h
  have hjk_inv :
      inv ((Pseudofunctor.CoGrothendieck.map j).map k).fiber =
        (j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
          (j.app ⟨op V₂⟩).toFunctor.map φ.fiber := by
    apply IsIso.inv_eq_of_hom_inv_id
    change ((j.app ⟨op V₂⟩).toFunctor.map (inv φ.fiber) ≫
        (j.naturality u.op.toLoc).hom.toNatTrans.app x₁) ≫
        ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
          (j.app ⟨op V₂⟩).toFunctor.map φ.fiber) = 𝟙 _
    rw [Category.assoc, ← Category.assoc ((j.naturality u.op.toLoc).hom.toNatTrans.app x₁),
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
      ← (j.app ⟨op V₂⟩).toFunctor.map_comp, IsIso.inv_hom_id, (j.app ⟨op V₂⟩).toFunctor.map_id]
  have hτ_inv :
      inv (verticalFiber (T V₂ g x₂) (hBase V₂ g x₂)) =
        (τ V₂ g).inv.toNatTrans.app x₂ := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← verticalEndoNatIso_hom_app P F Z j T hBase hOne hMul hNat V₂ g x₂]
    exact Cat.Hom.hom_inv_id_toNatTrans_app (τ V₂ g) x₂
  have hτ_nat :
      (τ V₂ g).inv.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁) ≫
        (j.app ⟨op V₂⟩).toFunctor.map φ.fiber =
      (j.app ⟨op V₂⟩).toFunctor.map φ.fiber ≫ (τ V₂ g).inv.toNatTrans.app x₂ :=
    ((τ V₂ g).inv.toNatTrans.naturality φ.fiber).symm
  have hZnat :
      (Z.mapId ⟨op V₂⟩).inv.toNatTrans.app
          ((Z.map u.op.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁)) ≫
        (Z.map (𝟙 ⟨op V₂⟩)).toFunctor.map
          ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
            (j.app ⟨op V₂⟩).toFunctor.map φ.fiber) =
      ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
          (j.app ⟨op V₂⟩).toFunctor.map φ.fiber) ≫
        (Z.mapId ⟨op V₂⟩).inv.toNatTrans.app ((j.app ⟨op V₂⟩).toFunctor.obj x₂) :=
    ((Z.mapId ⟨op V₂⟩).inv.toNatTrans.naturality _).symm
  have hq_inv :
      HEq ((q.naturality φ.base.toLoc).inv.toNatTrans.app x₁)
        ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
          (τ V₂ g).inv.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁)) := by
    have hq_hom := twistedQuotientTrans_naturality_hom_app P F Z j τ
      (verticalEndoNatIso_one P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_mul P F Z j T hBase hOne hMul hNat)
      (verticalEndoNatIso_nat P F Z j T hBase hOne hMul hNat) φ.base.toLoc x₁
    have h_app1 : q.app ⟨w₁.base⟩ = j.app ⟨op V₁⟩ :=
      twistedQuotientTrans_app P F Z j τ _ _ _ ⟨w₁.base⟩
    have h_app2 : q.app ⟨w₂.base⟩ = j.app ⟨op V₂⟩ :=
      twistedQuotientTrans_app P F Z j τ _ _ _ ⟨w₂.base⟩
    have hinv_generic :
        ∀ {C' : Type z} [Category.{w} C'] {a₁ b₁ a₂ b₂ : C'}
          (ha : a₁ = a₂) (hb : b₁ = b₂)
          (e₁ : a₁ ⟶ b₁) [IsIso e₁] (e₂ : a₂ ⟶ b₂) [IsIso e₂]
          (e₁' : b₁ ⟶ a₁) (e₂' : b₂ ⟶ a₂),
          HEq e₁ e₂ → e₁ ≫ e₁' = 𝟙 a₁ → e₂ ≫ e₂' = 𝟙 a₂ → HEq e₁' e₂' := by
      rintro C' _ a₁ b₁ _ _ rfl rfl e₁ _ e₂ _ e₁' e₂' he h1 h2
      obtain rfl := eq_of_heq he
      exact heq_of_eq ((cancel_epi e₁).mp (h1.trans h2.symm))
    refine hinv_generic
      (congrArg (fun (H : F.obj ⟨op V₂⟩ ⟶ Z.obj ⟨op V₂⟩) =>
        H.toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj x₁)) h_app2)
      (congrArg (fun (H : F.obj ⟨op V₁⟩ ⟶ Z.obj ⟨op V₁⟩) =>
        (Z.map u.op.toLoc).toFunctor.obj (H.toFunctor.obj x₁)) h_app1)
      ((q.naturality φ.base.toLoc).hom.toNatTrans.app x₁)
      ((τ V₂ g).hom.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁) ≫
        (j.naturality u.op.toLoc).hom.toNatTrans.app x₁)
      ((q.naturality φ.base.toLoc).inv.toNatTrans.app x₁)
      ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
        (τ V₂ g).inv.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁))
      hq_hom
      (Cat.Hom.hom_inv_id_toNatTrans_app (q.naturality φ.base.toLoc) x₁)
      (by
        rw [Category.assoc, ← Category.assoc ((j.naturality u.op.toLoc).hom.toNatTrans.app x₁),
          Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
          Cat.Hom.hom_inv_id_toNatTrans_app])
  have h_lhs_fiber :
      HEq (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm ≫
          K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
          eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)).fiber
        ((j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
          (τ V₂ g).inv.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁) ≫
          (j.app ⟨op V₂⟩).toFunctor.map φ.fiber) := by
    have h1 := eqToHom_comp_heq
      (K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
        eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂))
      (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm
    have h2 := comp_eqToHom_heq (K.map ((Pseudofunctor.Grothendieck.map q).map φ))
      (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)
    have hmor : HEq (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm ≫
        K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
        eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂))
        (K.map ((Pseudofunctor.Grothendieck.map q).map φ)) := h1.trans h2
    have hfib : ∀ {a₁ b₁ a₂ b₂ : Z.Grothendieck} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂), HEq m₁ m₂ → HEq m₁.fiber m₂.fiber := by
      rintro a₁ b₁ _ _ rfl rfl m₁ m₂ hm
      obtain rfl := eq_of_heq hm
      exact HEq.rfl
    have hfib1 := hfib (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm
      (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂).symm _ _ hmor
    have hmap_fib : HEq ((q.app ⟨w₂.base⟩).toFunctor.map φ.fiber)
        ((j.app ⟨op V₂⟩).toFunctor.map φ.fiber) := by
      have h_app2 : q.app ⟨w₂.base⟩ = j.app ⟨op V₂⟩ :=
        twistedQuotientTrans_app P F Z j τ _ _ _ ⟨w₂.base⟩
      have aux : ∀ (H₁ H₂ : F.obj ⟨op V₂⟩ ⟶ Z.obj ⟨op V₂⟩), H₁ = H₂ →
          HEq (H₁.toFunctor.map φ.fiber) (H₂.toFunctor.map φ.fiber) := by
        rintro H₁ _ rfl; exact HEq.rfl
      exact aux _ _ h_app2
    have hcomp_heq : ∀ {C' : Type z} [Category.{w} C'] {a₁ b₁ c₁ a₂ b₂ c₂ : C'}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
        (f₁ : a₁ ⟶ b₁) (g₁ : b₁ ⟶ c₁) (f₂ : a₂ ⟶ b₂) (g₂ : b₂ ⟶ c₂),
        HEq f₁ f₂ → HEq g₁ g₂ → HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
      rintro C' _ a₁ b₁ c₁ _ _ _ rfl rfl rfl f₁ g₁ f₂ g₂ hf hg
      obtain rfl := eq_of_heq hf
      obtain rfl := eq_of_heq hg
      exact HEq.rfl
    refine hfib1.trans ?_
    change HEq ((q.naturality φ.base.toLoc).inv.toNatTrans.app x₁ ≫
        (q.app ⟨w₂.base⟩).toFunctor.map φ.fiber) _
    rw [← Category.assoc]
    have h_app1 : q.app ⟨w₁.base⟩ = j.app ⟨op V₁⟩ :=
      twistedQuotientTrans_app P F Z j τ _ _ _ ⟨w₁.base⟩
    have h_app2 : q.app ⟨w₂.base⟩ = j.app ⟨op V₂⟩ :=
      twistedQuotientTrans_app P F Z j τ _ _ _ ⟨w₂.base⟩
    exact hcomp_heq
      (congrArg (fun (H : F.obj ⟨op V₁⟩ ⟶ Z.obj ⟨op V₁⟩) =>
        (Z.map u.op.toLoc).toFunctor.obj (H.toFunctor.obj x₁)) h_app1)
      (congrArg (fun (H : F.obj ⟨op V₂⟩ ⟶ Z.obj ⟨op V₂⟩) =>
        H.toFunctor.obj ((F.map u.op.toLoc).toFunctor.obj x₁)) h_app2)
      (congrArg (fun (H : F.obj ⟨op V₂⟩ ⟶ Z.obj ⟨op V₂⟩) => H.toFunctor.obj x₂) h_app2)
      _ _ _ _ hq_inv hmap_fib
  have h_rhs_eq :
      (eqToHom (congrArg (fun b : op V₁ ⟶ op V₂ =>
          (Z.map b.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁)) hbase_rhs.symm) ≫
        (coGrothReverse Z ((Pseudofunctor.CoGrothendieck.map j).map k) ≫
          (⟨𝟙 (op V₂), (Z.mapId ⟨op V₂⟩).hom.toNatTrans.app ((j.app ⟨op V₂⟩).toFunctor.obj x₂) ≫
            inv (verticalFiber (T V₂ g x₂) (hBase V₂ g x₂))⟩ :
            (⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.Grothendieck) ⟶
              ⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩)).fiber :
        (Z.map u.op.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁) ⟶
          (j.app ⟨op V₂⟩).toFunctor.obj x₂) =
      (j.naturality u.op.toLoc).inv.toNatTrans.app x₁ ≫
        (τ V₂ g).inv.toNatTrans.app ((F.map u.op.toLoc).toFunctor.obj x₁) ≫
        (j.app ⟨op V₂⟩).toFunctor.map φ.fiber := by
    change eqToHom _ ≫
      (Z.mapComp u.op.toLoc (𝟙 (⟨op V₂⟩ : LocallyDiscrete Cᵒᵖ))).hom.toNatTrans.app
        ((j.app ⟨op V₁⟩).toFunctor.obj x₁) ≫
      (Z.map (𝟙 (⟨op V₂⟩ : LocallyDiscrete Cᵒᵖ))).toFunctor.map
        (inv ((Pseudofunctor.CoGrothendieck.map j).map k).fiber) ≫
      (Z.mapId ⟨op V₂⟩).hom.toNatTrans.app ((j.app ⟨op V₂⟩).toFunctor.obj x₂) ≫
      inv (verticalFiber (T V₂ g x₂) (hBase V₂ g x₂)) = _
    rw [hmc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hjk_inv, hτ_inv,
      reassoc_of% hZnat,
      ← Category.assoc ((Z.mapId ⟨op V₂⟩).inv.toNatTrans.app _),
      Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp, hτ_nat]
  have h_lhs_eq :
      HEq (eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₁).symm ≫
          K.map ((Pseudofunctor.Grothendieck.map q).map φ) ≫
          eqToHom (twistedQuotientTrans_forget_obj P F Z j T hBase hOne hMul hNat w₂)).fiber
        (eqToHom (congrArg (fun b : op V₁ ⟶ op V₂ =>
            (Z.map b.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁)) hbase_rhs.symm) ≫
          (coGrothReverse Z ((Pseudofunctor.CoGrothendieck.map j).map k) ≫
            (⟨𝟙 (op V₂), (Z.mapId ⟨op V₂⟩).hom.toNatTrans.app ((j.app ⟨op V₂⟩).toFunctor.obj x₂) ≫
              inv (verticalFiber (T V₂ g x₂) (hBase V₂ g x₂))⟩ :
              (⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.Grothendieck) ⟶
                ⟨op V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩)).fiber :
          (Z.map u.op.toLoc).toFunctor.obj ((j.app ⟨op V₁⟩).toFunctor.obj x₁) ⟶
            (j.app ⟨op V₂⟩).toFunctor.obj x₂) :=
    h_lhs_fiber.trans (heq_of_eq h_rhs_eq.symm)
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (h_lhs_eq.trans (eqToHom_comp_heq _ _)))

end TwistedReverse

end HodgeAtoms.Stack
