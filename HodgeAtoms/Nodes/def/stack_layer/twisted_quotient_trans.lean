module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-! # Twisted quotient strong transformations for trivial coherent actions

Given a strong transformation `j : F ⟶ Z` between category-valued pseudofunctors on `Cᵒᵖ` and a
coherent family of automorphisms `τ U g : j.app ⟨op U⟩ ≅ j.app ⟨op U⟩` indexed by sections of a
group presheaf `P`, we construct the strong transformation
`twistedQuotientTrans : (trivialCoherentAction P F).action ⟶ p₀.comp Z`
whose restriction to identity labels is `j` and whose label isomorphism at `(U, g, x)` is
`τ U g` at `x`. We also extract such a family `τ` from compatible vertical endomorphisms in
`Z.CoGrothendieck`. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w z r

namespace HodgeAtoms.Stack

section VerticalFiber

variable {C : Type u} [Category.{v} C] {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- The endomorphism in the fiber `Z(U)` corresponding to a vertical endomorphism of `⟨U, y⟩`
in `Z.CoGrothendieck`. -/
def verticalFiber {U : C} {y : Z.obj ⟨op U⟩}
    (φ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩) (hφ : φ.base = 𝟙 U) : y ⟶ y :=
  φ.fiber ≫ eqToHom (by rw [hφ]; rfl) ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y

/-- Two equal vertical endomorphisms have the same vertical fiber. -/
theorem verticalFiber_congr {U : C} {y : Z.obj ⟨op U⟩}
    {φ ψ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩} (h : φ = ψ)
    (hφ : φ.base = 𝟙 U) (hψ : ψ.base = 𝟙 U) :
    verticalFiber (Z := Z) φ hφ = verticalFiber (Z := Z) ψ hψ := by
  subst h
  rfl

/-- The vertical fiber of the identity arrow is the identity morphism. -/
theorem verticalFiber_id {U : C} (y : Z.obj ⟨op U⟩) :
    verticalFiber (Z := Z) (𝟙 (⟨U, y⟩ : Z.CoGrothendieck)) rfl = 𝟙 y := by
  change (Z.mapId ⟨op U⟩).inv.toNatTrans.app y ≫ 𝟙 _ ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y = 𝟙 y
  rw [Category.id_comp]
  exact Cat.Hom.inv_hom_id_toNatTrans_app (Z.mapId ⟨op U⟩) y

private theorem map₂_app_eq_eqToHom {D : Type*} [Category* D]
    (P : LocallyDiscrete D ⥤ᵖ Cat.{w, z}) {a b : LocallyDiscrete D}
    {f g : a ⟶ b} (t : f ⟶ g) (x : P.obj a) :
    (P.map₂ t).toNatTrans.app x = eqToHom (by rw [LocallyDiscrete.eq_of_hom t]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom t
  obtain rfl : t = 𝟙 f := Subsingleton.elim _ _
  simp

private theorem mapComp_id_left_inv_app_eq {U V : C} (u : U ⟶ V) (y : Z.obj ⟨op V⟩) :
    (Z.mapComp (𝟙 (⟨op V⟩ : LocallyDiscrete Cᵒᵖ)) u.op.toLoc).inv.toNatTrans.app y =
      (Z.map u.op.toLoc).toFunctor.map ((Z.mapId ⟨op V⟩).hom.toNatTrans.app y) ≫
        eqToHom (by rw [Category.id_comp]; rfl) := by
  have h := Z.mapComp_id_left_inv_app u.op.toLoc y
  rw [map₂_app_eq_eqToHom] at h
  exact h

private theorem mapComp_id_right_inv_app_eq {U V : C} (u : U ⟶ V) (y : Z.obj ⟨op V⟩) :
    (Z.mapComp u.op.toLoc (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ))).inv.toNatTrans.app y =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map u.op.toLoc).toFunctor.obj y) ≫
        eqToHom (by rw [Category.comp_id]; rfl) := by
  have h := Z.mapComp_id_right_inv_app u.op.toLoc y
  rw [map₂_app_eq_eqToHom] at h
  exact h

/-- Taking the vertical fiber respects composition of vertical endomorphisms. -/
theorem verticalFiber_comp {U : C} {y : Z.obj ⟨op U⟩}
    (φ ψ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩)
    (hφ : φ.base = 𝟙 U) (hψ : ψ.base = 𝟙 U) :
    verticalFiber (Z := Z) (φ ≫ ψ)
        (by change φ.base ≫ ψ.base = 𝟙 U; rw [hφ, hψ, Category.id_comp]) =
      verticalFiber (Z := Z) φ hφ ≫ verticalFiber (Z := Z) ψ hψ := by
  rcases φ with ⟨b₁, f₁⟩
  rcases ψ with ⟨b₂, f₂⟩
  dsimp only at hφ hψ
  subst hφ hψ
  have hid : (𝟙 U).op.toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by simp
  have hmc : (Z.mapComp (𝟙 U).op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y ≫
      eqToHom (by rw [hid, Category.id_comp] :
        (Z.map ((𝟙 U).op.toLoc ≫ (𝟙 U).op.toLoc)).toFunctor.obj y =
          (Z.map (𝟙 ⟨op U⟩)).toFunctor.obj y) =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map (𝟙 U).op.toLoc).toFunctor.obj y) ≫
        eqToHom (by rw [hid]; rfl) := by
    have h : (Z.mapComp (𝟙 U).op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y =
        (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map (𝟙 U).op.toLoc).toFunctor.obj y) ≫
          eqToHom (by rw [hid, Category.comp_id]; rfl) :=
      mapComp_id_right_inv_app_eq (Z := Z) (𝟙 U) y
    rw [h, Category.assoc, eqToHom_trans]
  change (f₁ ≫ (Z.map (𝟙 U).op.toLoc).toFunctor.map f₂ ≫
      (Z.mapComp (𝟙 U).op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y) ≫
      eqToHom (by rw [hid, Category.id_comp]) ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y =
    (f₁ ≫ 𝟙 _ ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y) ≫
      (f₂ ≫ 𝟙 _ ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y)
  simp only [Category.id_comp, Category.assoc]
  rw [reassoc_of% hmc]
  have hnat : (Z.map (𝟙 U).op.toLoc).toFunctor.map f₂ ≫
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map (𝟙 U).op.toLoc).toFunctor.obj y) =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app y ≫ f₂ :=
    (Z.mapId ⟨op U⟩).hom.toNatTrans.naturality f₂
  rw [reassoc_of% hnat]
  simp only [eqToHom_refl, Category.id_comp]

/-- Commutation of vertical endomorphisms with an arbitrary arrow in `Z.CoGrothendieck`,
read on fibers. -/
theorem verticalFiber_comm {U V : C} {x : Z.obj ⟨op U⟩} {y : Z.obj ⟨op V⟩}
    (φ : (⟨U, x⟩ : Z.CoGrothendieck) ⟶ ⟨U, x⟩) (hφ : φ.base = 𝟙 U)
    (ψ : (⟨V, y⟩ : Z.CoGrothendieck) ⟶ ⟨V, y⟩) (hψ : ψ.base = 𝟙 V)
    (m : (⟨U, x⟩ : Z.CoGrothendieck) ⟶ ⟨V, y⟩)
    (hcomm : φ ≫ m = m ≫ ψ) :
    verticalFiber (Z := Z) φ hφ ≫ m.fiber =
      m.fiber ≫ (Z.map m.base.op.toLoc).toFunctor.map (verticalFiber (Z := Z) ψ hψ) := by
  rcases φ with ⟨b₁, f₁⟩
  rcases ψ with ⟨b₂, f₂⟩
  rcases m with ⟨u, g⟩
  dsimp only at hφ hψ
  subst hφ hψ
  have hidU : (𝟙 U).op.toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by simp
  have hidV : (𝟙 V).op.toLoc = 𝟙 (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) := by simp
  have hf := Pseudofunctor.CoGrothendieck.Hom.congr hcomm
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] at hf
  have hmcR : (Z.mapComp u.op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y ≫
      eqToHom (by rw [hidU, Category.comp_id] :
        (Z.map (u.op.toLoc ≫ (𝟙 U).op.toLoc)).toFunctor.obj y =
          (Z.map u.op.toLoc).toFunctor.obj y) =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map u.op.toLoc).toFunctor.obj y) := by
    have h : (Z.mapComp u.op.toLoc (𝟙 U).op.toLoc).inv.toNatTrans.app y =
        (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map u.op.toLoc).toFunctor.obj y) ≫
          eqToHom (by rw [hidU, Category.comp_id]; rfl) :=
      mapComp_id_right_inv_app_eq (Z := Z) u y
    rw [h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hmcL : (Z.mapComp (𝟙 V).op.toLoc u.op.toLoc).inv.toNatTrans.app y ≫
      eqToHom (by rw [hidV, Category.id_comp] :
        (Z.map ((𝟙 V).op.toLoc ≫ u.op.toLoc)).toFunctor.obj y =
          (Z.map u.op.toLoc).toFunctor.obj y) =
      (Z.map u.op.toLoc).toFunctor.map ((Z.mapId ⟨op V⟩).hom.toNatTrans.app y) := by
    have h : (Z.mapComp (𝟙 V).op.toLoc u.op.toLoc).inv.toNatTrans.app y =
        (Z.map u.op.toLoc).toFunctor.map ((Z.mapId ⟨op V⟩).hom.toNatTrans.app y) ≫
          eqToHom (by rw [hidV, Category.id_comp]; rfl) :=
      mapComp_id_left_inv_app_eq (Z := Z) u y
    rw [h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hf' := congrArg (· ≫ eqToHom (by rw [hidU, Category.comp_id] :
    (Z.map (u.op.toLoc ≫ (𝟙 U).op.toLoc)).toFunctor.obj y =
      (Z.map u.op.toLoc).toFunctor.obj y)) hf
  simp only [Category.assoc, eqToHom_trans] at hf'
  rw [hmcR, hmcL] at hf'
  have hnat : (Z.map (𝟙 U).op.toLoc).toFunctor.map g ≫
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((Z.map u.op.toLoc).toFunctor.obj y) =
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app x ≫ g :=
    (Z.mapId ⟨op U⟩).hom.toNatTrans.naturality g
  rw [hnat, ← (Z.map u.op.toLoc).toFunctor.map_comp] at hf'
  change (f₁ ≫ 𝟙 _ ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app x) ≫ g =
    g ≫ (Z.map u.op.toLoc).toFunctor.map (f₂ ≫ 𝟙 _ ≫ (Z.mapId ⟨op V⟩).hom.toNatTrans.app y)
  simp only [Category.id_comp, Category.assoc] at hf' ⊢
  exact hf'

end VerticalFiber

section TwistedTrans

variable {C : Type u} [Category.{v} C]
  (P : Cᵒᵖ ⥤ GrpCat.{r})
  (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
  (j : F ⟶ Z)

private theorem groth_delooped_comp_fiber
    {a b c : LocallyDiscrete (Grothendieck (deloopedPresheaf P))}
    (f : a ⟶ b) (g : b ⟶ c) :
    @Eq (P.obj c.as.base) (f ≫ g).as.fiber
      (@HMul.hMul (P.obj c.as.base) (P.obj c.as.base) (P.obj c.as.base) _
        g.as.fiber ((P.map g.as.base).hom f.as.fiber)) := by
  have h := Grothendieck.comp_fiber f.as g.as
  change (f.as ≫ g.as).fiber = _
  rw [h]
  simp only [eqToHom_refl, Category.id_comp]
  exact @SingleObj.comp_as_mul (P.obj c.as.base) _ _ _ _
    ((P.map g.as.base).hom f.as.fiber) g.as.fiber

/-- Construct a strong transformation from `(trivialCoherentAction P F).action` to `p₀.comp Z`
by twisting `j` with a coherent multiplicative family of automorphisms `τ U g : j_U ≅ j_U`. -/
@[blueprint "twisted_quotient_trans"]
def twistedQuotientTrans
    (τ : ∀ (U : C), P.obj (op U) → (j.app ⟨op U⟩ ≅ j.app ⟨op U⟩))
    (hOne : ∀ U, τ U 1 = Iso.refl _)
    (hMul : ∀ U (g h : P.obj (op U)), τ U g ≪≫ τ U h = τ U (g * h))
    (hNat : ∀ {U V : C} (u : U ⟶ V) (g : P.obj (op V)),
      (F.map u.op.toLoc ◁ (τ U ((P.map u.op).hom g)).hom) ≫ (j.naturality u.op.toLoc).hom =
        (j.naturality u.op.toLoc).hom ≫ ((τ V g).hom ▷ Z.map u.op.toLoc)) :
    (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z where
  app a := j.app ⟨a.as.base⟩
  naturality {a b} f :=
    Bicategory.whiskerLeftIso (F.map f.as.base.toLoc) (τ b.as.base.unop f.as.fiber) ≪≫
      j.naturality f.as.base.toLoc
  naturality_naturality {a b} {f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp
  naturality_id a := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let x' : F.obj ⟨a.as.base⟩ := x
    have hj := congrArg (fun η => η.toNatTrans.app x') (j.naturality_id ⟨a.as.base⟩)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hj
    have hτ1 : (τ a.as.base.unop (𝟙 a : a ⟶ a).as.fiber).hom.toNatTrans.app
        ((F.map (𝟙 a : a ⟶ a).as.base.toLoc).toFunctor.obj x') = 𝟙 _ := by
      have h1 : (𝟙 a : a ⟶ a).as.fiber = (1 : P.obj a.as.base) := rfl
      rw [h1, hOne]; rfl
    change ((τ a.as.base.unop (𝟙 a : a ⟶ a).as.fiber).hom.toNatTrans.app
          ((F.map (𝟙 a : a ⟶ a).as.base.toLoc).toFunctor.obj x') ≫
        (j.naturality (𝟙 ⟨a.as.base⟩)).hom.toNatTrans.app x') ≫
        (Z.map₂ (𝟙 (𝟙 ⟨a.as.base⟩)) ≫ (Z.mapId ⟨a.as.base⟩).hom).toNatTrans.app
          ((j.app ⟨a.as.base⟩).toFunctor.obj x') =
      (j.app ⟨a.as.base⟩).toFunctor.map
          ((F.map₂ (𝟙 (𝟙 ⟨a.as.base⟩)) ≫ (F.mapId ⟨a.as.base⟩).hom).toNatTrans.app x') ≫
        (λ_ (j.app ⟨a.as.base⟩)).hom.toNatTrans.app x' ≫
        (ρ_ (j.app ⟨a.as.base⟩)).inv.toNatTrans.app x'
    rw [hτ1, Category.id_comp, Z.map₂_id, F.map₂_id, Category.id_comp, Category.id_comp]
    exact hj
  naturality_comp {a b c} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let x' : F.obj ⟨a.as.base⟩ := x
    have hfg_fiber := groth_delooped_comp_fiber P f g
    have hj := congrArg (fun η => η.toNatTrans.app x')
      (j.naturality_comp f.as.base.toLoc g.as.base.toLoc)
    have hnat_app_raw := congrArg (fun η => η.toNatTrans.app ((F.map f.as.base.toLoc).toFunctor.obj x'))
      (hNat g.as.base.unop f.as.fiber)
    have hmul_app := congrArg (fun e => e.hom.toNatTrans.app
        ((F.map (f.as.base ≫ g.as.base).toLoc).toFunctor.obj x'))
      (hMul c.as.base.unop g.as.fiber ((P.map g.as.base).hom f.as.fiber))
    simp only [Iso.trans_hom, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom.comp_toFunctor, Functor.comp_obj]
      at hj hnat_app_raw hmul_app
    have hnat_app :
        (τ c.as.base.unop ((P.map g.as.base).hom f.as.fiber)).hom.toNatTrans.app
            ((F.map g.as.base.toLoc).toFunctor.obj ((F.map f.as.base.toLoc).toFunctor.obj x')) ≫
          (j.naturality g.as.base.toLoc).hom.toNatTrans.app
            ((F.map f.as.base.toLoc).toFunctor.obj x') =
        (j.naturality g.as.base.toLoc).hom.toNatTrans.app
            ((F.map f.as.base.toLoc).toFunctor.obj x') ≫
          (Z.map g.as.base.toLoc).toFunctor.map
            ((τ b.as.base.unop f.as.fiber).hom.toNatTrans.app
              ((F.map f.as.base.toLoc).toFunctor.obj x')) :=
      hnat_app_raw
    change ((τ c.as.base.unop (f ≫ g).as.fiber).hom.toNatTrans.app
          ((F.map (f.as.base.toLoc ≫ g.as.base.toLoc)).toFunctor.obj x') ≫
        (j.naturality (f.as.base.toLoc ≫ g.as.base.toLoc)).hom.toNatTrans.app x') ≫
        (Z.map₂ (𝟙 (f.as.base.toLoc ≫ g.as.base.toLoc)) ≫
          (Z.mapComp f.as.base.toLoc g.as.base.toLoc).hom).toNatTrans.app
          ((j.app ⟨a.as.base⟩).toFunctor.obj x') =
      (j.app ⟨c.as.base⟩).toFunctor.map
          ((F.map₂ (𝟙 (f.as.base.toLoc ≫ g.as.base.toLoc)) ≫
            (F.mapComp f.as.base.toLoc g.as.base.toLoc).hom).toNatTrans.app x') ≫
        𝟙 _ ≫
        ((τ c.as.base.unop g.as.fiber).hom.toNatTrans.app
            ((F.map g.as.base.toLoc).toFunctor.obj ((F.map f.as.base.toLoc).toFunctor.obj x')) ≫
          (j.naturality g.as.base.toLoc).hom.toNatTrans.app
            ((F.map f.as.base.toLoc).toFunctor.obj x')) ≫
        𝟙 _ ≫
        (Z.map g.as.base.toLoc).toFunctor.map
          ((τ b.as.base.unop f.as.fiber).hom.toNatTrans.app
              ((F.map f.as.base.toLoc).toFunctor.obj x') ≫
            (j.naturality f.as.base.toLoc).hom.toNatTrans.app x') ≫
        𝟙 _
    have hhj : (j.naturality (f.as.base.toLoc ≫ g.as.base.toLoc)).hom.toNatTrans.app x' ≫
        (Z.mapComp f.as.base.toLoc g.as.base.toLoc).hom.toNatTrans.app
          ((j.app ⟨a.as.base⟩).toFunctor.obj x') =
      (j.app ⟨c.as.base⟩).toFunctor.map
          ((F.mapComp f.as.base.toLoc g.as.base.toLoc).hom.toNatTrans.app x') ≫
        (j.naturality g.as.base.toLoc).hom.toNatTrans.app
          ((F.map f.as.base.toLoc).toFunctor.obj x') ≫
        (Z.map g.as.base.toLoc).toFunctor.map
          ((j.naturality f.as.base.toLoc).hom.toNatTrans.app x') := by
      change _ = _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ at hj
      simpa only [Category.id_comp, Category.comp_id] using hj
    have hmul_lhs : (τ c.as.base.unop (f ≫ g).as.fiber).hom.toNatTrans.app
        ((F.map (f.as.base.toLoc ≫ g.as.base.toLoc)).toFunctor.obj x') =
        (τ c.as.base.unop g.as.fiber).hom.toNatTrans.app
          ((F.map (f.as.base.toLoc ≫ g.as.base.toLoc)).toFunctor.obj x') ≫
        (τ c.as.base.unop ((P.map g.as.base).hom f.as.fiber)).hom.toNatTrans.app
          ((F.map (f.as.base.toLoc ≫ g.as.base.toLoc)).toFunctor.obj x') :=
      (congrArg (fun k : P.obj c.as.base =>
        (τ c.as.base.unop k).hom.toNatTrans.app
          ((F.map (f.as.base.toLoc ≫ g.as.base.toLoc)).toFunctor.obj x')) hfg_fiber).trans
        hmul_app.symm
    have hτnat2 := (τ c.as.base.unop g.as.fiber).hom.toNatTrans.naturality
      ((F.mapComp f.as.base.toLoc g.as.base.toLoc).hom.toNatTrans.app x')
    have hτnat1 := (τ c.as.base.unop ((P.map g.as.base).hom f.as.fiber)).hom.toNatTrans.naturality
      ((F.mapComp f.as.base.toLoc g.as.base.toLoc).hom.toNatTrans.app x')
    have hZmap := (Z.map g.as.base.toLoc).toFunctor.map_comp
      ((τ b.as.base.unop f.as.fiber).hom.toNatTrans.app ((F.map f.as.base.toLoc).toFunctor.obj x'))
      ((j.naturality f.as.base.toLoc).hom.toNatTrans.app x')
    rw [Z.map₂_id, F.map₂_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.id_comp, Category.comp_id, hmul_lhs, Category.assoc, Category.assoc, hhj, hZmap]
    simp only [Category.assoc]
    rw [← Category.assoc ((j.naturality g.as.base.toLoc).hom.toNatTrans.app _), ← hnat_app]
    simp only [Category.assoc]
    rw [← Category.assoc ((τ c.as.base.unop ((P.map g.as.base).hom f.as.fiber)).hom.toNatTrans.app _),
      ← hτnat1]
    simp only [Category.assoc]
    rw [← Category.assoc ((τ c.as.base.unop g.as.fiber).hom.toNatTrans.app _), ← hτnat2]
    simp only [Category.assoc]
    rfl

/-- The component of `twistedQuotientTrans` at an object is the corresponding component of `j`. -/
theorem twistedQuotientTrans_app
    (τ : ∀ (U : C), P.obj (op U) → (j.app ⟨op U⟩ ≅ j.app ⟨op U⟩))
    (hOne : ∀ U, τ U 1 = Iso.refl _)
    (hMul : ∀ U (g h : P.obj (op U)), τ U g ≪≫ τ U h = τ U (g * h))
    (hNat : ∀ {U V : C} (u : U ⟶ V) (g : P.obj (op V)),
      (F.map u.op.toLoc ◁ (τ U ((P.map u.op).hom g)).hom) ≫ (j.naturality u.op.toLoc).hom =
        (j.naturality u.op.toLoc).hom ≫ ((τ V g).hom ▷ Z.map u.op.toLoc))
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf P))) :
    (twistedQuotientTrans P F Z j τ hOne hMul hNat).app a = j.app ⟨a.as.base⟩ := by
  rfl

/-- The naturality isomorphism of `twistedQuotientTrans` twists `j.naturality` by `τ`. -/
theorem twistedQuotientTrans_naturality_hom_app
    (τ : ∀ (U : C), P.obj (op U) → (j.app ⟨op U⟩ ≅ j.app ⟨op U⟩))
    (hOne : ∀ U, τ U 1 = Iso.refl _)
    (hMul : ∀ U (g h : P.obj (op U)), τ U g ≪≫ τ U h = τ U (g * h))
    (hNat : ∀ {U V : C} (u : U ⟶ V) (g : P.obj (op V)),
      (F.map u.op.toLoc ◁ (τ U ((P.map u.op).hom g)).hom) ≫ (j.naturality u.op.toLoc).hom =
        (j.naturality u.op.toLoc).hom ≫ ((τ V g).hom ▷ Z.map u.op.toLoc))
    {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf P))} (f : a ⟶ b)
    (x : F.obj ⟨a.as.base⟩) :
    HEq (((twistedQuotientTrans P F Z j τ hOne hMul hNat).naturality f).hom.toNatTrans.app x)
      ((τ b.as.base.unop f.as.fiber).hom.toNatTrans.app ((F.map f.as.base.toLoc).toFunctor.obj x) ≫
        (j.naturality f.as.base.toLoc).hom.toNatTrans.app x) := by
  exact HEq.rfl

/-- The label isomorphism of `twistedQuotientTrans` at `(U, g, x)` is heterogeneously equal to
`τ U g` at `x`. -/
theorem twistedQuotientTrans_labelIso_heq
    (τ : ∀ (U : C), P.obj (op U) → (j.app ⟨op U⟩ ≅ j.app ⟨op U⟩))
    (hOne : ∀ U, τ U 1 = Iso.refl _)
    (hMul : ∀ U (g h : P.obj (op U)), τ U g ≪≫ τ U h = τ U (g * h))
    (hNat : ∀ {U V : C} (u : U ⟶ V) (g : P.obj (op V)),
      (F.map u.op.toLoc ◁ (τ U ((P.map u.op).hom g)).hom) ≫ (j.naturality u.op.toLoc).hom =
        (j.naturality u.op.toLoc).hom ≫ ((τ V g).hom ▷ Z.map u.op.toLoc))
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    HEq (trivialActionLabelIso P F Z (twistedQuotientTrans P F Z j τ hOne hMul hNat) U g x).hom
      ((τ U g).hom.toNatTrans.app x) := by
  apply heq_of_eq
  rw [trivialActionLabelIso_hom]
  change (j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      ((τ U g).hom.toNatTrans.app ((F.map (𝟙 ⟨op U⟩)).toFunctor.obj x) ≫
        (j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app x) ≫
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj x) =
    (τ U g).hom.toNatTrans.app x
  have hnat := (τ U g).hom.toNatTrans.naturality ((F.mapId ⟨op U⟩).inv.toNatTrans.app x)
  rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc]
  have hj := congrArg (fun η => η.toNatTrans.app x) (j.naturality_id ⟨op U⟩)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hj
  have hcancel : (j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app x ≫
      (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj x) = 𝟙 _ := by
    rw [hj]
    have hl : (λ_ (j.app ⟨op U⟩)).hom.toNatTrans.app x ≫
        (ρ_ (j.app ⟨op U⟩)).inv.toNatTrans.app x = 𝟙 _ := by
      simp [Bicategory.leftUnitor, Bicategory.rightUnitor]
    rw [hl, Category.comp_id, ← (j.app ⟨op U⟩).toFunctor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app, (j.app ⟨op U⟩).toFunctor.map_id]
  rw [hcancel, Category.comp_id]
  rfl

/-- Restricting `twistedQuotientTrans` to identity labels recovers `j`. -/
theorem twistedQuotientTrans_restrict_eq
    (τ : ∀ (U : C), P.obj (op U) → (j.app ⟨op U⟩ ≅ j.app ⟨op U⟩))
    (hOne : ∀ U, τ U 1 = Iso.refl _)
    (hMul : ∀ U (g h : P.obj (op U)), τ U g ≪≫ τ U h = τ U (g * h))
    (hNat : ∀ {U V : C} (u : U ⟶ V) (g : P.obj (op V)),
      (F.map u.op.toLoc ◁ (τ U ((P.map u.op).hom g)).hom) ≫ (j.naturality u.op.toLoc).hom =
        (j.naturality u.op.toLoc).hom ≫ ((τ V g).hom ▷ Z.map u.op.toLoc))
    (hZ : P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z) = Z) :
    ((trivialCoherentAction P F).restrict ▸ hZ ▸
      Pseudofunctor.whiskerLeft P.singleObjSection.toFunctor.toPseudofunctor
        (twistedQuotientTrans P F Z j τ hOne hMul hNat)) = j := by
  let q := twistedQuotientTrans P F Z j τ hOne hMul hNat
  let L := Pseudofunctor.whiskerLeft P.singleObjSection.toFunctor.toPseudofunctor q
  have hCast : ∀ {X₁ X₂ Y₁ Y₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (∀ U, HEq (f.app U) (g.app U)) →
      (∀ {U V} (u : U ⟶ V), HEq (f.naturality u) (g.naturality u)) →
      (hX ▸ hY ▸ f : X₂ ⟶ Y₂) = g := by
    intro X₁ X₂ Y₁ Y₂ hX hY f g hApp hNat'
    subst hX hY
    cases f with | mk app₁ nat₁ _ _ _ =>
    cases g with | mk app₂ nat₂ _ _ _ =>
    have ha : app₁ = app₂ := funext fun U => eq_of_heq (hApp U)
    subst ha
    have hn : @nat₁ = @nat₂ := by
      funext U V u
      exact eq_of_heq (hNat' u)
    subst hn
    rfl
  refine hCast (trivialCoherentAction P F).restrict hZ L j (fun _ => HEq.rfl) (fun {U V} u => ?_)
  apply heq_of_eq
  apply Iso.ext
  change (F.map u ◁ (τ V.as.unop 1).hom) ≫ (j.naturality u).hom = (j.naturality u).hom
  rw [hOne V.as.unop]
  change (F.map u ◁ 𝟙 (j.app V)) ≫ (j.naturality u).hom = (j.naturality u).hom
  rw [Bicategory.whiskerLeft_id, Category.id_comp]

/-- Extract the coherent family of automorphisms `τ U g : j.app ⟨op U⟩ ≅ j.app ⟨op U⟩` from a
compatible family of vertical endomorphisms in `Z.CoGrothendieck`. -/
def verticalEndoNatIso
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    (U : C) (g : P.obj (op U)) : j.app ⟨op U⟩ ≅ j.app ⟨op U⟩ := by
  have hnat_in_x : ∀ (g₀ : P.obj (op U)) {x y : F.obj ⟨op U⟩} (k : x ⟶ y),
      verticalFiber (T U g₀ x) (hBase U g₀ x) ≫ (j.app ⟨op U⟩).toFunctor.map k =
        (j.app ⟨op U⟩).toFunctor.map k ≫ verticalFiber (T U g₀ y) (hBase U g₀ y) := by
    intro g₀ x y k
    let f : (⟨U, x⟩ : F.CoGrothendieck) ⟶ ⟨U, y⟩ :=
      ⟨𝟙 U, k ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
    let jf : (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj y⟩ :=
      (Pseudofunctor.CoGrothendieck.map j).map f
    have hc := verticalFiber_comm (T U g₀ x) (hBase U g₀ x) (T U g₀ y) (hBase U g₀ y) jf (by
      have h := hNat f g₀
      have h1 : (P.map f.base.op).hom g₀ = g₀ := by
        change (P.map (𝟙 (op U))).hom g₀ = g₀
        rw [P.map_id]; rfl
      rwa [h1] at h)
    have hmf : jf.fiber =
        (j.app ⟨op U⟩).toFunctor.map k ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y) := by
      change (j.app ⟨op U⟩).toFunctor.map (k ≫ (F.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫
          (j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y = _
      rw [(j.app ⟨op U⟩).toFunctor.map_comp, Category.assoc]
      congr 1
      have hj := congrArg (fun η => η.toNatTrans.app y) (j.naturality_id ⟨op U⟩)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hj
      have hl : (λ_ (j.app ⟨op U⟩)).hom.toNatTrans.app y ≫
          (ρ_ (j.app ⟨op U⟩)).inv.toNatTrans.app y = 𝟙 _ := by
        simp [Bicategory.leftUnitor, Bicategory.rightUnitor]
      have hj' : (j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y ≫
          (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y) =
          (j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).hom.toNatTrans.app y) := by
        rw [hl] at hj
        exact hj.trans (Category.comp_id _)
      have hmul := congrArg (· ≫ (Z.mapId ⟨op U⟩).inv.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y))
        (congrArg ((j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫ ·) hj')
      rw [← Category.assoc ((j.app ⟨op U⟩).toFunctor.map _), ← (j.app ⟨op U⟩).toFunctor.map_comp,
        Cat.Hom.inv_hom_id_toNatTrans_app, (j.app ⟨op U⟩).toFunctor.map_id, Category.id_comp,
        Category.assoc, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app] at hmul
      simpa [Cat.Hom.id_toFunctor] using hmul
    have hc' : verticalFiber (T U g₀ x) (hBase U g₀ x) ≫
        (j.app ⟨op U⟩).toFunctor.map k ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y) =
      ((j.app ⟨op U⟩).toFunctor.map k ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y)) ≫
        (Z.map (𝟙 ⟨op U⟩)).toFunctor.map (verticalFiber (T U g₀ y) (hBase U g₀ y)) := by
      rw [hmf] at hc
      exact hc
    have hZnat := ((Z.mapId ⟨op U⟩).inv.toNatTrans.naturality
      (verticalFiber (T U g₀ y) (hBase U g₀ y))).symm
    dsimp only [Cat.Hom.id_toFunctor, Functor.id_map] at hZnat
    rw [Category.assoc, hZnat, ← Category.assoc] at hc'
    have hmul := congrArg (· ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y)) hc'
    simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] at hmul
    simpa [Cat.Hom.id_toFunctor] using hmul
  refine
    { hom := Cat.Hom₂.ofNatTrans
        { app := fun x => verticalFiber (T U g x) (hBase U g x)
          naturality := fun _ _ k => (hnat_in_x g k).symm }
      inv := Cat.Hom₂.ofNatTrans
        { app := fun x => verticalFiber (T U g⁻¹ x) (hBase U g⁻¹ x)
          naturality := fun _ _ k => (hnat_in_x g⁻¹ k).symm }
      hom_inv_id := by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        change verticalFiber (T U g x) (hBase U g x) ≫
            verticalFiber (T U g⁻¹ x) (hBase U g⁻¹ x) = 𝟙 _
        rw [← verticalFiber_comp]
        exact (verticalFiber_congr (by rw [hMul, mul_inv_cancel, hOne]) _ rfl).trans
          (verticalFiber_id _)
      inv_hom_id := by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
        change verticalFiber (T U g⁻¹ x) (hBase U g⁻¹ x) ≫
            verticalFiber (T U g x) (hBase U g x) = 𝟙 _
        rw [← verticalFiber_comp]
        exact (verticalFiber_congr (by rw [hMul, inv_mul_cancel, hOne]) _ rfl).trans
          (verticalFiber_id _) }

/-- The component of `verticalEndoNatIso` at `x` is `verticalFiber (T U g x)`. -/
theorem verticalEndoNatIso_hom_app
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    (verticalEndoNatIso P F Z j T hBase hOne hMul hNat U g).hom.toNatTrans.app x =
      verticalFiber (T U g x) (hBase U g x) := by
  rfl

/-- `verticalEndoNatIso` sends the identity section to the identity isomorphism. -/
theorem verticalEndoNatIso_one
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    (U : C) :
    verticalEndoNatIso P F Z j T hBase hOne hMul hNat U 1 = Iso.refl _ := by
  apply Iso.ext; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
  rw [verticalEndoNatIso_hom_app]
  exact (verticalFiber_congr (hOne U x) (hBase U 1 x) rfl).trans (verticalFiber_id _)

/-- `verticalEndoNatIso` is multiplicative in the group section. -/
theorem verticalEndoNatIso_mul
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    (U : C) (g h : P.obj (op U)) :
    verticalEndoNatIso P F Z j T hBase hOne hMul hNat U g ≪≫
      verticalEndoNatIso P F Z j T hBase hOne hMul hNat U h =
      verticalEndoNatIso P F Z j T hBase hOne hMul hNat U (g * h) := by
  apply Iso.ext; apply Cat.Hom₂.ext; apply NatTrans.ext; funext x
  simp only [Iso.trans_hom, Cat.Hom₂.comp_app, verticalEndoNatIso_hom_app]
  rw [← verticalFiber_comp]
  exact verticalFiber_congr (hMul U g h x) _ (hBase U (g * h) x)

/-- `verticalEndoNatIso` is natural with respect to base morphisms `u : U ⟶ V`. -/
theorem verticalEndoNatIso_nat
    (T : ∀ (U : C), P.obj (op U) → (x : F.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T U g x).base = 𝟙 U)
    (hOne : ∀ U x, T U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T U g x ≫ T U h x = T U (g * h) x)
    (hNat : ∀ {z z' : F.CoGrothendieck} (f : z ⟶ z') (g' : P.obj (op z'.base)),
      T z.base ((P.map f.base.op).hom g') z.fiber ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T z'.base g' z'.fiber)
    {U V : C} (u : U ⟶ V) (g : P.obj (op V)) :
    (F.map u.op.toLoc ◁
        (verticalEndoNatIso P F Z j T hBase hOne hMul hNat U ((P.map u.op).hom g)).hom) ≫
        (j.naturality u.op.toLoc).hom =
      (j.naturality u.op.toLoc).hom ≫
        ((verticalEndoNatIso P F Z j T hBase hOne hMul hNat V g).hom ▷ Z.map u.op.toLoc) := by
  apply Cat.Hom₂.ext; apply NatTrans.ext; funext y
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    verticalEndoNatIso_hom_app]
  let f : (⟨U, (F.map u.op.toLoc).toFunctor.obj y⟩ : F.CoGrothendieck) ⟶ ⟨V, y⟩ := ⟨u, 𝟙 _⟩
  have hc := verticalFiber_comm
    (T U ((P.map u.op).hom g) ((F.map u.op.toLoc).toFunctor.obj y))
    (hBase U ((P.map u.op).hom g) ((F.map u.op.toLoc).toFunctor.obj y))
    (T V g y) (hBase V g y)
    ((Pseudofunctor.CoGrothendieck.map j).map f)
    (hNat f g)
  have hmf : ((Pseudofunctor.CoGrothendieck.map j).map f).fiber =
      (j.naturality u.op.toLoc).hom.toNatTrans.app y := by
    change (j.app ⟨op U⟩).toFunctor.map (𝟙 _) ≫ (j.naturality u.op.toLoc).hom.toNatTrans.app y = _
    rw [(j.app ⟨op U⟩).toFunctor.map_id, Category.id_comp]
  rw [hmf] at hc
  exact hc

end TwistedTrans

end HodgeAtoms.Stack
