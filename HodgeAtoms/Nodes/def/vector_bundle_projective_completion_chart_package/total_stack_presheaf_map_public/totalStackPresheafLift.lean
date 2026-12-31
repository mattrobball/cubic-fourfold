module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u₀} [Category.{v₀} C]

theorem totalStackPresheafLiftFiber_map_eq {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) {v w : (Y.obj b : Type _)} (f : v ⟶ w) :
    s ⟨b.as.unop, v⟩ =
      F.map ((Pseudofunctor.CoGrothendieck.ι X b.as.unop).map ((p.app b).toFunctor.map f)).op
        (s ⟨b.as.unop, w⟩) := by
  have h : (Pseudofunctor.CoGrothendieck.map p).map ((ι Y b.as.unop).map f) =
      (ι X b.as.unop).map ((p.app b).toFunctor.map f) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (p.app b).toFunctor.map (f ≫ (Y.mapId b).inv.toNatTrans.app w) ≫
        (p.naturality (𝟙 b)).hom.toNatTrans.app w =
      ((p.app b).toFunctor.map f ≫
        (X.mapId b).inv.toNatTrans.app ((p.app b).toFunctor.obj w)) ≫ 𝟙 _
    have hId : (Y.mapId b).inv.toNatTrans.app w ≫ (Y.mapId b).hom.toNatTrans.app w =
        𝟙 _ := congrArg (fun t => t.toNatTrans.app w) (Y.mapId b).inv_hom_id
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp_assoc,
      ← (p.app b).toFunctor.map_comp_assoc ((Y.mapId b).inv.toNatTrans.app w)
        ((Y.mapId b).hom.toNatTrans.app w),
      hId]
    erw [(p.app b).toFunctor.map_id w, Category.id_comp, Category.comp_id]
  rw [← h]
  exact hs ((ι Y b.as.unop).map f)

/-- A natural section of a presheaf `F` on `X.CoGrothendieck` (a functor
`X.CoGrothendieckᵒᵖ ⥤ Type u`) pulled back along `p : Y ⟶ X` lifts `p` to a functor on each
fibre into `totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)`. -/
def totalStackPresheafLiftFiber {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) :
    (Y.obj b : Type _) ⥤ ((totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj b : Type _) where
  obj v :=
    ⟨(p.app b).toFunctor.obj v, ULift.up.{u + 1, u} (Discrete.mk (s ⟨b.as.unop, v⟩))⟩
  map {_ _} f :=
    ⟨(p.app b).toFunctor.map f,
      Discrete.eqToHom (totalStackPresheafLiftFiber_map_eq p F s hs b f)⟩
  map_id v :=
    Pseudofunctor.CoGrothendieck.Hom.ext _ _
      ((p.app b).toFunctor.map_id v) Discrete.hom_eq
  map_comp f g :=
    Pseudofunctor.CoGrothendieck.Hom.ext _ _
      ((p.app b).toFunctor.map_comp f g) Discrete.hom_eq

theorem totalStackPresheafLift_nat_hom_eq {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    {a b : LocallyDiscrete Cᵒᵖ} (u : a ⟶ b) (v : (Y.obj a : Type _)) :
    s ⟨b.as.unop, (Y.map u).toFunctor.obj v⟩ =
      F.map ((Pseudofunctor.CoGrothendieck.ι X b.as.unop).map
        ((p.naturality u).hom.toNatTrans.app v)).op
        (F.map (Pseudofunctor.CoGrothendieck.cartesianLift
          ((p.app a).toFunctor.obj v) u.as.unop).op (s ⟨a.as.unop, v⟩)) := by
  let lift := cartesianLift (F := Y) v u.as.unop
  have h : (Pseudofunctor.CoGrothendieck.map p).map lift =
      (ι X b.as.unop).map ((p.naturality u).hom.toNatTrans.app v) ≫
        cartesianLift ((p.app a).toFunctor.obj v) u.as.unop := by
    erw [ι_map_comp_cartesianLift]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [lift]
    exact (Category.comp_id _).symm
  have naturality := hs lift
  erw [h, op_comp, F.map_comp] at naturality
  exact naturality

/-- Along a test-object morphism `b ⟶ a` in `C`, both restrictions take values over the
pullback of `p(v)` to `b`. The right-hand restriction uses the inverse naturality comparison
for `p`.
This is the naturality equation for the section `s`. -/
theorem totalStackPresheafLift_nat_inv_eq {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    {a b : LocallyDiscrete Cᵒᵖ} (u : a ⟶ b) (v : (Y.obj a : Type _)) :
    F.map (Pseudofunctor.CoGrothendieck.cartesianLift
        ((p.app a).toFunctor.obj v) u.as.unop).op (s ⟨a.as.unop, v⟩) =
      F.map ((Pseudofunctor.CoGrothendieck.ι X b.as.unop).map
        ((p.naturality u).inv.toNatTrans.app v)).op
        (s ⟨b.as.unop, (Y.map u).toFunctor.obj v⟩) := by
  have h : (p.naturality u).inv.toNatTrans.app v ≫ (p.naturality u).hom.toNatTrans.app v =
      𝟙 _ := congrArg (fun t => t.toNatTrans.app v) (p.naturality u).inv_hom_id
  rw [totalStackPresheafLift_nat_hom_eq p F s hs u v]
  erw [← types_comp_apply, ← F.map_comp, ← op_comp, ← (ι X b.as.unop).map_comp, h]
  rw [(ι X b.as.unop).map_id, op_id, F.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lift `p : Y ⟶ X` to `totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)` using the natural section `s`.
The component at `b` sends `v` to `(p_b(v), s(b, v))` and lifts fibre arrows and restriction
comparisons of `p` using the discrete arrows supplied by naturality of `s`. -/
def totalStackPresheafLift {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y)) :
    Y ⟶ totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F) := by
  have hom_ext (b : LocallyDiscrete Cᵒᵖ)
      {x y : (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj b} {f g : x ⟶ y}
      (h : f.base = g.base) : f = g :=
    Pseudofunctor.CoGrothendieck.Hom.ext f g h Discrete.hom_eq
  have naturality₂ {A B : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
      (app : ∀ a, A.obj a ⟶ B.obj a)
      (naturality : ∀ {a b} (f : a ⟶ b), A.map f ≫ app b ≅ app a ≫ B.map f)
      {a b : LocallyDiscrete Cᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
      A.map₂ η ▷ app b ≫ (naturality g).hom =
        (naturality f).hom ≫ app a ◁ B.map₂ η := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  let T := totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)
  have eq_of_base {D : Cat.{u, u + 1}} {b : LocallyDiscrete Cᵒᵖ}
      {L R : D ⟶ T.obj b} {left right : L ⟶ R}
      (h : ∀ q, (left.toNatTrans.app q).base = (right.toNatTrans.app q).base) :
      left = right :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun q => hom_ext b (h q)))
  -- Keep the coherence proofs generic in the components and comparisons.
  let unitLeft (app : ∀ a, Y.obj a ⟶ T.obj a)
      (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ app b ≅ app a ≫ T.map f)
      (a : LocallyDiscrete Cᵒᵖ) :=
    (nat (𝟙 a)).hom ≫ app a ◁ (T.mapId a).hom
  let unitRight (app : ∀ a, Y.obj a ⟶ T.obj a) (a : LocallyDiscrete Cᵒᵖ) :=
    (Y.mapId a).hom ▷ app a ≫ (λ_ (app a)).hom ≫ (ρ_ (app a)).inv
  have unit_of_base (app : ∀ a, Y.obj a ⟶ T.obj a)
      (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ app b ≅ app a ≫ T.map f)
      (h : ∀ a q, ((unitLeft app nat a).toNatTrans.app q).base =
        ((unitRight app a).toNatTrans.app q).base)
      (a : LocallyDiscrete Cᵒᵖ) : unitLeft app nat a = unitRight app a :=
    eq_of_base (h a)
  let compLeft (app : ∀ a, Y.obj a ⟶ T.obj a)
      (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ app b ≅ app a ≫ T.map f)
      {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :=
    (nat (f ≫ g)).hom ≫ app a ◁ (T.mapComp f g).hom
  let compRight (app : ∀ a, Y.obj a ⟶ T.obj a)
      (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ app b ≅ app a ≫ T.map f)
      {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :=
    (Y.mapComp f g).hom ▷ app c ≫ (α_ _ _ _).hom ≫ Y.map f ◁ (nat g).hom ≫
      (α_ _ _ _).inv ≫ (nat f).hom ▷ T.map g ≫ (α_ _ _ _).hom
  have comp_of_base (app : ∀ a, Y.obj a ⟶ T.obj a)
      (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ app b ≅ app a ≫ T.map f)
      (h : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) q,
        ((compLeft app nat f g).toNatTrans.app q).base =
          ((compRight app nat f g).toNatTrans.app q).base)
      {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
      compLeft app nat f g = compRight app nat f g :=
    eq_of_base (h f g)
  let app (b : LocallyDiscrete Cᵒᵖ) : Y.obj b ⟶ (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).obj b :=
    Functor.toCatHom (totalStackPresheafLiftFiber p F s hs b)
  let naturality {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
      Y.map f ≫ app b ≅ app a ≫ (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).map f := by
    let base := Cat.Hom.toNatIso (p.naturality f)
    exact Cat.Hom.isoMk (NatIso.ofComponents
      (fun v =>
        { hom := ⟨base.hom.app v,
            Discrete.eqToHom (totalStackPresheafLift_nat_hom_eq p F s hs f v)⟩
          inv := ⟨base.inv.app v,
            Discrete.eqToHom (totalStackPresheafLift_nat_inv_eq p F s hs f v)⟩
          hom_inv_id := hom_ext b (base.hom_inv_id_app v)
          inv_hom_id := hom_ext b (base.inv_hom_id_app v) })
      (fun k => hom_ext b (base.hom.naturality k)))
  have baseId (a : LocallyDiscrete Cᵒᵖ) (q : Y.obj a) :=
    congrArg (fun t => t.toNatTrans.app q) (p.naturality_id a)
  have baseComp {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (q : Y.obj a) :=
    congrArg (fun t => t.toNatTrans.app q) (p.naturality_comp f g)
  have baseComp' {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (q : Y.obj a) :
      ((compLeft app naturality f g).toNatTrans.app q).base =
        ((compRight app naturality f g).toNatTrans.app q).base := by
    have hEq := congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (totalStackMapCompHom_eq (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)
        f.as.unop g.as.unop ((app a).toFunctor.obj q))
    exact (congrArg (((p.naturality (f ≫ g)).hom.toNatTrans.app q ≫ ·)) hEq).trans (baseComp f g q)
  exact
    { app := app
      naturality := fun f => naturality f
      naturality_naturality := fun η => naturality₂ app naturality η
      naturality_id := fun a => unit_of_base app naturality baseId a
      naturality_comp := fun f g => comp_of_base app naturality baseComp' f g }


theorem totalStackPresheafMap_natural {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (α : F ⟶ G)
    {y' y : (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)).CoGrothendieck} (f : y' ⟶ y) :
    α.app (op ⟨y'.base, y'.fiber.base⟩) y'.fiber.fiber.down.as =
      G.map ((Pseudofunctor.CoGrothendieck.map (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).map f).op
        (α.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as) := by
  have hmap : (Pseudofunctor.CoGrothendieck.map (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).map f =
      (ι X y'.base).map f.fiber.base ≫ cartesianLift y.fiber.base f.base := by
    erw [ι_map_comp_cartesianLift]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [totalStackProj]
    rfl
  have hfib : y'.fiber.fiber.down.as =
      F.map ((Pseudofunctor.CoGrothendieck.map (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).map f).op
        y.fiber.fiber.down.as := by
    rw [hmap]
    erw [op_comp, F.map_comp]
    exact Discrete.eq_of_hom f.fiber.fiber
  rw [hfib]
  exact congrArg (fun φ => φ y.fiber.fiber.down.as) (α.naturality
    ((Pseudofunctor.CoGrothendieck.map (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))).map f).op)

/-- A natural transformation `α : F ⟶ G` between presheaves `F, G : X.CoGrothendieckᵒᵖ ⥤ Type u`
on `X.CoGrothendieck` induces a strong transformation
`totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F) ⟶ totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G)` over `X`. -/
def totalStackPresheafMap {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F) ⟶ totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G) :=
  totalStackPresheafLift (totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)) G
    (fun y => α.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
    (fun f => totalStackPresheafMap_natural α f)

section

variable {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
  {F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (α : F ⟶ G) (b : LocallyDiscrete Cᵒᵖ)
  {x y : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).obj b}

/-- A map of section presheaves preserves the underlying object and applies the given
presheaf map to the section. -/
theorem totalStackPresheafMap_app_obj
    (x : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)).obj b) :
    ((totalStackPresheafMap α).app b).toFunctor.obj x =
      ⟨x.base, ULift.up (Discrete.mk (α.app (op ⟨b.as.unop, x.base⟩) x.fiber.down.as))⟩ := by
  rfl

/-- A map of section presheaves preserves the underlying arrow in the fibre of the base. -/
theorem totalStackPresheafMap_app_map_base (f : x ⟶ y) :
    (((totalStackPresheafMap α).app b).toFunctor.map f).base = f.base := by
  rfl

end

end HodgeAtoms.Stack
