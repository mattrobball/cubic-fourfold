module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import StacksFrontier.CategoryTheory.FiberedCategory.FiberedInGroupoidsPseudofunctor

public section

open CategoryTheory
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

open Functor

attribute [local implicit_reducible] Fiber Fiber.fiberInclusion

/-- A morphism in the total category of the pseudofunctor of a cleavage is sent
to its fibre morphism followed by the chosen cartesian lift. -/
private noncomputable def coGrothendieckToFibered {C : Type u} [Category.{v} C]
    {E : Type w} [Category.{z} E] {p : E ⥤ C} (c : (Stacks.CategoryTheory.Functor.ChoiceOfPullbacks p)) :
    c.pseudofunctor.CoGrothendieck ⥤ E where
  obj X := X.fiber.val
  map {X Y} f := f.fiber.val ≫ c.map f.base Y.fiber
  map_id X := by
    let e := c.idIso (𝟙 X.base) rfl X.fiber
    have he := c.fiberInclusion_map_idIso_hom (𝟙 X.base) rfl X.fiber
    change e.hom.val = c.map (𝟙 X.base) X.fiber at he
    change e.inv.val ≫ c.map (𝟙 X.base) X.fiber = 𝟙 _
    exact (congrArg (e.inv.val ≫ ·) he.symm).trans (congrArg Subtype.val e.inv_hom_id)
  map_comp {X Y Z} f g := by
    have hComp := c.compIso_inv_fac f.base g.base (f.base ≫ g.base) rfl Z.fiber
    have hMap := c.homMap_fac f.base g.fiber
    change (f.fiber.val ≫ (c.homMap f.base g.fiber).val ≫
      (c.compIso f.base g.base (f.base ≫ g.base) rfl Z.fiber).inv.val) ≫
      c.map (f.base ≫ g.base) Z.fiber =
      (f.fiber.val ≫ c.map f.base Y.fiber) ≫ (g.fiber.val ≫ c.map g.base Z.fiber)
    change (c.compIso f.base g.base (f.base ≫ g.base) rfl Z.fiber).inv.val ≫
      c.map (f.base ≫ g.base) Z.fiber =
      c.map f.base (c.obj g.base Z.fiber) ≫ c.map g.base Z.fiber at hComp
    change (c.homMap f.base g.fiber).val ≫ c.map f.base (c.obj g.base Z.fiber) =
      c.map f.base Y.fiber ≫ g.fiber.val at hMap
    erw [Category.assoc, Category.assoc, hComp,
      ← Category.assoc (c.homMap f.base g.fiber).val, hMap]
    erw [Category.assoc (c.map f.base Y.fiber) g.fiber.val (c.map g.base Z.fiber),
      Category.assoc f.fiber.val (c.map f.base Y.fiber) (g.fiber.val ≫ c.map g.base Z.fiber)]
    rfl

/-- A fibred category is, over the base, equivalent to the Grothendieck construction of a
pseudofunctor whose values are its fibres up to equivalence, hence locally small when the fibres are. -/
@[blueprint "fibered_category_coGrothendieck_equivalence"]
theorem fiberedCategory_coGrothendieck_equivalence {C : Type u} [Category.{v} C]
    {E : Type w} [Category.{z} E] (p : E ⥤ C) [p.IsFibered]
    (h : ∀ b, LocallySmall.{r} (p.Fiber b)) :
    ∃ F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{z, w},
      (∀ b : C, LocallySmall.{r} (F.obj ⟨Opposite.op b⟩)) ∧
      ∃ e : F.CoGrothendieck ≌ E, e.functor ⋙ p = Pseudofunctor.CoGrothendieck.forget F := by
  let c := Stacks.CategoryTheory.Functor.chosenPullbacks p
  let F := c.pseudofunctor
  let G := coGrothendieckToFibered c
  have lifts {X Y : F.CoGrothendieck} (f : X ⟶ Y) : p.IsHomLift f.base (G.map f) := by
    letI : p.IsHomLift (𝟙 X.base) (show X.fiber.val ⟶ (c.obj f.base Y.fiber).val from
        f.fiber.val) := f.fiber.property
    letI : p.IsHomLift f.base (c.map f.base Y.fiber) :=
      (c.isStronglyCartesian f.base Y.fiber).toIsHomLift
    exact @IsHomLift.comp_lift_id_left' _ _ _ _ p _ _ _ X.base f.fiber.val
      f.fiber.property _ _ f.base (c.map f.base Y.fiber)
      (c.isStronglyCartesian f.base Y.fiber).toIsHomLift
  letI gFaithful : G.Faithful := ⟨by
    intro X Y f g hfg
    letI := lifts f
    letI : p.IsHomLift g.base (G.map f) := hfg ▸ lifts g
    have hb : f.base = g.base := by
      rw [IsHomLift.fac p f.base (G.map f), IsHomLift.fac p g.base (G.map f)]
    rcases f with ⟨f₀, f₁⟩
    rcases g with ⟨g₀, g₁⟩
    dsimp only at hb
    subst g₀
    congr 1
    letI : p.IsHomLift (𝟙 X.base) f₁.val := f₁.property
    letI : p.IsHomLift (𝟙 X.base) g₁.val := g₁.property
    letI := c.isStronglyCartesian f₀ Y.fiber
    exact Subtype.ext (@IsCartesian.ext _ _ _ _ p _ _ _ _ f₀
      (c.map f₀ Y.fiber) inferInstance _ f₁.val g₁.val f₁.property g₁.property hfg)⟩
  letI gFull : G.Full := ⟨by
    intro X Y f
    let b := eqToHom X.fiber.property.symm ≫ p.map f ≫ eqToHom Y.fiber.property
    have liftB : p.IsHomLift b f := IsHomLift.of_fac p b f X.fiber.property Y.fiber.property rfl
    letI := c.isStronglyCartesian b Y.fiber
    let ff := @IsCartesian.map _ _ _ _ p _ _ _ _ b (c.map b Y.fiber) inferInstance _ f liftB
    letI : p.IsHomLift (𝟙 X.base) ff :=
      @IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ b (c.map b Y.fiber) inferInstance _ f liftB
    refine ⟨⟨b, Fiber.homMk p X.base ff⟩, ?_⟩
    exact @IsCartesian.fac _ _ _ _ p _ _ _ _ b (c.map b Y.fiber) inferInstance _ f liftB⟩
  letI gEssSurj : G.EssSurj := ⟨fun X => ⟨⟨p.obj X, (⟨X, rfl⟩ : p.Fiber (p.obj X))⟩, ⟨Iso.refl _⟩⟩⟩
  letI : G.IsEquivalence := ⟨gFaithful, gFull, gEssSurj⟩
  refine ⟨F, fun b => h b, G.asEquivalence, ?_⟩
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro X
    exact X.fiber.property
  case h_map =>
    intro X Y f
    letI := lifts f
    exact IsHomLift.fac' p f.base (G.map f)

end HodgeAtoms
