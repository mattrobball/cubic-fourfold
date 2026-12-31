module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Unfolding equation for `toBigFppfFunctor` on objects: the base is unchanged. -/
theorem toBigFppfFunctor_obj_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) (a : ToBigFppfObj B S hS 𝒳) :
    ((toBigFppfFunctor B S hS p).obj a).base = a.base := by
  rfl

/-- Unfolding equation for `toBigFppfFunctor` on objects: the fibre is mapped by `p.left`. -/
theorem toBigFppfFunctor_obj_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) (a : ToBigFppfObj B S hS 𝒳) :
    ((toBigFppfFunctor B S hS p).obj a).fiber ≍
      (p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber := by
  rfl

/-- Unfolding equation for `toBigFppfFunctor` on morphisms: the base is unchanged. -/
theorem toBigFppfFunctor_map_base
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) {a b : ToBigFppfObj B S hS 𝒳} (m : a ⟶ b) :
    ((toBigFppfFunctor B S hS p).map m).base =
      eqToHom (toBigFppfFunctor_obj_base B S hS p a) ≫ m.base ≫
        eqToHom (toBigFppfFunctor_obj_base B S hS p b).symm := by
  change m.base = 𝟙 _ ≫ m.base ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Unfolding equation for `toBigFppfFunctor` on morphisms: the fibre is mapped by `p.left`
followed by the naturality comparison of `p.left`. -/
theorem toBigFppfFunctor_map_fiber
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) {a b : ToBigFppfObj B S hS 𝒳} (m : a ⟶ b) :
    ((toBigFppfFunctor B S hS p).map m).fiber ≍
      (p.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber ≫
        (Cat.Hom.toNatIso (p.left.naturality m.base.left.hom.op.toLoc)).hom.app b.fiber := by
  rfl

/-- The induced functor sends an object to the same base and the image of its fibre. -/
theorem toBigFppfFunctor_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) (a : ToBigFppfObj B S hS 𝒳) :
    (toBigFppfFunctor B S hS p).obj a =
      ⟨⟨a.base, (p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber⟩,
        (p.str_app a.base.left.obj a.fiber).trans a.str_eq⟩ := by
  rfl

/-- The bicategorical map is obtained from the induced functor over the base. -/
theorem toCatFiberedInGroupoidsMap_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    toCatFiberedInGroupoidsMap B S hS p =
      toCatFiberedInGroupoids_mkHom B S hS (toBigFppfFunctor B S hS p)
        (toBigFppfFunctor_comp_proj B S hS p) := by
  rfl

/-- The induced functor, with its object and arrow actions in dependent constructor form. -/
theorem toBigFppfFunctor_def
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    toBigFppfFunctor B S hS p =
      { obj := fun a => ⟨⟨a.base, (p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber⟩,
          (p.str_app a.base.left.obj a.fiber).trans a.str_eq⟩
        map := fun {a b} f => ⟨f.base,
          (p.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
            (Cat.Hom.toNatIso (p.left.naturality f.base.left.hom.op.toLoc)).hom.app b.fiber⟩
        map_id := by intro a; exact (toBigFppfFunctor B S hS p).map_id a
        map_comp := by intro a b c f g; exact (toBigFppfFunctor B S hS p).map_comp f g } := by
  rfl

local notation:max "formula% " h:arg => (fun {a b : _} (_ : a = b) => b) h

/-- After identifying the bridge objects with their total categories, the bridge map is the
based functor given by its explicit action on objects and arrows. -/
theorem toCatFiberedInGroupoidsMap_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    HEq (toCatFiberedInGroupoidsMap B S hS p)
      (show (formula% (toCatFiberedInGroupoids_def B S hS 𝒳)) ⟶
          (formula% (toCatFiberedInGroupoids_def B S hS 𝒴)) from
        Bicategory.InducedBicategory.mkHom
          { toFunctor := formula% (toBigFppfFunctor_def B S hS p)
            w := by exact toBigFppfFunctor_comp_proj B S hS p }) := by
  exact HEq.rfl

/-- Unfolding equation: `toCatFiberedInGroupoidsToObj B S hS 𝒳` is heterogeneously equal to the
identity functor on `ToBigFppfObj B S hS 𝒳`. -/
theorem toCatFiberedInGroupoidsToObj_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S) :
    HEq (toCatFiberedInGroupoidsToObj B S hS 𝒳) (𝟭 (ToBigFppfObj B S hS 𝒳)) := by
  rfl

/-- The functor underlying the bridge map sends a total-category object to the bridge object
of the image of its underlying object under the induced functor. -/
theorem homFunctor_toCatFiberedInGroupoidsMap_obj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴)
    (x : (toCatFiberedInGroupoids B S hS 𝒳).val.obj) :
    (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (toCatFiberedInGroupoidsMap B S hS p)).obj x =
      toCatFiberedInGroupoidsObj B S hS ((toBigFppfFunctor B S hS p).obj
        ((toCatFiberedInGroupoidsToObj B S hS 𝒳).obj x)) := by
  rw [toCatFiberedInGroupoidsMap_eq]
  rfl

/-- The functor underlying the bridge map, followed by reading the total category back as
`ToBigFppfObj`, is the induced functor on total categories precomposed with that reading. -/
theorem homFunctor_toCatFiberedInGroupoidsMap_comp_toObj
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (toCatFiberedInGroupoidsMap B S hS p) ⋙
        toCatFiberedInGroupoidsToObj B S hS 𝒴 =
      toCatFiberedInGroupoidsToObj B S hS 𝒳 ⋙ toBigFppfFunctor B S hS p := by
  rw [toCatFiberedInGroupoidsMap_eq]
  rfl

end HodgeAtoms.Stack.StacksBridge
