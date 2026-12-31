module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift

public section

open AlgebraicGeometry CategoryTheory Opposite Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₀ u₀

variable {C : Type u₀} [Category.{v₀} C]

/-- The component of a lifted transformation sends `v` to the pair consisting of the
image of `v` under `p` and the section value at `v`. -/
theorem totalStackPresheafLift_app_obj {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) (v : (Y.obj b : Type _)) :
    ((totalStackPresheafLift p F s hs).app b).toFunctor.obj v =
      ⟨(p.app b).toFunctor.obj v, ULift.up.{u + 1, u} (Discrete.mk (s ⟨b.as.unop, v⟩))⟩ := by
  rfl

/-- The base object of a lifted point is the image under `p`. -/
theorem totalStackPresheafLift_app_obj_base {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) (v : (Y.obj b : Type _)) :
    (((totalStackPresheafLift p F s hs).app b).toFunctor.obj v).base =
      (p.app b).toFunctor.obj v := by
  rfl

/-- The section value of a lifted point is the given section at that point. -/
theorem totalStackPresheafLift_app_obj_fiber_down {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) (v : (Y.obj b : Type _)) :
    (((totalStackPresheafLift p F s hs).app b).toFunctor.obj v).fiber.down.as =
      s ⟨b.as.unop, v⟩ := by
  rfl

/-- The base object of a lifted point, read through the oplax components. -/
theorem totalStackPresheafLift_toOplax_app_obj_base {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) (v : (Y.obj b : Type _)) :
    ((((Pseudofunctor.StrongTrans.toOplax
      (totalStackPresheafLift p F s hs)).toOplax.app b).toFunctor.obj v).base) =
      (p.app b).toFunctor.obj v := by
  rfl

/-- The section value of a lifted point, read through the oplax components. -/
theorem totalStackPresheafLift_toOplax_app_obj_fiber_down {Y X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    (p : Y ⟶ X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (s : ∀ y : Y.CoGrothendieck, F.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (hs : ∀ {y' y : Y.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((Pseudofunctor.CoGrothendieck.map p).map f).op (s y))
    (b : LocallyDiscrete Cᵒᵖ) (v : (Y.obj b : Type _)) :
    ((((Pseudofunctor.StrongTrans.toOplax
      (totalStackPresheafLift p F s hs)).toOplax.app b).toFunctor.obj v).fiber.down.as) =
      s ⟨b.as.unop, v⟩ := by
  rfl

end HodgeAtoms.Stack
