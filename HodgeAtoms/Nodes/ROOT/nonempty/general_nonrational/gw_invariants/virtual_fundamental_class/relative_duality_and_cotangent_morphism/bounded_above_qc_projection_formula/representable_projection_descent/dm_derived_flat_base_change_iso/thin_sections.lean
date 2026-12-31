module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.CategoryTheory.Sites.AbelianSectionsTransport

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

open Opposite

theorem thinSections_endomorphism {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} [J.Subcanonical] (W : C) [Subsingleton (W ⟶ W)]
    (e : ∀ X : Sheaf J (Type u), X.obj.obj (op W) → X.obj.obj (op W))
    (h : ∀ {X Y : Sheaf J (Type u)} (f : X ⟶ Y) (x : X.obj.obj (op W)),
      e Y (f.hom.app (op W) x) = f.hom.app (op W) (e X x))
    (X : Sheaf J (Type u)) (x : X.obj.obj (op W)) : e X x = x := by
  let Y : Sheaf J (Type u) :=
    ⟨uliftYoneda.{u}.obj W, (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_comp_uliftFunctor _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj W)))⟩
  let f : Y ⟶ X := ObjectProperty.homMk (CategoryTheory.uliftYonedaEquiv.{u}.symm x)
  let y : Y.obj.obj (op W) := ULift.up (𝟙 W)
  have hy : f.hom.app (op W) y = x := (CategoryTheory.uliftYonedaEquiv.{u}).apply_symm_apply x
  have he : e Y y = y := ULift.ext (Subsingleton.elim (α := W ⟶ W) _ _)
  simpa only [he, hy] using h f y

end HodgeAtoms.SchemeEtaleZariski
