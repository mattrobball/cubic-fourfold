module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicGeometry.Pullbacks

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped MonObj

@[expose] public section

namespace HodgeAtoms

universe u

/-- For a monoid object `G` in schemes over `S` acting on `X` by `a`, the
fixed-point subfunctor of the functor of points of `X` consists at `T` of the
morphisms `f : T ⟶ X` with `a ∘ (id_G ×_S f) = f ∘ pr_T`, where `pr_T` is the
second projection of `G ×_S T`. Restriction along `u : T' ⟶ T` sends `f` to
`u ≫ f`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor"]
noncomputable def fixedPointFunctor {S : Scheme.{u}} (G : Over S) [MonObj G]
    (X : Over S) [ModObj G X] :
    Subfunctor (yoneda.obj X) where
  obj := fun T => { f | MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := X) =
    snd G T.unop ≫ f }
  map := by
    intro T T' u f hf
    change MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := X) =
      snd G T.unop ≫ f at hf
    change MonoidalCategory.whiskerLeft G (u.unop ≫ f) ≫ ModObj.smul (M := G) (X := X) =
      snd G T'.unop ≫ (u.unop ≫ f)
    calc
      MonoidalCategory.whiskerLeft G (u.unop ≫ f) ≫ ModObj.smul (M := G) (X := X) =
          MonoidalCategory.whiskerLeft G u.unop ≫
            (MonoidalCategory.whiskerLeft G f ≫ ModObj.smul (M := G) (X := X)) := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = MonoidalCategory.whiskerLeft G u.unop ≫ (snd G T.unop ≫ f) := by
            rw [hf]
      _ = (snd G T'.unop ≫ u.unop) ≫ f := by
            rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      _ = snd G T'.unop ≫ (u.unop ≫ f) := by rw [Category.assoc]

end HodgeAtoms
