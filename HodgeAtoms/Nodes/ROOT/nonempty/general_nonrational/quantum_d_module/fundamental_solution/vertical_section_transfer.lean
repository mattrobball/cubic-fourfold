module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory

namespace HodgeAtoms.Stack

/-- Transport a comparison of iterated pullbacks through the equalities
identifying the four modules on the two sections. -/
theorem schemeSection_transfer {I J C D : Type*}
    [Category* I] [Category* J] [Category* C] [Category* D]
    (F : I ⥤ J) (G : J ⥤ D) (E : I ⥤ C) (H : C ⥤ D)
    (e : E ⋙ H ⟶ F ⋙ G)
    {x x' : C} {y y' : D} {m m' : I} {n n' : J}
    (hx : x = x') (hy : y = y') (hm : m = m') (hn : n = n')
    {a₀ : D} {b₀ : J} (a : H.obj x' ⟶ a₀) (b : a₀ ⟶ y')
    (c : F.obj m' ⟶ b₀) (d : b₀ ⟶ n') (u : x' ⟶ E.obj m') (v : y' ⟶ G.obj n')
    (h : a ≫ b ≫ v = H.map u ≫ e.app m' ≫ G.map c ≫ G.map d) :
    (eqToHom (congrArg H.obj hx) ≫ a ≫ b ≫ eqToHom hy.symm) ≫
      eqToHom hy ≫ v ≫ G.map (eqToHom hn.symm) =
    H.map (eqToHom hx ≫ u ≫ E.map (eqToHom hm.symm)) ≫ e.app m ≫
      G.map (F.map (eqToHom hm) ≫ c ≫ d ≫ eqToHom hn.symm) := by
  subst x y m n
  simpa only [Functor.map_comp, eqToHom_refl, CategoryTheory.Functor.map_id, Category.assoc,
    Category.id_comp, Category.comp_id] using h

end HodgeAtoms.Stack
