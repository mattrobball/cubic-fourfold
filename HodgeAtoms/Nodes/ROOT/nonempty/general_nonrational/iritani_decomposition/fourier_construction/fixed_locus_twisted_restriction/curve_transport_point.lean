module
public import Mathlib.CategoryTheory.EqToHom
public section
open CategoryTheory
namespace HodgeAtoms

/-- Transport the structure morphism of a pullback object through the
coordinate equalities and a strict model of the left leg. -/
theorem bigJFixed_curve_transport_point {X C B : Type*} [Category* X] [Category* C] [Category* B]
    (g p : X ⥤ B) (q : C ⥤ B) (u : ∀ x, g.obj x ⟶ p.obj x) (v : ∀ x, p.obj x ⟶ g.obj x)
    {x y z w : X} {a b : C} (h : x = y) (k : z = w) (l : a = b)
    (m : p.obj y = p.obj z) (n : p.obj y = p.obj w)
    (s : g.obj x ⟶ q.obj a) (t : g.obj w ⟶ q.obj b)
    (hs : eqToHom (congrArg g.obj h.symm) ≫ s ≫ eqToHom (congrArg q.obj l) =
      u y ≫ eqToHom n ≫ v w ≫ t)
    (α : x ⟶ y) (β : z ⟶ w) (γ : a ⟶ b) (δ : g.obj y ⟶ g.obj z)
    (ha : α = eqToHom h) (hb : β = eqToHom k) (hd : γ = eqToHom l)
    (hc : δ = u y ≫ eqToHom m ≫ v z) :
    g.map α ≫ δ ≫ g.map β ≫ t = s ≫ q.map γ := by
  subst y w b α β γ δ
  simpa using hs.symm

end HodgeAtoms
