module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms.Stack.StacksBridge

universe u v w

/-- Transporting three morphisms along endpoint label equalities: if the composite aligned
morphism is the composite of the two factor aligned morphisms (transported along the
aligned-label equalities), then the composite transported morphism is the composite of the two
factor transported morphisms, transported along the equalities formed by trans and symm. -/
@[blueprint "eqToHom_transport_comp_three"]
theorem eqToHom_transport_comp_three {A : Type u} {C : Type v} [Category.{w, v} C] (F : A → C)
    {lc rc ly ry lx rx ac bc ay bm ax bx : A}
    (eLc : lc = ac) (eRc : rc = bc) (eLy : ly = ay) (eRy : ry = bm) (eLx : lx = ax)
    (eRx : rx = bx) (hac : ac = ay) (hby : bm = ax) (hbc : bc = bx)
    {kc : F ac ⟶ F bc} {ky : F ay ⟶ F bm} {kx : F ax ⟶ F bx}
    {φc : F lc ⟶ F rc} {φy : F ly ⟶ F ry} {φx : F lx ⟶ F rx}
    (hc : φc = eqToHom (congrArg F eLc) ≫ kc ≫ eqToHom (congrArg F eRc.symm))
    (hy : φy = eqToHom (congrArg F eLy) ≫ ky ≫ eqToHom (congrArg F eRy.symm))
    (hx : φx = eqToHom (congrArg F eLx) ≫ kx ≫ eqToHom (congrArg F eRx.symm))
    (hk : kc = eqToHom (congrArg F hac) ≫ ky ≫ eqToHom (congrArg F hby) ≫ kx ≫
      eqToHom (congrArg F hbc.symm)) :
    ∃ (e1 : lc = ly) (e3 : ry = lx) (e2 : rc = rx),
      φc = eqToHom (congrArg F e1) ≫ φy ≫ eqToHom (congrArg F e3) ≫ φx ≫
        eqToHom (congrArg F e2.symm) := by
  refine ⟨eLc.trans (hac.trans eLy.symm), eRy.trans (hby.trans eLx.symm),
    eRc.trans (hbc.trans eRx.symm), ?_⟩
  cases eLc
  cases eLy
  cases hac
  cases eRy
  cases eLx
  cases hby
  cases eRc
  cases eRx
  cases hbc
  simp [hc, hy, hx, hk]

end HodgeAtoms.Stack.StacksBridge
