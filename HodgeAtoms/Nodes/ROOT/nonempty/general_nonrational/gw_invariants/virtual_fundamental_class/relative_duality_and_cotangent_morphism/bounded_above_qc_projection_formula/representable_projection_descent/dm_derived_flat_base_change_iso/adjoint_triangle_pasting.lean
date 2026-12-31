module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

/-- Check a triangle of left adjoint comparisons on its right adjoints. -/
theorem adjointTrianglePasting
    {C B A C' B' A' : Type*} [Category* C] [Category* B] [Category* A]
    [Category* C'] [Category* B'] [Category* A']
    (U : C ⥤ C') (V : B ⥤ B') (W : A ⥤ A')
    {L : C ⥤ B} {M : B ⥤ A} {N : C ⥤ A}
    {R : B ⥤ C} {S : A ⥤ B} {T : A ⥤ C}
    {L' : C' ⥤ B'} {M' : B' ⥤ A'} {N' : C' ⥤ A'}
    {R' : B' ⥤ C'} {S' : A' ⥤ B'} {T' : A' ⥤ C'}
    (b : L ⊣ R) (a : M ⊣ S) (r : N ⊣ T)
    (b' : L' ⊣ R') (a' : M' ⊣ S') (r' : N' ⊣ T')
    (qb : R ⋙ U ⟶ V ⋙ R') (qa : S ⋙ V ⟶ W ⋙ S') (qr : T ⋙ U ⟶ W ⋙ T')
    (d : T ⟶ S ⋙ R) (n : T' ⟶ S' ⋙ R')
    (x : C)
    (t : M'.obj (L'.obj (U.obj x)) ⟶ N'.obj (U.obj x))
    (z : N.obj x ⟶ M.obj (L.obj x))
    (pb : L'.obj (U.obj x) ⟶ V.obj (L.obj x))
    (pa : M'.obj (V.obj (L.obj x)) ⟶ W.obj (M.obj (L.obj x)))
    (pr : N'.obj (U.obj x) ⟶ W.obj (N.obj x))
    (hb : b'.homEquiv _ _ pb = U.map (b.unit.app x) ≫ qb.app (L.obj x))
    (ha : a'.homEquiv _ _ pa = V.map (a.unit.app (L.obj x)) ≫ qa.app (M.obj (L.obj x)))
    (hr : r'.homEquiv _ _ pr = U.map (r.unit.app x) ≫ qr.app (N.obj x))
    (ht : b'.homEquiv _ _ (a'.homEquiv _ _ t) =
      r'.unit.app (U.obj x) ≫ n.app (N'.obj (U.obj x)))
    (hz : r.unit.app x ≫ T.map z ≫ d.app (M.obj (L.obj x)) =
      b.unit.app x ≫ R.map (a.unit.app (L.obj x)))
    (hq : ∀ y, qr.app y ≫ n.app (W.obj y) =
      U.map (d.app y) ≫ qb.app (S.obj y) ≫ R'.map (qa.app y)) :
    t ≫ pr ≫ W.map z = M'.map pb ≫ pa := by
  apply (a'.homEquiv _ _).injective
  apply (b'.homEquiv _ _).injective
  have hn (y y' : A') (f : y ⟶ y') :
      n.app y ≫ R'.map (S'.map f) = T'.map f ≫ n.app y' := (n.naturality f).symm
  have hqr : qr.app (N.obj x) ≫ T'.map (W.map z) =
      U.map (T.map z) ≫ qr.app (M.obj (L.obj x)) := (qr.naturality z).symm
  have hqb : qb.app (L.obj x) ≫ R'.map (V.map (a.unit.app (L.obj x))) =
      U.map (R.map (a.unit.app (L.obj x))) ≫ qb.app _ := (qb.naturality _).symm
  rw [a'.homEquiv_naturality_right, b'.homEquiv_naturality_right, ht,
    Category.assoc, hn, ← Category.assoc, ← r'.homEquiv_unit,
    r'.homEquiv_naturality_right, hr, Category.assoc, Category.assoc,
    ← Category.assoc (qr.app _), hqr, Category.assoc, hq,
    ← U.map_comp_assoc, ← U.map_comp_assoc, Category.assoc (r.unit.app x), hz,
    U.map_comp, Category.assoc, a'.homEquiv_naturality_left, ha,
    b'.homEquiv_naturality_right, hb, R'.map_comp, Category.assoc,
    ← Category.assoc (qb.app _), hqb, Category.assoc]
  rfl

end HodgeAtoms.SchemeEtaleZariski
