module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.adjoint_triangle_pasting

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

/-- A component of `eqToHom` between functors is the object-level cast. -/
theorem eqToHom_functor_app_object {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F = G) (X : C) :
    (eqToHom e).app X = eqToHom (congrArg (fun H : C ⥤ D => H.obj X) e) := by
  cases e
  rfl

/-- Adjoint triangle pasting with object-level casts for a comparison given by an equality. -/
theorem adjointTrianglePasting_eqToHom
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
    (d : T ⟶ S ⋙ R) (e : T' = S' ⋙ R')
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
      r'.unit.app (U.obj x) ≫
        eqToHom (congrArg (fun F : A' ⥤ C' => F.obj (N'.obj (U.obj x))) e))
    (hz : r.unit.app x ≫ T.map z ≫ d.app (M.obj (L.obj x)) =
      b.unit.app x ≫ R.map (a.unit.app (L.obj x)))
    (hq : ∀ y, qr.app y ≫
      eqToHom (congrArg (fun F : A' ⥤ C' => F.obj (W.obj y)) e) =
      U.map (d.app y) ≫ qb.app (S.obj y) ≫ R'.map (qa.app y)) :
    t ≫ pr ≫ W.map z = M'.map pb ≫ pa := by
  refine adjointTrianglePasting U V W b a r b' a' r' qb qa qr d (eqToHom e)
    x t z pb pa pr hb ha hr ?_ hz ?_
  · rw [eqToHom_functor_app_object]
    exact ht
  · intro y
    rw [eqToHom_functor_app_object]
    exact hq y

end HodgeAtoms.SchemeEtaleZariski
