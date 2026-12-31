module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Transport a commutative square between two equal composites of functors
when the horizontal maps are given with heterogeneously equal targets. -/
theorem roofSquareHEq {A B E X Y : Type*}
    [Category* A] [Category* B] [Category* E] [Category* X] [Category* Y]
    (F : A ⥤ B) (R : B ⥤ E) (L : A ⥤ E) (h : L = F ⋙ R)
    (P T : X ⥤ E) (p : P = T) (x : Arrow X)
    (a d : Arrow A) (b c : Arrow B) (e : c = F.mapArrow.obj d)
    (ha : P.mapArrow.obj x = L.mapArrow.obj d)
    (hc : T.mapArrow.obj x = R.mapArrow.obj c)
    (z : b ⟶ F.mapArrow.obj a) (s : R.mapArrow.obj b ⟶ L.mapArrow.obj a)
    (hl : HEq (R.map z.left) s.left) (hr : HEq (R.map z.right) s.right)
    (D : Arrow E ⥤ Y)
    {α : D.obj (L.mapArrow.obj a) ⟶ D.obj (P.mapArrow.obj x)}
    {β : D.obj (R.mapArrow.obj b) ⟶ D.obj (T.mapArrow.obj x)}
    {α' : D.obj (L.mapArrow.obj a) ⟶ D.obj (L.mapArrow.obj d)}
    {β' : D.obj (R.mapArrow.obj b) ⟶ D.obj (R.mapArrow.obj c)}
    (hα : HEq α α') (hβ : HEq β β') :
    let k := eqToIso (congrArg Functor.mapArrow h)
    D.map (R.mapArrow.map z ≫ k.inv.app a) ≫ α' ≫
      D.map (k.hom.app d ≫ R.mapArrow.map (eqToIso e).inv) = β' →
    D.map s ≫ α ≫ D.map ((eqToIso (congrArg Functor.mapArrow p)).hom.app x) = β := by
  subst L T c
  have hs : s = R.mapArrow.map z :=
    Arrow.hom_ext _ _ (eq_of_heq hl).symm (eq_of_heq hr).symm
  subst s
  intro k he
  simp only [k, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp] at he ⊢
  erw [R.mapArrow.map_id (F.mapArrow.obj d), D.map_id (R.mapArrow.obj (F.mapArrow.obj d)),
    Category.comp_id, Category.comp_id] at he
  erw [D.map_id (P.mapArrow.obj x), Category.comp_id]
  suffices ∀ {u v w w' : Y} (hw : w = w') (f : u ⟶ v)
      (m : v ⟶ w) (n : v ⟶ w') (g : u ⟶ w) (g' : u ⟶ w'),
      HEq m n → HEq g g' → f ≫ n = g' → f ≫ m = g by
    exact this (congrArg D.obj ha) _ _ _ _ _ hα hβ he
  intro u v w w' hw f m n g g' hm hg he'
  subst w'
  rw [eq_of_heq hm, eq_of_heq hg, he']

end HodgeAtoms.Stack.CotangentLocal
