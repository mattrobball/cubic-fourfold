module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Localization.Predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.invert_pullback_triangle

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

theorem localizePullbackTriangle
    {R A B C D E F : Type*} [Category* R] [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F]
    (Q : R ⥤ A) (W : MorphismProperty R) [Q.IsLocalization W]
    (U : A ⥤ D) (V : B ⥤ E) (T : C ⥤ F)
    {b : A ⥤ B} {a : B ⥤ C} {c : A ⥤ C}
    {b' : D ⥤ E} {a' : E ⥤ F} {c' r : D ⥤ F}
    (t : c ≅ b ⋙ a) (p : b' ⋙ a' ≅ r) (e : r = c')
    (i : U ⋙ b' ≅ b ⋙ V) (j : V ⋙ a' ≅ a ⋙ T) (k : U ⋙ c' ≅ c ⋙ T)
    (hf : ∀ x, p.hom.app (U.obj (Q.obj x)) ≫
        eqToHom (Functor.congr_obj e (U.obj (Q.obj x))) ≫
        k.hom.app (Q.obj x) ≫ T.map (t.hom.app (Q.obj x)) =
      a'.map (i.hom.app (Q.obj x)) ≫ j.hom.app (b.obj (Q.obj x)))
    (y : A) :
    T.map (t.inv.app y) ≫ k.inv.app y =
      j.inv.app (b.obj y) ≫ a'.map (i.inv.app y) ≫ p.hom.app (U.obj y) ≫
        eqToHom (Functor.congr_obj e (U.obj y)) := by
  let σ : U ⋙ b' ⋙ a' ⟶ (b ⋙ a) ⋙ T :=
    Functor.whiskerLeft U p.hom ≫ Functor.whiskerLeft U (eqToHom e) ≫
      k.hom ≫ Functor.whiskerRight t.hom T
  let τ : U ⋙ b' ⋙ a' ⟶ (b ⋙ a) ⋙ T :=
    Functor.whiskerRight i.hom a' ≫ Functor.whiskerLeft b j.hom
  have he : σ = τ := by
    refine Localization.natTrans_ext Q W fun x => ?_
    simp only [σ, τ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      CategoryTheory.eqToHom_app]
    exact hf x
  have h := congr_app he y
  simp only [σ, τ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    CategoryTheory.eqToHom_app] at h
  exact invertPullbackTriangle _ _ (k.app y) (T.mapIso (t.app y)) (a'.mapIso (i.app y))
    (j.app _) h

end HodgeAtoms.SchemeEtaleZariski
