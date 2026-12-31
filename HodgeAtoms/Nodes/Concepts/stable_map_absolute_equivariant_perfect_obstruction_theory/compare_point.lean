module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Limits
namespace HodgeAtoms.Stack

/-- In a categorical pullback, transport the left leg by a strictly invariant
representative. If its map of comparison arrows and the gluing to the right
leg are unchanged, the acted point is isomorphic to the new compared point. -/
theorem postcompComparedPullbackPoint
    {M C B : Type*} [Category* M] [Category* C] [Category* B]
    {P R : M ⥤ B} {Q : C ⥤ B} (ψ : P ≅ R)
    (x y z : CategoricalPullback P Q)
    {u u' : M} {w : C} {b : B}
    (l : x.fst ≅ u) (l' : y.fst ≅ u') (r : x.snd ≅ w) (r' : y.snd ≅ w)
    (i : Q.obj w ≅ b) (v : R.obj u ⟶ b) (v' : R.obj u' ⟶ b)
    (hx : x.iso.hom ≫ Q.map r.hom ≫ i.hom = P.map l.hom ≫ ψ.hom.app u ≫ v)
    (hy : y.iso.hom ≫ Q.map r'.hom ≫ i.hom = P.map l'.hom ≫ ψ.hom.app u' ≫ v')
    (t : M) (ht : z.fst = t) (hs : z.snd = x.snd)
    (a : t ≅ u') (h : R.obj t = R.obj x.fst) (hu : R.obj u' = R.obj u)
    (ha : HEq (R.map a.hom) (R.map l.hom)) (hv : HEq v' v)
    (hz : HEq z.iso.hom (ψ.hom.app t ≫ eqToHom h ≫ ψ.inv.app x.fst ≫ x.iso.hom)) :
    Nonempty (z ≅ y) := by
  subst t
  have e := (conj_eqToHom_iff_heq _ _ h hu).mpr ha
  have f := (conj_eqToHom_iff_heq _ _ hu rfl).mpr hv
  have g := (conj_eqToHom_iff_heq' _ _ rfl (congrArg Q.obj hs.symm)).mpr hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at f g
  refine ⟨CategoricalPullback.mkIso (a ≪≫ l'.symm) (eqToIso hs ≪≫ r ≪≫ r'.symm) ?_⟩
  apply (cancel_mono (Q.map r'.hom ≫ i.hom)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
    Category.assoc, hy]
  rw [← P.map_comp_assoc l'.inv l'.hom, ← Q.map_comp_assoc r'.inv r'.hom,
    l'.inv_hom_id, r'.inv_hom_id, P.map_id, Q.map_id, Category.id_comp, Category.id_comp]
  rw [g]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hx]
  rw [ψ.hom.naturality_assoc, ψ.hom.naturality_assoc, Iso.inv_hom_id_app_assoc, e, f]
  simp

end HodgeAtoms.Stack
