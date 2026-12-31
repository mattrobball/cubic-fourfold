module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_compared_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_compared_point

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- Compare points of a categorical pullback using the relabeling cells evaluated on
the slice. Both legs use the same comparison between relabeling and slice inclusion. -/
theorem relabelComparedPointOfSlice
    {M C B A : Type*} [Category* M] [Category* C] [Category* B] [Category* A]
    {P : M ⥤ B} {Q : C ⥤ B} (R : M ⥤ M) (S : C ⥤ C) (T : B ⥤ B)
    (E : R ⋙ P ≅ P ⋙ T) (D : S ⋙ Q ≅ Q ⋙ T)
    (J : A ⥤ B) (t : A ⥤ A) (v : J ⋙ T ≅ t ⋙ J)
    (x y : CategoricalPullback P Q)
    {X X' : M} {Y Y' : C} {a b a' b' : A}
    (l : x.fst ≅ X) (l' : y.fst ≅ X') (u : R.obj X ≅ X')
    (r : x.snd ≅ Y) (r' : y.snd ≅ Y') (w : S.obj Y ≅ Y')
    (p : P.obj X ≅ J.obj a) (p' : P.obj X' ≅ J.obj a')
    (q : Q.obj Y ≅ J.obj b) (q' : Q.obj Y' ≅ J.obj b')
    (m : a ≅ b) (m' : a' ≅ b') (e : a' ≅ t.obj a) (d : b' ≅ t.obj b)
    (hx : x.iso.hom ≫ Q.map r.hom ≫ q.hom = P.map l.hom ≫ p.hom ≫ J.map m.hom)
    (hy : y.iso.hom ≫ Q.map r'.hom ≫ q'.hom = P.map l'.hom ≫ p'.hom ≫ J.map m'.hom)
    (hl : E.hom.app X = P.map u.hom ≫ p'.hom ≫ J.map e.hom ≫ v.inv.app a ≫ T.map p.inv)
    (hr : D.hom.app Y = Q.map w.hom ≫ q'.hom ≫ J.map d.hom ≫ v.inv.app b ≫ T.map q.inv)
    (hm : m'.hom ≫ d.hom = e.hom ≫ t.map m.hom) :
    let z : CategoricalPullback P Q :=
      ⟨R.obj x.fst, S.obj x.snd, E.app x.fst ≪≫ T.mapIso x.iso ≪≫ (D.app x.snd).symm⟩
    Nonempty (z ≅ y) := by
  intro z
  let i := v.app a ≪≫ (J.mapIso e).symm
  let j := v.app b ≪≫ (J.mapIso d).symm
  obtain ⟨L, hL⟩ := relabelComparedLeg P R T E l l' u p p' i (by
    simpa only [i, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.app_inv,
      Category.assoc] using hl)
  obtain ⟨H, hH⟩ := relabelComparedLeg Q S T D r r' w q q' j (by
    simpa only [j, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.app_inv,
      Category.assoc] using hr)
  refine relabelComparedPullbackPoint T x z y (P.mapIso l ≪≫ p) (Q.mapIso r ≪≫ q)
    (J.mapIso m) (P.mapIso l' ≪≫ p') (Q.mapIso r' ≪≫ q') (J.mapIso m') ?_ ?_
    (E.app x.fst) (D.app x.snd) ?_ i j ?_ L H hL hH
  · simpa only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using hx
  · simpa only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using hy
  · simp only [z, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · have hv : T.map (J.map m.hom) ≫ v.hom.app b = v.hom.app a ≫ J.map (t.map m.hom) :=
      v.hom.naturality m.hom
    apply (cancel_mono (J.map d.hom)).mp
    simp only [i, j, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc, ← J.map_comp, hm, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Functor.map_id]
    exact hv.symm.trans (congrArg (T.map (J.map m.hom) ≫ ·) (Category.comp_id (v.hom.app b)).symm)

end HodgeAtoms.Stack
