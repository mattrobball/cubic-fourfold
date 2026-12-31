module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Localization.Predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.invert_pullback_triangle

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

theorem squareOfPullbackTriangles
    {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    (V : B ⥤ E) {L P Q : A ⥤ B} {N F G X Y : D ⥤ E}
    (p : L ≅ P) (q : L ≅ Q) (f : F ≅ X) (g : G ≅ Y)
    (ex : X = N) (ey : Y = N) (e : X = Y)
    (a : A) (d : D) (t : V.obj (L.obj a) ⟶ N.obj d)
    {U W : E} (i : V.obj (P.obj a) ⟶ U) (j : U ⟶ F.obj d)
    (k : V.obj (Q.obj a) ⟶ W) (l : W ⟶ G.obj d)
    (hp : V.map (p.inv.app a) ≫ t = i ≫ j ≫ f.hom.app d ≫ eqToHom (Functor.congr_obj ex d))
    (hq : V.map (q.inv.app a) ≫ t = k ≫ l ≫ g.hom.app d ≫ eqToHom (Functor.congr_obj ey d)) :
    V.map ((q.symm ≪≫ p).hom.app a) ≫ i ≫ j =
      k ≫ l ≫ (g.hom ≫ (f ≪≫ eqToIso e).inv).app d := by
  apply (cancel_mono (f.hom.app d ≫ eqToHom (Functor.congr_obj ex d))).mp
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.trans_inv, Iso.inv_hom_id_app_assoc, eqToIso.inv, CategoryTheory.eqToHom_app, eqToHom_trans]
  rw [← hp, ← hq]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end HodgeAtoms.SchemeEtaleZariski
