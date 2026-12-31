module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_mates_general

public section

open CategoryTheory CategoryTheory.Functor

namespace HodgeAtoms.Stack

/-- Transport the Beck–Chevalley condition at one object. Only the two
indicated components of the side mates need to be invertible. -/
theorem mateEquiv_app_isIso_iff_of_comparison_cube
    {C D E F C' D' E' F' : Type*}
    [Category C] [Category D] [Category E] [Category F]
    [Category C'] [Category D'] [Category E'] [Category F']
    {L : C ⥤ D} {R : D ⥤ C} {M : E ⥤ F} {N : F ⥤ E}
    {L' : C' ⥤ D'} {R' : D' ⥤ C'} {M' : E' ⥤ F'} {N' : F' ⥤ E'}
    {G : C ⥤ E} {H : D ⥤ F} {G' : C' ⥤ E'} {H' : D' ⥤ F'}
    {P : C ⥤ C'} {Q : D ⥤ D'} {U : E ⥤ E'} {V : F ⥤ F'}
    (a : L ⊣ R) (b : M ⊣ N) (a' : L' ⊣ R') (b' : M' ⊣ N')
    (i : G ⋙ U ≅ P ⋙ G') (j : H ⋙ V ≅ Q ⋙ H')
    (s : P ⋙ L' ⟶ L ⋙ Q) (t : U ⋙ M' ⟶ M ⋙ V)
    (α : G ⋙ M ⟶ L ⋙ H) (β : G' ⋙ M' ⟶ L' ⋙ H')
    (cube : ∀ x, M'.map (i.inv.app x) ≫ t.app (G.obj x) ≫ V.map (α.app x) =
      β.app (P.obj x) ≫ H'.map (s.app x) ≫ j.inv.app (L.obj x))
    (d : D) (hs : IsIso ((mateEquiv a a' s).app d))
    (ht : IsIso ((mateEquiv b b' t).app (H.obj d))) :
    IsIso (U.map ((mateEquiv a b α).app d)) ↔
      IsIso ((mateEquiv a' b' β).app (Q.obj d)) := by
  have left := mateEquiv_vpaste_app a b b' i.symm (Iso.refl (H ⋙ V)) α t d
  have right := mateEquiv_vpaste_app a a' b' (Iso.refl (P ⋙ G')) j s β d
  have h :
      (whiskerRight i.symm.hom M' ≫
        (whiskerLeft G t ≫ whiskerRight α V : (G ⋙ U) ⋙ M' ⟶ L ⋙ H ⋙ V) ≫
        whiskerLeft L (Iso.refl (H ⋙ V)).inv) =
      (whiskerRight (Iso.refl (P ⋙ G')).hom M' ≫
        (whiskerLeft P β ≫ whiskerRight s H' : (P ⋙ G') ⋙ M' ⟶ L ⋙ Q ⋙ H') ≫
        whiskerLeft L j.inv) := by
    ext x
    simpa only [Functor.comp_obj, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Iso.symm_hom,
      Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, map_id, Category.id_comp,
      Category.comp_id, Category.assoc] using cube x
  rw [h, right] at left
  have e := congrArg (fun f => IsIso f) left.symm
  rw [isIso_comp_left_iff, isIso_comp_right_iff (U.map ((mateEquiv a b α).app d)),
    isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff] at e
  exact Iff.of_eq e

end HodgeAtoms.Stack
