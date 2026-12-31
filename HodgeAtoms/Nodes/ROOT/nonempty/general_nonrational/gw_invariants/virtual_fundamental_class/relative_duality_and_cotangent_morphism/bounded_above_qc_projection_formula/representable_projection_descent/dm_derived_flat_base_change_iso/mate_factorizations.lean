module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.mate_equiv_app_is_iso_of_equivalences

public section

open CategoryTheory CategoryTheory.Functor

namespace HodgeAtoms.Stack

/-- Compare base-change mates by checking the two factorizations through a
common composite separately, before cancelling the comparison isomorphisms. -/
theorem mateEquiv_app_isIso_iff_of_factorizations
    {C D E F D' F' : Type*} [Category C] [Category D] [Category E] [Category F]
    [Category D'] [Category F']
    {G : C ⥤ E} {H : D ⥤ F} {H' : D' ⥤ F'}
    {L : C ⥤ D} {R : D ⥤ C} {M : E ⥤ F} {N : F ⥤ E}
    {L' : C ⥤ D'} {R' : D' ⥤ C} {M' : E ⥤ F'} {N' : F' ⥤ E}
    (P : D ⥤ D') (Q : F ⥤ F') [P.IsEquivalence] [Q.IsEquivalence]
    (a : L ⊣ R) (b : M ⊣ N) (a' : L' ⊣ R') (b' : M' ⊣ N')
    (i : L' ≅ L ⋙ P) (j : M ⋙ Q ≅ M') (k : H ⋙ Q ≅ P ⋙ H')
    {V : C ⥤ F} {V' : C ⥤ F'}
    (A : V ≅ G ⋙ M) (B : V ≅ L ⋙ H)
    (A' : V' ≅ G ⋙ M') (B' : V' ≅ L' ⋙ H')
    {U : C ⥤ F'} (z : U ≅ V ⋙ Q) (w : U ≅ V')
    (hA : ∀ x, z.hom.app x ≫ Q.map (A.hom.app x) ≫ j.hom.app (G.obj x) =
      w.hom.app x ≫ A'.hom.app x)
    (hB : ∀ x, z.hom.app x ≫ Q.map (B.hom.app x) ≫ k.hom.app (L.obj x) =
      w.hom.app x ≫ B'.hom.app x ≫ H'.map (i.hom.app x))
    (d : D) :
    IsIso ((mateEquiv a b (A.symm ≪≫ B).hom).app d) ↔
      IsIso ((mateEquiv a' b' (A'.symm ≪≫ B').hom).app (P.obj d)) := by
  refine mateEquiv_app_isIso_iff_of_equivalences (CategoryTheory.Equivalence.refl : C ≌ C) P.asEquivalence
    (CategoryTheory.Equivalence.refl : E ≌ E) Q.asEquivalence a b a' b'
    ((rightUnitor G) ≪≫ (leftUnitor G).symm) k
    (i.symm ≪≫ (leftUnitor L').symm) (j ≪≫ (leftUnitor M').symm)
    (A.symm ≪≫ B).hom (A'.symm ≪≫ B').hom ?_ d
  apply NatTrans.ext
  funext x
  simp only [NatTrans.comp_app, comp_obj, id_obj, whiskerLeft_app, whiskerRight_app,
    associator_hom_app, associator_inv_app, Iso.trans_hom, Iso.symm_hom,
    leftUnitor_inv_app, rightUnitor_hom_app, asEquivalence_functor,
    CategoryTheory.Equivalence.refl_functor, Category.comp_id, Category.id_comp, map_id, map_comp]
  apply (cancel_epi (Q.map (A.hom.app x))).mp
  apply (cancel_epi (z.hom.app x)).mp
  simp only [Category.assoc]
  rw [← Category.assoc (Q.map (A.hom.app x)) (Q.map (A.inv.app x)),
    ← Q.map_comp (A.hom.app x) (A.inv.app x), Iso.hom_inv_id_app,
    map_id, Category.id_comp, ← Category.assoc (Q.map (B.hom.app x)),
    ← Category.assoc, hB, Category.assoc, Category.assoc, ← H'.map_comp (i.hom.app x) (i.inv.app x),
    Iso.hom_inv_id_app, map_id]
  erw [Category.comp_id (B'.hom.app x),
    ← Category.assoc (Q.map (A.hom.app x)), ← Category.assoc, hA,
    Category.assoc, ← Category.assoc (A'.hom.app x), Iso.hom_inv_id_app, Category.id_comp]

end HodgeAtoms.Stack
