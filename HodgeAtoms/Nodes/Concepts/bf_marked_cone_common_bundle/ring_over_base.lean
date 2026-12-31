module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.tests_reindex
import Mathlib.CategoryTheory.Opposites
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack

variable {A C D E H : Type*} [Category* A] [Category* C] [Category* D] [Category* E] [Category* H]

set_option backward.isDefEq.respectTransparency false in
/-- A comparison normalized over the equivalent test category is induced
by the comparison of bases on all objects. -/
theorem markedRingOverBase (u : A ⥤ C) [u.IsEquivalence] (v : A ⥤ D)
    (B : C ⥤ E) (T : D ⥤ E) (R : C ⥤ D) (j : u ⋙ R ≅ v) (p : v ⋙ T ≅ u ⋙ B)
    (G : Eᵒᵖ ⥤ H) (P : Cᵒᵖ ⥤ H) (Q : Dᵒᵖ ⥤ H)
    (hc : P = B.op ⋙ G) (hd : Q = T.op ⋙ G) (a : R.op ⋙ Q ≅ P)
    (ha : ∀ y, ∃ h : Q.obj (op (v.obj y)) = P.obj (op (u.obj y)),
      Q.map (j.hom.app y).op ≫ a.hom.app (op (u.obj y)) = eqToHom h)
    (hp : ∀ y, ∃ h : T.obj (v.obj y) = B.obj (u.obj y), p.hom.app y = eqToHom h) :
    ∃ c : R ⋙ T ≅ B, (∀ y, c.hom.app (u.obj y) = T.map (j.hom.app y) ≫ p.hom.app y) ∧
      ∀ x, a.inv.app (op x) ≫ eqToHom (CategoryTheory.Functor.congr_obj hd (op (R.obj x))) =
        eqToHom (CategoryTheory.Functor.congr_obj hc (op x)) ≫ G.map (c.hom.app x).op := by
  subst P Q
  obtain ⟨c, h⟩ := markedBaseComparison u v B T R j p
  refine ⟨c, h, ?_⟩
  let t : B.op ⋙ G ⟶ (R ⋙ T).op ⋙ G := CategoryTheory.Functor.whiskerRight (NatTrans.op c.hom) G
  have he : a.inv = t := by
    apply ((CategoryTheory.Functor.whiskeringLeft _ _ H).obj u.op).map_injective
    ext y : 2
    let z := y.unop
    change a.inv.app (op (u.obj z)) = G.map (c.hom.app (u.obj z)).op
    obtain ⟨k, hk⟩ := hp z
    obtain ⟨q, hq⟩ := ha z
    rw [h, hk, op_comp, CategoryTheory.Functor.map_comp, eqToHom_op, eqToHom_map]
    rw [← cancel_epi (eqToHom q), ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← hq, Category.assoc, a.hom_inv_id_app]
    exact Category.comp_id ((T.op ⋙ G).map (j.hom.app z).op)
  intro x
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, he]
  rfl

end HodgeAtoms.Stack
