module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.product_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Lift a square to a product base so the comparison cube commutes
on the projection face. The group coordinate is prescribed separately. -/
theorem projectionCubeCell
    {S : Scheme.{u}} {G M N B C D U V : SchPseudofunctor.{u}}
    (a : G ⟶ (schemeStack S).toSchPseudofunctor)
    (b : B ⟶ (schemeStack S).toSchPseudofunctor)
    (p : M ⟶ B) (q : C ⟶ B)
    (p' : N ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} a b)
    (q' : D ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} a b)
    (π : U ⟶ M) (ρ : U ⟶ C) (π' : V ⟶ N) (ρ' : V ⟶ D)
    (e : π ≫ p ≅ ρ ≫ q)
    (τ : N ⟶ M) (k : D ⟶ C) (θ : V ⟶ U)
    (c : τ ≫ p ≅ p' ≫ snd.{u + 1, u, u, u + 1} a b) (w : k ≫ q ≅ q' ≫ snd.{u + 1, u, u, u + 1} a b)
    (s : θ ≫ π ≅ π' ≫ τ) (v : θ ≫ ρ ≅ ρ' ≫ k)
    (g : (π' ≫ p') ≫ fst.{u + 1, u, u, u + 1} a b ≅ (ρ' ≫ q') ≫ fst.{u + 1, u, u, u + 1} a b) :
    ∃ e' : π' ≫ p' ≅ ρ' ≫ q', ∀ T x,
      (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫
        (c.hom.as.app T).toNatTrans.app ((π'.app T).toFunctor.obj x) ≫
        ((snd.{u + 1, u, u, u + 1} a b).app T).toFunctor.map ((e'.hom.as.app T).toNatTrans.app x) =
      (e.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
        (q.app T).toFunctor.map ((v.hom.as.app T).toNatTrans.app x) ≫
        (w.hom.as.app T).toNatTrans.app ((ρ'.app T).toFunctor.obj x) := by
  let l : θ ≫ π ≫ p ≅ (π' ≫ p') ≫ snd.{u + 1, u, u, u + 1} a b :=
    (Bicategory.associator θ π p).symm ≪≫ Bicategory.whiskerRightIso s p ≪≫
      Bicategory.associator π' τ p ≪≫ Bicategory.whiskerLeftIso π' c ≪≫
      (Bicategory.associator π' p' (snd.{u + 1, u, u, u + 1} a b)).symm
  let r : θ ≫ π ≫ p ≅ (ρ' ≫ q') ≫ snd.{u + 1, u, u, u + 1} a b :=
    Bicategory.whiskerLeftIso θ e ≪≫ (Bicategory.associator θ ρ q).symm ≪≫
      Bicategory.whiskerRightIso v q ≪≫ Bicategory.associator ρ' k q ≪≫
      Bicategory.whiskerLeftIso ρ' w ≪≫ (Bicategory.associator ρ' q' (snd.{u + 1, u, u, u + 1} a b)).symm
  obtain ⟨e', he⟩ := schemeProductLiftCell a b g (l.symm ≪≫ r)
  have H : l ≪≫ Bicategory.whiskerRightIso e' (snd.{u + 1, u, u, u + 1} a b) = r := by
    rw [he, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  refine ⟨e', ?_⟩
  intro T x
  have hx := congrArg (fun z => (z.hom.as.app T).toNatTrans.app x) H
  change (𝟙 _ ≫ (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫
      𝟙 _ ≫ (c.hom.as.app T).toNatTrans.app ((π'.app T).toFunctor.obj x) ≫ 𝟙 _) ≫
        ((snd.{u + 1, u, u, u + 1} a b).app T).toFunctor.map ((e'.hom.as.app T).toNatTrans.app x) =
      (e.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
        (q.app T).toFunctor.map ((v.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _ ≫
        (w.hom.as.app T).toNatTrans.app ((ρ'.app T).toFunctor.obj x) ≫ 𝟙 _ at hx
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hx

end HodgeAtoms.Stack
