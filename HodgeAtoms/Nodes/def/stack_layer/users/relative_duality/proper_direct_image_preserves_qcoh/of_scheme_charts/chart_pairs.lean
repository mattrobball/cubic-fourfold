module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
  (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)

/-- A lift through a map of target charts is determined by its space map. -/
@[blueprint "stack_direct_image_chart_pairs"]
theorem sectionPair_uniqueLift
    {V V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (k : V' ⟶ V)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : (sectionPairPresheaf f V hS hX).obj (op Z))
    (a : Z.V ⟶ V'.V) (ha : a ≫ k.φ = p.1) :
    ∃! q : (sectionPairPresheaf f V' hS hX).obj (op Z),
      q.1 = a ∧ ((sectionPairFunctor f hS hX).map k).hom.app (op Z) q = p := by
  obtain ⟨b, η⟩ := p
  change a ≫ k.φ = b at ha
  subst b
  let m := HodgeAtoms.Stack.ofPresheafHom a.hom
  let n := HodgeAtoms.Stack.ofPresheafHom k.φ.hom
  let c : HodgeAtoms.Stack.ofPresheafHom (a.hom ≫ k.φ.hom) ≅ m ≫ n :=
    Pseudofunctor.ofPresheafMapComp a.hom k.φ.hom
  let v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor := V.v
  let e := Bicategory.whiskerLeftIso m k.iso ≪≫
    (Bicategory.associator m n v).symm ≪≫
    Bicategory.whiskerRightIso c.symm v
  have hl : ((sectionPairFunctor f hS hX).map k).hom.app (op Z) ⟨a, e ≪≫ η⟩ = ⟨_, η⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext T x
    change (k.α T.as (a.hom.app T.as x.down.as)).inv ≫
      ((e ≪≫ η).hom.as.app T).toNatTrans.app x =
        (η.hom.as.app T).toNatTrans.app x
    have he : (e.hom.as.app T).toNatTrans.app x =
        (k.α T.as (a.hom.app T.as x.down.as)).hom := by
      dsimp only [e, Iso.trans_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
        Cat.associator_inv_app, Cat.whiskerRight_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
      exact (congrArg (fun z => z.toNatTrans.app (ULift.up (Discrete.mk
        (a.hom.app T.as x.down.as)))) (Pseudofunctor.StrongTrans.isoApp_hom k.iso T)).symm
    erw [Cat.Hom₂.comp_app, he, Iso.inv_hom_id_assoc]
  refine ⟨⟨a, e ≪≫ η⟩, ⟨rfl, hl⟩, ?_⟩
  · rintro ⟨c, δ⟩ ⟨hc, heq⟩
    change c = a at hc
    subst c
    have hd := eq_of_heq (Sigma.mk.inj (heq.trans hl.symm)).2
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext T x
    apply (cancel_epi (k.α T.as (a.hom.app T.as x.down.as)).inv).mp
    exact congrArg (fun z => (z.hom.as.app T).toNatTrans.app x) hd

end HodgeAtoms.Stack
