module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Limits Bicategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A strong transformation `k` into the 2-fibre product of `p` and `π` which is an
equivalence on every fibre is cartesian: setting `d` to be its second leg, there are a right
leg and a cell `e` making the cone equation hold, and the apex `K` with projections `gLeft`
and `d` and cell `e` forms a two-cartesian square. Variables only. -/
theorem fiberwiseEquiv_twoCartesianSquare
    {B : Type u} [Category.{v} B]
    {F G H K : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, max v w}}
    (hF : ∀ T : LocallyDiscrete Bᵒᵖ, IsGroupoid (F.obj T))
    (hG : ∀ T : LocallyDiscrete Bᵒᵖ, IsGroupoid (G.obj T))
    (hH : ∀ T : LocallyDiscrete Bᵒᵖ, IsGroupoid (H.obj T))
    (p : F ⟶ G) (π : H ⟶ G)
    (k : K ⟶ TauCeti.Stack.twoFiberProduct p π)
    (hk : ∀ T : LocallyDiscrete Bᵒᵖ, (k.app T).toFunctor.IsEquivalence)
    (gLeft : K ⟶ F)
    (l : k ≫ TauCeti.Stack.twoFiberProduct.fst p π ≅ gLeft) :
    ∃ (d : K ⟶ H) (rightLeg : k ≫ TauCeti.Stack.twoFiberProduct.snd p π ≅ d)
      (e : gLeft ≫ p ≅ d ≫ π),
      l.hom ▷ p ≫ e.hom =
        (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫
          k ◁ (twoFibreProductComm p π).hom ≫
          (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv ≫ rightLeg.hom ▷ π ∧
      ∃ square : TwoCartesianSquare p π,
        square.apex = K ∧ HEq square.fst gLeft ∧ HEq square.snd d ∧ HEq square.comm e := by
  let d : K ⟶ H := k ≫ TauCeti.Stack.twoFiberProduct.snd p π
  let e : gLeft ≫ p ≅ d ≫ π :=
    (l.symm ▷ᵢ p) ≪≫ (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p)
      ≪≫ (k ◁ᵢ (twoFibreProductComm p π))
      ≪≫ (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).symm
  have he : e.hom = (l.inv ▷ p) ≫ (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫
      k ◁ (twoFibreProductComm p π).hom ≫
      (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv := rfl
  refine ⟨d, Iso.refl _, e, ?_, ⟨({
      apex := K, fst := gLeft, snd := d, comm := e,
      isGroupoidValued_source := fun T => hF ⟨op T⟩,
      isGroupoidValued_target := fun T => hG ⟨op T⟩,
      isGroupoidValued_base := fun T => hH ⟨op T⟩,
      isEquivalence := ?_ } : TwoCartesianSquare p π), rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩
  · show l.hom ▷ p ≫ e.hom =
      (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫ k ◁ (twoFibreProductComm p π).hom ≫
        (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv ≫ (Iso.refl _).hom ▷ π
    rw [he]
    have hi : (l.hom ▷ p) ≫ (l.inv ▷ p) = 𝟙 _ := Bicategory.hom_inv_whiskerRight l p
    rw [show (Iso.refl d).hom = 𝟙 d from rfl, Bicategory.id_whiskerRight, Category.comp_id]
    simp only [← Category.assoc, hi, Category.id_comp]
  · intro b
    haveI := hk ⟨b⟩
    set e₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l ⟨b⟩)).symm with he₁
    have h2 : ∀ t, (((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (p.app ⟨b⟩).toFunctor (π.app ⟨b⟩).toFunctor (K.obj ⟨b⟩)).obj
          { fst := (gLeft.app ⟨b⟩).toFunctor
            snd := (d.app ⟨b⟩).toFunctor
            iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) }).obj t).iso.hom
        = (e.hom.as.app ⟨b⟩).toNatTrans.app t := fun t => by
      rw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom]
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)).hom.app t = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    refine Functor.isEquivalence_of_iso (F := (k.app ⟨b⟩).toFunctor)
      (G := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (p.app ⟨b⟩).toFunctor (π.app ⟨b⟩).toFunctor (K.obj ⟨b⟩)).obj
          { fst := (gLeft.app ⟨b⟩).toFunctor
            snd := (d.app ⟨b⟩).toFunctor
            iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) })
      ((NatIso.ofComponents
        (F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (p.app ⟨b⟩).toFunctor (π.app ⟨b⟩).toFunctor (K.obj ⟨b⟩)).obj
          { fst := (gLeft.app ⟨b⟩).toFunctor
            snd := (d.app ⟨b⟩).toFunctor
            iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) })
        (G := (k.app ⟨b⟩).toFunctor)
        (fun t => CategoricalPullback.mkIso (e₁.app t) (Iso.refl _) ?_)
        ?_).symm)
    · -- the coherence condition for the isomorphism of fibre objects
      have he1 : (e₁.app t).hom = (l.inv.as.app ⟨b⟩).toNatTrans.app t := by
        rw [he₁]
        simp only [Iso.app_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_inv]
      rw [he1, h2, he]
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        twoFibreProductComm, CategoryTheory.Cat.associator_hom,
        CategoryTheory.Cat.associator_inv]
      simp only [CategoryTheory.Cat.Hom₂.comp_app,
        CategoryTheory.Cat.whiskerRight_app, CategoryTheory.Cat.whiskerLeft_app,
        CategoryTheory.Cat.Hom₂.id_app, Iso.refl_hom,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      erw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
    · -- naturality of the components of the isomorphism
      intro x y f
      ext
      · exact (e₁.hom.naturality f)
      · simp only [
          CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
          CategoricalPullback.mkIso_hom_snd, CategoricalPullback.comp_snd, Iso.refl_hom,
          Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
        erw [Category.comp_id, Category.id_comp]
        rfl

end HodgeAtoms.Stack
