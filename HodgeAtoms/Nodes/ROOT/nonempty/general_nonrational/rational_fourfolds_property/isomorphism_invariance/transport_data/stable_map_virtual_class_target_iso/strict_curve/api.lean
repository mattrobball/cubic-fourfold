module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public section

open CategoryTheory Limits Bicategory TauCeti.Stack TauCeti.Stack.twoFiberProduct
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Base change on the left by an equivalence, with the second projection
strictly preserved and the pasted square identified with the product square. -/
theorem twoFiberProduct_left_strict
    {M M' C B : SchPseudofunctor.{u}} (p : M ⟶ B) (q : C ⟶ B) (g : M' ⟶ M)
    (hg : ∀ T, (g.app T).toFunctor.IsEquivalence) :
    let π := fst.{u+1,u} p q
    let π' := fst.{u+1,u} (g ≫ p) q
    let ρ := snd.{u+1,u} p q
    let ρ' := snd.{u+1,u} (g ≫ p) q
    ∃ (c : twoFiberProduct.{u+1,u} (g ≫ p) q ⟶ twoFiberProduct.{u+1,u} p q)
      (d : c ≫ π ≅ π' ≫ g),
      (∀ T, (c.app T).toFunctor.IsEquivalence) ∧ c ≫ ρ = ρ' ∧
      HEq ((associator π' g p).symm ≪≫ whiskerRightIso d.symm p ≪≫
        associator c π p ≪≫ whiskerLeftIso c (twoFibreProductComm.{u,u+1} p q) ≪≫
        (associator c ρ q).symm) (twoFibreProductComm.{u,u+1} (g ≫ p) q) := by
  intro π π' ρ ρ'
  let w := associator π' g p ≪≫ twoFibreProductComm.{u,u+1} (g ≫ p) q
  let c := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} p q (π' ≫ g) ρ' w
  let d := liftCompFst.{u+1,u} p q (π' ≫ g) ρ' w
  have hρ : c ≫ ρ = ρ' := twoFiberProductLift_snd p q (π' ≫ g) ρ' w
  have hv (T) (x : (twoFiberProduct.{u+1,u} (g ≫ p) q).obj T) :
      ((c.app T).toFunctor.obj x).iso.hom = x.iso.hom := by
    change 𝟙 _ ≫ x.iso.hom = x.iso.hom
    exact Category.id_comp _
  refine ⟨c, d, ?_, hρ, ?_⟩
  · intro T
    haveI := hg T
    let J := (g.app T).toFunctor
    let P := (p.app T).toFunctor
    let Q := (q.app T).toFunctor
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun {x y} {u v} h => ?_⟩
      exact CategoricalPullback.hom_ext
        (J.map_injective (congrArg (fun f => f.fst) h)) (congrArg (fun f => f.snd) h)
    · refine ⟨fun {x y} f => ?_⟩
      obtain ⟨u, hu⟩ := J.map_surjective (X := x.fst) (Y := y.fst) f.fst
      have h : P.map (J.map u) ≫ y.iso.hom = x.iso.hom ≫ Q.map f.snd := by
        rw [hu, ← hv T x, ← hv T y]
        exact f.w
      exact ⟨⟨u, f.snd, h⟩, CategoricalPullback.hom_ext hu rfl⟩
    · refine ⟨fun y => ?_⟩
      let a := J.objPreimage y.fst
      let i := J.objObjPreimageIso y.fst
      let x : (twoFiberProduct.{u+1,u} (g ≫ p) q).obj T :=
        ⟨a, y.snd, P.mapIso i ≪≫ y.iso⟩
      refine ⟨x, ⟨CategoricalPullback.mkIso i (Iso.refl y.snd) ?_⟩⟩
      rw [hv T x, Iso.refl_hom]
      exact ((congrArg (x.iso.hom ≫ ·) (Q.map_id y.snd)).trans (Category.comp_id _)).symm
  · refine modificationIso_heq rfl (congrArg (· ≫ q) hρ) _ _ ?_
    intro T x
    apply heq_of_eq
    change 𝟙 _ ≫ (p.app T).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
      ((c.app T).toFunctor.obj x).iso.hom ≫ 𝟙 _ = x.iso.hom
    rw [hv, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]

end HodgeAtoms.Stack
