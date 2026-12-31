module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_paste
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

set_option backward.isDefEq.respectTransparency false

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "fstP" => TauCeti.Stack.twoFiberProduct.fst.{1,0}
set_option quotPrecheck false in
local notation "sndP" => TauCeti.Stack.twoFiberProduct.snd.{1,0}

/-- The comparison between the two base changes of the source stack is an
equivalence on every test scheme, with the pasted comparison isomorphism. -/
theorem productAtlasBaseChange {X B D : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom X B) (π : StackInGroupoids.Hom B D)
    (a : SmoothAtlas D.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (k : b.U ⟶ a.U) (ek : SchemeMap k ≫ a.map ≅ b.map ≫ π)
    (r : StackInGroupoids.Hom (schemeStack b.U) (twoFibreProductStack π a.map))
    (eB : r ≫ fstP π a.map ≅ b.map) (eD : r ≫ sndP π a.map ≅ SchemeMap k)
    (he : smoothAtlasLiftCell π a b k r eB eD = ek)
    (hr : ∀ w : Scheme.{0}ᵒᵖ, (r.app ⟨w⟩).toFunctor.IsEquivalence) :
    let R := fstP p b.map
    let S := sndP p b.map
    let θ : R ≫ (p ≫ π) ≅ (S ≫ SchemeMap k) ≫ a.map :=
      (α_ R p π).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm p b.map) π ≪≫
      (α_ S b.map π) ≪≫ Bicategory.whiskerLeftIso S ek.symm ≪≫ (α_ S (SchemeMap k) a.map).symm
    ∀ W : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((twoFibreProductLift (p ≫ π) a.map R (S ≫ SchemeMap k) θ).app W).toFunctor.IsEquivalence := by
  intro R S θ W
  rw [twoFibreProductLift_app_eq_squareComparison]
  let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ek W)
  have : (r.app W).toFunctor.IsEquivalence := hr W.as
  have heq := productAtlasEquivalence (π.app W).toFunctor (a.map.app W).toFunctor
    (b.map.app W).toFunctor ((SchemeMap k).app W).toFunctor e (r.app W).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eD W)) (by
      intro x
      unfold e
      rw [← he]
      simp only [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
      exact smoothAtlasLiftCell_inv_app π a b k r eB eD W x)
  refine productAtlasPaste (π.app W).toFunctor (a.map.app W).toFunctor
    (b.map.app W).toFunctor ((SchemeMap k).app W).toFunctor e (p.app W).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ W)) ?_
  intro x
  unfold e
  simp only [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
  change 𝟙 _ ≫ (π.app W).toFunctor.map
    (((TauCeti.Stack.twoFiberProduct.iso.{1,0} p b.map).hom.as.app W).toNatTrans.app x) ≫
      𝟙 _ ≫ (ek.inv.as.app W).toNatTrans.app x.snd ≫ 𝟙 _ = _
  erw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{1,0} p b.map W x]
  simp only [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
