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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_base_change
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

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

/-- Transport of an étale chart through the comparison between the two base changes. -/
theorem productAtlasEtale {X B D : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom X B) (π : StackInGroupoids.Hom B D)
    (a : SmoothAtlas D.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (k : b.U ⟶ a.U) (ek : SchemeMap k ≫ a.map ≅ b.map ≫ π)
    (r : StackInGroupoids.Hom (schemeStack b.U) (twoFibreProductStack π a.map))
    (eB : r ≫ fstP π a.map ≅ b.map) (eD : r ≫ sndP π a.map ≅ SchemeMap k)
    (he : smoothAtlasLiftCell π a b k r eB eD = ek)
    (hr : ∀ w : Scheme.{0}ᵒᵖ, (r.app ⟨w⟩).toFunctor.IsEquivalence)
    (c : SmoothAtlas X.toSchPseudofunctor)
    (s : StackInGroupoids.Hom (schemeStack c.U) (twoFibreProductStack p b.map))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) s)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) s) :
    let R := fstP p b.map
    let S := sndP p b.map
    let θ : R ≫ (p ≫ π) ≅ (S ≫ SchemeMap k) ≫ a.map :=
      (α_ R p π).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm p b.map) π ≪≫
      (α_ S b.map π) ≪≫ Bicategory.whiskerLeftIso S ek.symm ≪≫ (α_ S (SchemeMap k) a.map).symm
    let L := twoFibreProductLift (p ≫ π) a.map R (S ≫ SchemeMap k) θ
    IsRepresentableWith (HoldsViaSome @Etale) (s ≫ L) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (s ≫ L) := by
  intro R S θ L
  have : ∀ W, (L.app W).toFunctor.IsEquivalence :=
    productAtlasBaseChange p π a b k ek r eB eD he hr
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L
  have hE : E.hom = L := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _
  have h₁ := (isRepresentableWith_vcomp_equivalence_hom_iff _ E s).mp ht
  have h₂ := (isRepresentableWith_vcomp_equivalence_hom_iff _ E s).mp hs
  rw [hE] at h₁ h₂
  exact ⟨h₁, h₂⟩

end HodgeAtoms.Stack
