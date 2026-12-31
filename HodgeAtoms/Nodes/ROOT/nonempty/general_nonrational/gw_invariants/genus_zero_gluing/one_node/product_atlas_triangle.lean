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

public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_presentation_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_transitivity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api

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

/-- Cotangent transitivity with the prescribed cartesian lift of the base
atlas and an isomorphism on the source atlas. -/
theorem productAtlasTriangle {X B D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (p : StackInGroupoids.Hom X B) (π : StackInGroupoids.Hom B D)
    (a : SmoothAtlas D.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (k : b.U ⟶ a.U) (ek : SchemeMap k ≫ a.map ≅ b.map ≫ π)
    (r : StackInGroupoids.Hom (schemeStack b.U) (twoFibreProductStack π a.map))
    (eB : r ≫ fstP π a.map ≅ b.map) (eD : r ≫ sndP π a.map ≅ SchemeMap k)
    (he : smoothAtlasLiftCell π a b k r eB eD = ek)
    (hr : ∀ w : Scheme.{0}ᵒᵖ, (r.app ⟨w⟩).toFunctor.IsEquivalence)
    (hl : IsSmoothAtlasLift π a b k ek) :
    ∃ (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
      (T : StackCotangentTransitivityForComposite p π hX hB hD G F),
      G.base = b ∧ F.base = a ∧ HEq T.chartComparison.baseMap k ∧ IsIso T.chartComparison.sourceMap := by
  obtain ⟨G₀, hG₀⟩ : ∃ G : RelativeDmCotangentPresentation p, G.base = b :=
    ⟨RelativeDmCotangentPresentation.ofSmoothAtlas hX hB b,
      RelativeDmCotangentPresentation.ofSmoothAtlas_base hX hB b⟩
  obtain ⟨b', c, j, _, cov⟩ := G₀
  change b' = b at hG₀
  subst b'
  obtain ⟨s,u,v,_,ht,hs⟩ := cov
  let R := fstP p b.map
  let S := sndP p b.map
  let f : X.toSchPseudofunctor ⟶ D.toSchPseudofunctor := p.vcomp π
  let θ : R ≫ (p ≫ π) ≅ (S ≫ SchemeMap k) ≫ a.map :=
    (α_ R p π).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm p b.map) π ≪≫
    (α_ S b.map π) ≪≫ Bicategory.whiskerLeftIso S ek.symm ≪≫ (α_ S (SchemeMap k) a.map).symm
  have h := productAtlasEtale p π a b k ek r eB eD he hr c s ht hs
  have H := productAtlasMap p π a b k ek c j s u v ht hs
    (twoFibreProductLift f a.map R (S ≫ SchemeMap k) θ)
    (twoFibreProductLift_fstIso f a.map R (S ≫ SchemeMap k) θ)
    (twoFibreProductLift_sndIso f a.map R (S ≫ SchemeMap k) θ) h
    (twoFibreProductLift_comm f a.map R (S ≫ SchemeMap k) θ)
  clear h he hr eB eD r
  obtain ⟨G,F,P,hb,ha,hk,hek,hi⟩ := H
  subst b a
  obtain rfl : P.baseMap = k := eq_of_heq hk
  obtain rfl : P.baseComm = ek := eq_of_heq hek
  obtain ⟨T,hT⟩ := HodgeAtoms.bigJFixed_prescribed_transitivity hX hB hD G F P hl
  refine ⟨G,F,T,rfl,rfl,?_,?_⟩
  · rw [hT]
  · rw [hT]
    exact hi

end HodgeAtoms.Stack
