module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_scheme
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_pullback_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso


import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- The cap relation is preserved by transport of its two classes along degree equalities. -/
theorem IsBivariantCap.transportDegrees {T T' : StackOver S₀}
    {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom T' T}
    {b : StackOver.Hom T' (schemeOverStack W)} {k l i j : ℤ}
    {x : rationalChowGroup T.X k} {x' : rationalChowGroup T'.X l}
    {y : rationalChowGroup T.X i} {y' : rationalChowGroup T'.X j}
    (h : IsBivariantCap g c a r b x x') (hi : k = i) (hj : l = j)
    (hy : HEq x y) (hy' : HEq x' y') : IsBivariantCap g c a r b y y' := by
  subst i j
  rwa [← eq_of_heq hy, ← eq_of_heq hy']

/-- For a proper map from a scheme to a stack, the first Chern operation on the
pushed class is the pushforward of the scheme first Chern cap of the induced line,
up to the indicated equality of degrees. -/
theorem bivariantChernRow {Z : Over S₀} [LocallyOfFiniteType Z.hom] {T : StackOver S₀}
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z)) (hT : IsSeparatedDMFiniteType T)
    (e : StackOver.Hom (schemeOverStack Z) T) (he : IsProperMorphismDMStacks hZ hT e)
    (N : Mod(T)) [Inv(T,N)] (B : StackFiniteLocallyFreeModule T.X)
    (hB : ∀ (x : T.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    (iso : stackFiniteLocallyFree_toEtale B ≅ N)
    (L : Z.left.Modules) [SheafOfModules.isInvertible Z.left L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.left.sheaf.obj
      Z.left.ringCatSheaf.property L]
    (eL : ((stackFiniteLocallyFree_pullback e.left B).pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L)
    (n m : ℤ) (hm : m = n + 1) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom m) :
    HEq (chowProperPushforward ℂ n hZ hT e he (schemeRationalChow Z n
      ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom L).toIntLinearMap.baseChange ℚ
        (cast (congrArg (fun d => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom d) hm) z))))
      (firstChernChowOperation T hT N m
        (chowProperPushforward ℂ m hZ hT e he (schemeRationalChow Z m z))) := by
  subst m
  have hr := stackFiniteLocallyFree_pullback_rank e.left B 1 hB
  have hi := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hZ.1 _ 1 hr)
  have hi' := isInvertible_rationalSectionPullbackTarget e.left hZ.1 hT.1 N inferInstance
  have hs := schemeRationalChow_firstChernChowOperation hZ n _ hr L eL (schemeRationalChow Z (n + 1) z)
  rw [LinearEquiv.symm_apply_apply, @firstChernChowOperation_pullback_toEtale ℂ _ _ _ hZ hT e B hi N _ iso hi'] at hs
  rw [cast_eq, ← hs, chowProperPushforward_reindex, firstChernChowOperation_chowProperPushforward]
  exact rationalChowReindex_heq _ _

end HodgeAtoms.Stack
