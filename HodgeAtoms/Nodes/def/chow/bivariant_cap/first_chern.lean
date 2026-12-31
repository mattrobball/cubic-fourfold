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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_pullback_iso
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
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_row
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_rational
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernClassCommute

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

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- The cap with a bivariant class commutes with the first Chern class of a line bundle. -/
theorem IsBivariantCap.firstChern {T T' : StackOver S₀} (hT : IsSeparatedDMFiniteType T)
    (hT' : IsSeparatedDMFiniteType T') {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom T' T}
    {b : StackOver.Hom T' (schemeOverStack W)} {k l : ℤ} {x : rationalChowGroup T.X k} {x' : rationalChowGroup T'.X l}
    (_ : IsBivariantCap g c a r b x x') (N : Mod(T)) [Inv(T,N)] (N' : Mod(T')) [Inv(T',N')]
    (_ : Nonempty (rationalSectionPullbackTarget r.left hT'.1 hT.1 N ≅ N')) :
    IsBivariantCap g c a r b (firstChernChowOperation T hT N k x) (firstChernChowOperation T' hT' N' l x') := by
  rename_i hcap instN instN' hNN'
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [isBivariantCap_iff] at hcap
  dsimp only at hcap
  obtain ⟨X, u, hu, hdeg, e, e', hX1, hX2, hT0, hT'0, he, he', z, _hfe, _hfe', cell1, cell2,
    cell3, hxz, hx'z⟩ := hcap
  have := hu
  have : LocallyOfFiniteType (Over.mk (u ≫ P.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
  have : LocallyOfFiniteType (Over.mk (pullback.fst g.left u ≫ W.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left u ≫ W.hom))
  obtain ⟨BT, hBTraw, ⟨eBT⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hT.1 N 1
    (etaleModuleHasRank_one_of_isInvertible N)
  subst l
  rw [← hxz, ← hx'z]
  let A : Over S₀ := Over.mk (u ≫ P.hom)
  let D : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  let v : D ⟶ A := Over.homMk (pullback.snd g.left u) (by
    change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  have hcell : Cell((schemeOverStack D),T;e'.left.vcomp r.left,(schemeOverStackMap v).left.vcomp e.left) := cell3
  rw [schemeOverStackMap_left] at hcell
  let B1 := stackFiniteLocallyFree_pullback e.left BT
  let BR := stackFiniteLocallyFree_pullback r.left BT
  let B2 := stackFiniteLocallyFree_pullback e'.left BR
  have hr := stackFiniteLocallyFree_pullback_rank r.left BT 1 hBTraw
  have h1 := stackFiniteLocallyFree_pullback_rank e.left BT 1 hBTraw
  have h2 := stackFiniteLocallyFree_pullback_rank e'.left BR 1 hr
  let L1 := B1.pullback ⟨X, ⟨⟨𝟙 X⟩⟩⟩
  let L2 := B2.pullback ⟨pullback g.left u, ⟨⟨𝟙 (pullback g.left u)⟩⟩⟩
  obtain ⟨i1, i1'⟩ := invertible_and_stacksInvertible_of_rank_one L1 (h1 _)
  obtain ⟨i2, i2'⟩ := invertible_and_stacksInvertible_of_rank_one L2 (h2 _)
  let eBR : stackFiniteLocallyFree_toEtale BR ≅ N' :=
    (stackFiniteLocallyFree_toEtale_pullback_iso r.left hT.1 hT'.1 BT).some.symm ≪≫
    rationalSectionPullbackTarget_mapIso r.left hT'.1 hT.1 eBT ≪≫ hNN'.some
  have eL : Nonempty (L2.obj ≅ (Scheme.Modules.pullback (pullback.snd g.left u)).obj L1.obj) := by
    obtain ⟨δ⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso e'.left r.left
      ((schemeStackMap v.left).vcomp e.left) hcell.some BT
    obtain ⟨φ, -⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso
      (M₀ := B2) (M₁ := stackFiniteLocallyFree_pullback (schemeStackMap v.left) B1)
      (δ ≪≫ (stackFiniteLocallyFree_pullbackCompIso (schemeStackMap v.left) e.left BT).symm)
    exact ⟨(Scheme.Modules.isFiniteLocallyFree D.left).ι.mapIso (φ ⟨D.left, ⟨⟨𝟙 D.left⟩⟩⟩) ≪≫
      (schemeModule_pullback_iso (X1 := A) (X2 := D) v.left B1).some⟩
  let z1 := (Stacks.Chow.firstChernClassCapChow C₀ n (u ≫ P.hom) L1.obj).toIntLinearMap.baseChange ℚ z
  have hrat := baseChange_commutes_cast
    (fun d => Stacks.Chow.chowGroup C₀ (pullback.fst g.left u ≫ W.hom) d)
    (by omega : n + 1 - p = n - p + 1)
    (Stacks.Chow.firstChernClassCapChow C₀ n (u ≫ P.hom) L1.obj) (c.cap u n)
    (c.cap u (n + 1))
    (Stacks.Chow.firstChernClassCapChow C₀ (n - p) (pullback.fst g.left u ≫ W.hom) L2.obj)
    (Stacks.Chow.BivariantClass.cap_firstChernClassCapChow c u L1.obj L2.obj eL.some n) z
  have hrow1 := bivariantChernRow (Z := A) hX1 hT e he N BT hBTraw eBT L1.obj (Iso.refl _) n (n + 1) rfl z
  have hrow2 := bivariantChernRow (Z := D) hX2 hT' e' he' N' BR hr eBR L2.obj (Iso.refl _)
    (n - p) (n + 1 - p) (by omega) ((fun m : ℤ => (c.cap u m).toIntLinearMap.baseChange ℚ) (n + 1) z)
  have hrow2c := (heq_of_eq (congrArg (fun y => chowProperPushforward ℂ (n - p) hX2 hT' e' he' (schemeRationalChow D (n - p) y)) hrat)).trans hrow2
  refine IsBivariantCap.transportDegrees (k := n) (l := n - p) ?_ (by omega) (by omega) hrow1 hrow2c
  exact (isBivariantCap_iff g c a r b _ _).2 ⟨X, u, hu, rfl, e, e', hX1, hX2, hT, hT', he, he', z1,
    _hfe, _hfe', cell1, cell2, cell3, rfl, rfl⟩

end HodgeAtoms.Stack
