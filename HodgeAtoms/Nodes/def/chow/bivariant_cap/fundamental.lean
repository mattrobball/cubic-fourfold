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


import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_infra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_base_key
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFundamentalClass
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.RankZero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.iso_test
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.smooth_cap

public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.fundamental_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RationalPointIndivisibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public section
open TauCeti.AlgebraicGeometry.Spaces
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

/-- Scheme stacks of separated finite type schemes over the field are
separated Deligne-Mumford stacks of finite type. -/
theorem schemeStackSeparatedDMFiniteType (B : Over S₀) [AlgebraicGeometry.IsSeparated B.hom] [QuasiCompact B.hom] [LocallyOfFiniteType B.hom] :
    IsSeparatedDMFiniteType (schemeOverStack B) := by
  let A : Over (AlgSpace.ofScheme.obj S₀) := Over.mk (AlgSpace.ofScheme.map B.hom)
  obtain ⟨ft, _, sep, _⟩ := algebraic_space_agreement A
  obtain ⟨_, _, _, _, lft, s, qc, _⟩ := scheme_agreement B.hom
  exact ⟨schemeStack_isDeligneMumford B.left, sep.mpr (s.mpr inferInstance),
    (ft inferInstance inferInstance).mpr ⟨qc.mpr inferInstance, lft.mpr inferInstance⟩⟩

/-- Comparison on the whole smooth scheme, by pulling back the point class. -/
theorem schemeRationalChow_top (P : Over S₀) [LocallyOfFiniteType P.hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (n : ℕ)
    : SmoothOfRelativeDimension n P.hom →
    schemeRationalChow P (0 + (n : ℤ))
      ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ P.hom (0 + (n : ℤ))) =
      closedSubstackFundamentalChowClass (schemeOverStack P) hP
        (ClosedSubstack.top (schemeOverStack P).X) (0 + (n : ℤ)) := by
  intro hsm
  apply (schemeRationalChow P (0 + (n : ℤ))).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  let B : Over S₀ := Over.mk (𝟙 S₀ ≫ 𝟙 S₀)
  have : IsIso B.hom := inferInstanceAs (IsIso (𝟙 S₀ ≫ 𝟙 S₀))
  have hB := schemeStackSeparatedDMFiniteType B
  let q : P ⟶ B := Over.homMk P.hom (by simp [B])
  let g := schemeOverStackMap q
  have : SmoothOfRelativeDimension n q.left := inferInstanceAs (SmoothOfRelativeDimension n P.hom)
  have : Smooth q.left := SmoothOfRelativeDimension.smooth n _
  have : LocallyOfFiniteType q.left := inferInstanceAs (LocallyOfFiniteType P.hom)
  have : PureRelativeDimension n q.left :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
      (inferInstanceAs (SmoothOfRelativeDimension n q.left))).2
  have hrel := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n q.left
  have flat : IsFlatMorphismDMStacks g.left := by
    rw [show g.left = schemeStackMap q.left from schemeOverStackMap_left q]
    exact schemeStackMap_isFlatMorphismDMStacks
  have pure : IsPureRelativeDimensionDMStacks g.left n := by
    rw [show g.left = schemeStackMap q.left from schemeOverStackMap_left q]
    exact schemeStackMap_isPureRelativeDimensionDMStacks
  let : P.left.Over S₀ := ⟨P.hom⟩
  let : B.left.Over S₀ := ⟨B.hom⟩
  have : LocallyOfFiniteType (P.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType P.hom)
  have : LocallyOfFiniteType (B.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType B.hom)
  have := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : AlgebraicGeometry.IsIntegral B.left := inferInstanceAs (AlgebraicGeometry.IsIntegral S₀)
  have dim : topologicalKrullDim B.left = (0 : ℕ) := by
    change topologicalKrullDim S₀ = (0 : ℕ)
    simpa only [Nat.cast_zero] using Stacks.WeilCohomology.topologicalKrullDim_spec_field ℂ
  have top := HodgeAtoms.trrScheme_top B 0 dim hB
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at top
  have eq := HodgeAtoms.trrScheme_flat P B q n hrel 0 (0 + (n : ℤ)) rfl hP hB g
    (schemeOverStackMap_left q) flat pure
    (closedSubstackFundamentalChowClass (schemeOverStack B) hB (ClosedSubstack.top _) 0)
  have invtop : (ClosedSubstack.top (schemeOverStack B).X).inverseImage g.left =
      ClosedSubstack.top (schemeOverStack P).X := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T x
    apply propext
    change ((ClosedSubstack.top (schemeOverStack B).X).inverseImage g.left).objects.prop T x ↔
      (ClosedSubstack.top (schemeOverStack P).X).objects.prop T x
    rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.top_objects_prop, ClosedSubstack.top_objects_prop]
    exact Iff.rfl
  rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass, invtop,
    rationalChowReindex_rfl, top, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    AddMonoidHom.comp_apply, Stacks.Chow.flatPullbackChowOfRelativeDimension_fundamentalChowClass
      C₀ P.hom B.hom q.left (Over.w q) n hrel 0 (Stacks.Chow.schemeDeltaDimension_fieldChowSituation_base ℂ)] at eq
  rw [schemeRationalChow_symm_apply]
  exact eq

/-- On a smooth scheme, the rational fundamental class corresponds to the
integral fundamental class with coefficient one. -/
theorem schemeRationalChow_fundamental (P : Over S₀) [LocallyOfFiniteType P.hom]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) (n : ℕ)
    (hs : SmoothAlgebraicStackOfDimension (schemeOverStack P) n)
    (zP : rationalChowGroup (schemeOverStack P).X n)
    (hzP : IsFundamentalRationalClass (schemeOverStack P) hP n zP) :
    schemeRationalChow P n ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ P.hom n) = zP := by
  have := smoothOfRelativeDimension_of_smooth_schemeOverStack hs
  have eq := schemeRationalChow_top P hP n (smoothOfRelativeDimension_of_smooth_schemeOverStack hs)
  rw [zero_add] at eq
  let C := ClosedSubstack.top (schemeOverStack P).X
  have htop : IsFundamentalRationalClass (schemeOverStack P) hP n
      (closedSubstackFundamentalChowClass (schemeOverStack P) hP C n) := by
    refine ⟨C, ClosedSubstack.isIso_inclusionOver_left_of_forall _ _ ?_,
      (closedSubstackFundamentalCycle_existsUnique _ hP C n).exists.choose_spec, rfl⟩
    intro T w
    unfold C
    rw [ClosedSubstack.top_objects_prop]
    trivial
  exact eq.trans (htop.unique hzP)


/-- A scheme isomorphism over the target gives a proper presentation. -/
theorem bivariantCapIsoTest {X P : Over S₀} (q : X ⟶ P) [IsIso q.left]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P)) :
    ∃ hX : IsSeparatedDMFiniteType (schemeOverStack X),
      (schemeOverStackMap q).left.IsFiberwiseEquiv ∧
      IsProperMorphismDMStacks hX hP (schemeOverStackMap q) := by
  have he : (schemeOverStackMap q).left.IsFiberwiseEquiv := by
    rw [schemeOverStackMap_left]
    exact schemeStackMap_isFiberwiseEquiv_of_isIso (asIso q.left)
  obtain ⟨i, hi, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv _ he
  have hX := isSeparatedDMFiniteType_of_isFiberwiseEquiv i hi hP
  exact ⟨hX, he, (equiv_isProper_flat_pureDimensionZero hX hP _ he).1⟩

/-- Let `P` be a smooth scheme of dimension `b`. Up to a nonzero multiple, every class on a scheme `W` over `P` is
the cap of a bivariant class of `W ⟶ P` with the fundamental class of `P`. -/
theorem exists_isBivariantCap_fundamental {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom]
    (g : W ⟶ P) [LocallyOfFiniteType g.left] (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W)) {b : ℤ}
    (hs : SmoothAlgebraicStackOfDimension (schemeOverStack P) b) (zP : rationalChowGroup (schemeOverStack P).X b)
    (hzP : IsFundamentalRationalClass (schemeOverStack P) hP b zP) (d : ℤ)
    (z : rationalChowGroup (schemeOverStack W).X d) :
    ∃ (N : ℕ) (_ : N ≠ 0) (c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) (b - d)),
      IsBivariantCap g c (𝟙 (schemeOverStack P).toOver) (schemeOverStackMap g) (𝟙 (schemeOverStack W).toOver)
        zP (N • z) := by
  let u := pullback.fst P.hom (𝟙 S₀)
  let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
  let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  let q : X₁ ⟶ P := Over.homMk u rfl
  let q' : X₂ ⟶ W := Over.homMk (pullback.fst g.left u) rfl
  let v : X₂ ⟶ X₁ := Over.homMk (pullback.snd g.left u) (by
    change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  have : IsIso u := by unfold u; infer_instance
  have : IsIso q.left := inferInstanceAs (IsIso u)
  have : IsIso q'.left := inferInstanceAs (IsIso (pullback.fst g.left u))
  have : LocallyOfFiniteType X₁.hom := inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
  have : LocallyOfFiniteType X₂.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left u ≫ W.hom))
  obtain ⟨hX, he, hp⟩ := bivariantCapIsoTest q hP
  obtain ⟨hX', he', hp'⟩ := bivariantCapIsoTest q' hW
  let p := b - d
  have h : b - p = d := by unfold p; omega
  obtain ⟨x, hx⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hX' hW
    (schemeOverStackMap q') he' (b - p)).2 (rationalChowReindex h.symm z)
  obtain ⟨y, hy⟩ := (schemeRationalChow X₂ (b - p)).surjective x
  obtain ⟨N, hN, w, hw⟩ := rationalTensorMultiple y
  have main : schemeRationalChow P b ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ P.hom b) = zP ∧
      ∃ c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p,
        c.cap u b (Stacks.Chow.fundamentalChowClass C₀ (u ≫ P.hom) b) = w := by
    cases isEmpty_or_nonempty P.left with
    | inl h0 =>
      have hs₀ := Stacks.Chow.subsingleton_chowGroup_of_isEmpty C₀ P.hom b
      have : IsEmpty X₂.left := Function.isEmpty (q'.left ≫ g.left)
      have sub := Stacks.Chow.subsingleton_chowGroup_of_isEmpty C₀ X₂.hom (b - p)
      refine ⟨?_, 0, sub.elim _ _⟩
      apply (schemeRationalChow P b).symm.injective
      exact Subsingleton.elim _ _
    | inr hn =>
      obtain ⟨n, _, hn⟩ := schemeOverStack_topologicalKrullDimAt_eq hs (smooth_of_schemeOverStack hs) hn.some
      subst b
      have := smoothOfRelativeDimension_of_smooth_schemeOverStack hs
      have := smooth_of_schemeOverStack hs
      have hcap := capSmoothSurjective W.hom P.hom g.left (Over.w g) n
        (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n P.hom) p
      rw [zero_add] at hcap
      exact ⟨schemeRationalChow_fundamental P hP n hs zP hzP, hcap w⟩
  obtain ⟨hfund, c, hc⟩ := main
  refine ⟨N, hN, c, (isBivariantCap_iff _ _ _ _ _ _ _).2
    ⟨_, u, inferInstance, h, schemeOverStackMap q, schemeOverStackMap q', hX, hX', hP, hW,
      hp, hp', (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ X₁.hom b, he, he', ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [schemeOverStackMap_left]
    exact ⟨Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap u)⟩
  · rw [schemeOverStackMap_left]
    exact ⟨Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap (pullback.fst g.left u))⟩
  · change Cell((schemeOverStack X₂),(schemeOverStack P);(schemeOverStackMap q').left.vcomp
      (schemeOverStackMap g).left,(schemeOverStackMap v).left.vcomp (schemeOverStackMap q).left)
    refine ⟨eqToIso ?_⟩
    simp only [schemeOverStackMap_left, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap (pullback.condition (f := g.left) (g := u))
  · rw [schemeRationalChow_push X₁ P q b hX hP hp, LinearMap.baseChange_tmul,
      AddMonoidHom.coe_toIntLinearMap, Stacks.Chow.properChowPushforward_eq_chowPushforwardOfIso,
      Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass]
    exact hfund
  · change c.cap u b (Stacks.Chow.fundamentalChowClass C₀ X₁.hom b) = w at hc
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hc, hw, map_nsmul, hy,
      map_nsmul, hx, map_nsmul, rationalChowReindex_trans, rationalChowReindex_rfl]

end HodgeAtoms.Stack
