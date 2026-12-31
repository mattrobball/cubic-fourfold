module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.structure_sheaf_detection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_zero_germ_open_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.exists_pointed_pullback_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.sectionOrder_zero_of_pointed_frame

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_eq_zero_of_dim_ne
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.invertible_affine_trivializing_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.slice_frame_transition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.tensor_power_chart_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.etale_chart_sieve_of_range

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.chart_valuation_ring
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.pointed_affine_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.pointed_cocycle_solution
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces

/-- Some positive tensor power of an invertible sheaf admits a representative framing
it on a representable étale chart through the image of the generic point of a
codimension-at-most-one integral closed substack `Z` of the normalization source:
every generic point of `Z` maps into the chart image, and the representative is a
basis on every étale object over the chart. -/
@[blueprint "exists_tensorPower_frame_chart_generic"]
theorem exists_tensorPower_frame_chart_generic
    {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack Y) (aV : normalizationDatum Y V)
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (Z : IntegralClosedSubstack aV.source)
    (hcodim : aV.sourceWhole.dimension ≤ Z.dimension + 1) :
    ∃ (N : ℕ) (_ : 1 ≤ N)
      (r : rationalSectionRepresentative aV.source.X
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison aV.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing aV.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison aV.source.X).hom).obj M) N).1))
      (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) aV.source.X)
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hU : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj U) (l : L),
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X L
          ((ofPresheafHom g.hom).vcomp p) l ∈ r.denseOpen.val),
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ →
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (t.vcomp (Z.W.inclusionOver aV.source).left) x ∈
            Set.range (dmFiniteTypeProperStacks.pointOfScheme aV.source.X U p)) ∧
      ∀ {A : AlgebraicSpaceEtaleObject aV.source.X.toSchPseudofunctor}
        (k : A ⟶ ⟨AlgSpace.ofScheme.obj U, p, hp⟩) (m : ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison aV.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing aV.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison aV.source.X).hom).obj M) N).1).val.obj (op A)),
        let z : ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison aV.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing aV.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison aV.source.X).hom).obj M) N).1).val.obj (op A) :=
          r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU⟩)
        ∃! b : (structureSheaf aV.source.X.toSchPseudofunctor).obj.obj (op A), b • z = m := by
  classical
  let Pow := fun N : ℕ =>
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison aV.source.X).inv).obj
      (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing aV.source.X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison aV.source.X).hom).obj M) N).1
  have hirr : ∀ (S : StackOver (Spec (CommRingCat.of K))) (I : IntegralClosedSubstack S),
      I.W.objects.prop = ⊤ → @IrreducibleSpace (dmFiniteTypeProperStacks.points S.X)
        (dmFiniteTypeProperStacks.pointsTopology S.X) := by
    intro S I hI
    let : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
      dmFiniteTypeProperStacks.pointsTopology S.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points I.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology I.W.toStack
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points I.W.toStack) := I.irreducible
    exact Function.Surjective.irreducibleSpace I.W.pointsMap_embedding.continuous
      (I.W.pointsMap_surjective_of_objects_top hI)
  let S := aV.source.X
  let R := (structureSheaf S.toSchPseudofunctor).obj
  let j : StackInGroupoids.Hom Z.W.toStack S :=
    (Z.W.inclusionOver aV.source).left
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points S) :=
    dmFiniteTypeProperStacks.pointsTopology S
  let R₀ := structureSheafCommRing S.toSchPseudofunctor
  let R' := (TauCeti.SheafOfModules.ringCatSheaf R₀).obj
  let M' := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison S).hom).obj M
  have hinv : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R₀) M' :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison S).hom M (hM := hM)
  obtain ⟨c⟩ := sectionOrderChartEtale_exists Y V aV Z
  obtain ⟨T, t, x, hx, hc⟩ := c.hGeneric
  let V₀ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  obtain ⟨W₀, i, hi, ⟨w, hw⟩, ⟨frame⟩⟩ :=
    exists_affine_trivializing_chart_through_point S aV.sourceWhole.isDeligneMumford
      M' V₀ (schemePoint c.U c.u)
  obtain ⟨d, he, hnat, hcoc, -, -⟩ := sliceFrame_transitionUnit R₀ M' W₀ frame
  -- It remains to kill the transition cocycle on a chart through c.u.
  obtain ⟨k, B, b, hb, jB, u, hu, a, ha⟩ :
      ∃ (k : ℕ) (B : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack B) S)
        (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
        (jB : (⟨AlgSpace.ofScheme.obj B, b, hb⟩ :
          AlgebraicSpaceEtaleObject S.toSchPseudofunctor) ⟶ W₀)
        (u : B), dmFiniteTypeProperStacks.pointOfScheme S B b u =
          dmFiniteTypeProperStacks.pointOfScheme S c.U c.p c.u ∧
        ∃ a : (↑(R₀.obj.obj (op (⟨AlgSpace.ofScheme.obj B, b, hb⟩ :
            AlgebraicSpaceEtaleObject S.toSchPseudofunctor))))ˣ,
        ∀ {A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (p q : A ⟶ (⟨AlgSpace.ofScheme.obj B, b, hb⟩ :
            AlgebraicSpaceEtaleObject S.toSchPseudofunctor)),
          (R₀.obj.map q.op).hom a.val = (R₀.obj.map p.op).hom a.val *
            (d (p ≫ jB) (q ≫ jB)).val ^ (k + 1) := by
    obtain ⟨U₁, hAff, hInt, t₁, ht₁, l, u₁, hu₁⟩ :=
      normalization_pointed_affine_refinement aV c.U c.p c.hp c.u W₀ i w hw
    let z := dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x
    have hz₁ : dmFiniteTypeProperStacks.pointOfScheme S U₁ t₁ u₁ = Z.W.pointsMap z :=
      ((hu₁.trans hc).trans (stackPointsMap_ofScheme_comp t j x).symm).trans
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver aV.source Z.W) z)
    have : ValuationRing (U₁.presheaf.stalk u₁) :=
      normalizationChart_valuationRing Y V aV Z hcodim z hx U₁ t₁ ht₁ u₁ hz₁
    have : Nonempty U₁ := ⟨u₁⟩
    have : IsIso (toSheafify (etaleTopology S.toSchPseudofunctor)
        (structurePresheaf S.toSchPseudofunctor)) :=
      isIso_toSheafify _ (EtaleDiffLF.structurePresheaf_isSheaf_commRing S
        aV.sourceWhole.isDeligneMumford)
    let d₁ : ∀ {A₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
        (p q : A₂ ⟶ (⟨AlgSpace.ofScheme.obj U₁, t₁, ht₁⟩ :
          AlgebraicSpaceEtaleObject S.toSchPseudofunctor)),
        (↑(R₀.obj.obj (op A₂)))ˣ :=
      fun p q => d (p ≫ l) (q ≫ l)
    have hnatd : ∀ {A₁ A₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
        (φ : A₁ ⟶ A₂)
        (p q : A₂ ⟶ (⟨AlgSpace.ofScheme.obj U₁, t₁, ht₁⟩ :
          AlgebraicSpaceEtaleObject S.toSchPseudofunctor)),
        Units.map (R₀.obj.map φ.op).hom (d₁ p q) = d₁ (φ ≫ p) (φ ≫ q) := by
      intro A₁ A₂ φ p q
      show Units.map (R₀.obj.map φ.op).hom (d (p ≫ l) (q ≫ l)) =
        d ((φ ≫ p) ≫ l) ((φ ≫ q) ≫ l)
      rw [hnat φ (p ≫ l) (q ≫ l), Category.assoc, Category.assoc]
    have hcocd : ∀ {A₂ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
        (p q r : A₂ ⟶ (⟨AlgSpace.ofScheme.obj U₁, t₁, ht₁⟩ :
          AlgebraicSpaceEtaleObject S.toSchPseudofunctor)),
        d₁ p q * d₁ q r = d₁ p r := by
      intro A₂ p q r
      show d (p ≫ l) (q ≫ l) * d (q ≫ l) (r ≫ l) = d (p ≫ l) (r ≫ l)
      exact hcoc (p ≫ l) (q ≫ l) (r ≫ l)
    obtain ⟨k, B, b, hb, jB, u, hu, a, ha⟩ :=
      pointedCocycleSolution aV.source aV.sourceWhole
        (by intro T x; rw [aV.source_is_whole]; trivial) t₁ ht₁ u₁ d₁ hnatd hcocd
    refine ⟨k, B, b, hb, jB ≫ l, u, hu.trans hu₁, a, ?_⟩
    intro A p q
    rw [← Category.assoc p jB l, ← Category.assoc q jB l]
    exact ha p q
  let N := k + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hB : IsOpen (Set.range (dmFiniteTypeProperStacks.pointOfScheme S B b)) :=
    (etaleChart_isOpenMap b hb).isOpen_range
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points S) :=
    hirr aV.source aV.sourceWhole aV.source_is_whole
  let A : {s : Set (dmFiniteTypeProperStacks.points S) // IsOpen s ∧ Dense s} :=
    ⟨_, hB, hB.dense ⟨_, u, rfl⟩⟩
  obtain ⟨e⟩ := tensorPowerChartIso R₀ M' W₀ _ jB frame d he k a ha
    (P := fun V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor =>
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V'.V) (s : T),
        dmFiniteTypeProperStacks.pointOfScheme S T
          ((ofPresheafHom g.hom).vcomp V'.v) s ∈ A.1)
    (etaleChart_sieve_of_range aV.sourceWhole.isDeligneMumford B b hb)
  let z := dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x
  have hz : stackPointsMap j z ∈ A.val :=
    ⟨u, (hu.trans hc).trans (stackPointsMap_ofScheme_comp t j x).symm⟩
  have hj : Continuous (stackPointsMap j) := by
    obtain ⟨g, hg, hrep⟩ := stackPoints_map_continuous j
    have he : g = stackPointsMap j := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      exact (hrep a).trans (stackPointsMap_mk j a.S a.isSpecOfField a.x).symm
    exact he ▸ hg
  have hu : dmFiniteTypeProperStacks.pointOfScheme S c.U c.p c.u ∈ A.val := by
    have hm : stackPointsMap j (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x)
        ∈ A.val :=
      (hx.mem_open_set_iff (hj.isOpen_preimage _ A.property.1)).mpr
        ⟨z, Set.mem_univ _, hz⟩
    exact (congrArg (fun y => y ∈ A.val)
      (hc.trans (stackPointsMap_ofScheme_comp t j x).symm)).mpr hm
  let φ := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
  obtain ⟨U, p, hp, -, -, ⟨u, hu'⟩, hU⟩ :=
    exists_pointed_etale_chart_span (X := S) (Y := S) φ aV.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford id continuous_id (fun T t x => by
        exact (pointOfScheme_eq_quot_public t x).trans
          (pointOfScheme_eq_quot_public (t.vcomp φ) x).symm)
      c.U c.p c.hp _ ⟨c.u, rfl⟩ A.val A.property.1 hu
  let : Category (denseOpenEtaleSubcategory S A) := ObjectProperty.FullSubcategory.category _
  let F : denseOpenEtaleSubcategory S A ⥤ AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    ObjectProperty.ι _
  let r : rationalSectionRepresentative S (Pow N) :=
    ⟨A, ⟨fun W => (e.inv.app W).hom (1 : (F.op ⋙ R').obj W), by
      intro W W' f
      have hunit : (PresheafOfModules.pushforward₀Obj F R' (PresheafOfModules.unit R')).map f
          (1 : (F.op ⋙ R').obj W) = (1 : (F.op ⋙ R').obj W') := by
        exact PresheafOfModules.unit_map_one R' (F.op.map f)
      exact (PresheafOfModules.naturality_apply e.inv f
        (1 : (F.op ⋙ R').obj W)).symm.trans (congrArg _ hunit)⟩⟩
  refine ⟨N, hN, r, U, p, hp, hU, ?_, ?_⟩
  · intro T' t' x' hx'
    let B := Set.range (dmFiniteTypeProperStacks.pointOfScheme S U p)
    have hB : IsOpen B := (etaleChart_isOpenMap p hp).isOpen_range
    have hw : stackPointsMap j (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack
        T' t' x') ∈ B :=
      (hx'.mem_open_set_iff (hj.isOpen_preimage _ hB)).mpr
        ⟨_, Set.mem_univ _, u, (hu'.trans hc).trans (stackPointsMap_ofScheme_comp t j x).symm⟩
    exact (congrArg (fun y => y ∈ B) (stackPointsMap_ofScheme_comp t' j x')).mp hw
  · intro V' k m
    let W : (denseOpenEtaleSubcategory S A)ᵒᵖ :=
      op ⟨V', denseOpenEtale_mem_of_hom A.val k hU⟩
    let ρ : R'.obj (op V') ≅ R.obj (op V') :=
      ((sheafToPresheaf _ _).mapIso (structureSheafComparison S)).app (op V')
    have hmul : ∀ b : R.obj (op V'),
        b • (show (Pow N).val.obj (op V') from (e.inv.app W).hom (1 : (F.op ⋙ R').obj W)) =
          (e.inv.app W).hom (ρ.inv b) := by
      intro b
      change (show (F.op ⋙ R').obj W from ρ.inv b) • (e.inv.app W).hom (1 : (F.op ⋙ R').obj W) = _
      refine (map_smul (e.inv.app W).hom (show (F.op ⋙ R').obj W from ρ.inv b) (1 : (F.op ⋙ R').obj W)).symm.trans ?_
      exact congrArg (e.inv.app W).hom (mul_one (show (F.op ⋙ R').obj W from ρ.inv b))
    refine ⟨ρ.hom ((e.hom.app W).hom m), (hmul _).trans ?_, ?_⟩
    · refine (congrArg (e.inv.app W).hom (RingCat.inv_hom_apply ρ ((e.hom.app W).hom m))).trans ?_
      have he : (e.hom ≫ e.inv).app W = 𝟙 _ := by rw [e.hom_inv_id]; rfl
      exact ConcreteCategory.congr_hom he m
    · intro b hb
      have he : (e.inv ≫ e.hom).app W = 𝟙 _ := by rw [e.inv_hom_id]; rfl
      exact (RingCat.hom_inv_apply ρ b).symm.trans (congrArg ρ.hom
        ((ConcreteCategory.congr_hom he (ρ.inv b)).symm.trans
          (congrArg (e.hom.app W).hom ((hmul b).symm.trans hb))))

end HodgeAtoms.Stack
