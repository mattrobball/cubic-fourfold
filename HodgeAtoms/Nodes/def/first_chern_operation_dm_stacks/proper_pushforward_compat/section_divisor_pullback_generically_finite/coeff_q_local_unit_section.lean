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
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.exists_tensorPower_frame_chart_generic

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

/-- A nonzero coefficient forces the image of the generic point to lift
to a generic point of the indicated target substack, on the same scheme. -/
private theorem generic_lift_of_cyclePushforward_ne_zero
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (q : StackOver.Hom X Y) (hq : IsProperMorphismDMStacks hX hY q) (k : ℤ)
    (E : {Z : IntegralClosedSubstack X //
      Z.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (D : {Z : IntegralClosedSubstack Y //
      Z.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (h : cyclePushforward hX hY q hq k (Finsupp.single E 1) D ≠ 0)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) E.val.W.toStack) (x : T)
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology E.val.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme E.val.W.toStack T t x) Set.univ) :
    ∃ t' : StackInGroupoids.Hom (schemeStack T) D.val.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.val.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.val.W.toStack T t' x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme Y.X T
        ((t.vcomp (E.val.W.inclusionOver X).left).vcomp q.left) x =
      dmFiniteTypeProperStacks.pointOfScheme Y.X T
        (t'.vcomp (D.val.W.inclusionOver Y).left) x := by
  classical
  obtain ⟨Z, r, d, -, ⟨e⟩, hd, -, heq, hz⟩ :=
    cyclePushforward_single_spec hX hY q hq k E
  have hZ : Z = D.val := by
    by_contra hn
    apply h
    by_cases hdim : Z.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
    · rw [heq hdim, Finsupp.single_apply, ite_eq_right (fun he => hn (congrArg Subtype.val he))]
    · rw [hz hdim, Finsupp.zero_apply]
  subst Z
  let i : StackInGroupoids.Hom E.val.W.toStack X.X := (E.val.W.inclusionOver X).left
  let j : StackInGroupoids.Hom D.val.W.toStack Y.X := (D.val.W.inclusionOver Y).left
  let f : StackInGroupoids.Hom E.val.W.toStack D.val.W.toStack := r.left
  refine ⟨t.vcomp f, ?_, ?_⟩
  · let : TopologicalSpace (dmFiniteTypeProperStacks.points E.val.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology E.val.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points D.val.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.val.W.toStack
    obtain ⟨g, hg, hrep⟩ := stackPoints_map_continuous f
    have hrange : DenseRange g := by
      apply Dense.mono _ hd
      rintro _ ⟨a, rfl⟩
      exact ⟨Quot.mk _ a, hrep a⟩
    have he : g = stackPointsMap f := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      exact (hrep a).trans (stackPointsMap_mk f a.S a.isSpecOfField a.x).symm
    have hpt : g (dmFiniteTypeProperStacks.pointOfScheme E.val.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme D.val.W.toStack T (t.vcomp f) x :=
      (congrFun he _).trans (stackPointsMap_ofScheme_comp t f x)
    exact hpt ▸ isGenericPoint_map_of_denseRange hg hrange hx
  · have hcomp := (stackPointsMap_comp_of_iso i q.left (i.vcomp q.left) (Iso.refl _)).trans
      (stackPointsMap_comp_of_iso f j (i.vcomp q.left) e).symm
    exact (stackPointsMap_ofScheme_comp (t.vcomp i) q.left x).symm.trans
      ((congrArg (stackPointsMap q.left) (stackPointsMap_ofScheme_comp t i x).symm).trans
        ((congrFun hcomp (dmFiniteTypeProperStacks.pointOfScheme E.val.W.toStack T t x)).trans
          ((congrArg (stackPointsMap j) (stackPointsMap_ofScheme_comp t f x)).trans
            (stackPointsMap_ofScheme_comp (t.vcomp f) j x))))

/-- A representative that is a basis on a nonempty étale chart cannot
vanish as a germ. Intersect the chart with a putative dense vanishing locus. -/
theorem rationalSection_mk_ne_zero_of_chart_frame
    {B : Scheme.{u}} (X : StackOver B) (I : IntegralClosedSubstack X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X.X M)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (u : U)
    (hU : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj U) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme X.X L
        ((ofPresheafHom g.hom).vcomp p) l ∈ r.denseOpen.val)
    (hframe : ∀ {A : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj U, p, hp⟩) (m : M.val.obj (op A)),
      let z : M.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU⟩)
      ∃! b : (structureSheaf X.X.toSchPseudofunctor).obj.obj (op A), b • z = m) :
    rationalSection.mk r ≠ zeroRationalSection X.X M := by
  classical
  intro hz
  obtain ⟨D, hD, hvan⟩ := rationalSection_mk_eq_zero_gives_dense_open_vanish M r hz
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hopen : IsOpen (Set.range (dmFiniteTypeProperStacks.pointOfScheme X.X U p)) :=
    (etaleChart_isOpenMap p hp).isOpen_range
  obtain ⟨w, hw, hwD⟩ := D.property.2.inter_open_nonempty _ hopen ⟨_, u, rfl⟩
  let φ := Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor
  obtain ⟨P, i, hi, j, ⟨e⟩, ⟨y, -⟩, hP⟩ :=
    exists_pointed_etale_chart_span (X := X.X) (Y := X.X) φ I.isDeligneMumford
      I.isDeligneMumford id continuous_id (fun T t x => by
        exact (pointOfScheme_eq_quot_public t x).trans
          (pointOfScheme_eq_quot_public (t.vcomp φ) x).symm)
      U p hp w hw D.val D.property.1 hwD
  obtain ⟨a, ha, -⟩ := schemeStackHom_representation j
  rw [HodgeAtoms.schemeStackMap_def] at ha
  let A : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj P, i, hi⟩
  let k : A ⟶ (⟨AlgSpace.ofScheme.obj U, p, hp⟩ :
      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) :=
    ⟨AlgSpace.ofScheme.map a, by
      rw [ha] at e
      exact (Pseudofunctor.StrongTrans.rightUnitor i).symm ≪≫ e⟩
  let z : M.val.obj (op A) :=
    r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU⟩)
  have hz' : z = 0 := hvan A hP
  obtain ⟨b, -, hb⟩ := hframe k 0
  have he : (1 : (structureSheaf X.X.toSchPseudofunctor).obj.obj (op A)) = 0 := by
    refine (hb 1 ?_).trans (hb 0 (zero_smul _ _)).symm
    exact (one_smul _ z).trans hz'
  let : Nonempty P := ⟨y⟩
  let : Nontrivial (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor)
      CommRingCat.{u + 1}).obj (structurePresheaf X.X.toSchPseudofunctor)).obj.obj
        (op A)) := nontrivial_structureSheaf_obj_public X I i hi
  have h := congrArg (((structureSheafComparison X.X).inv.hom.app (op A)).hom) he
  simp only [map_one, map_zero] at h
  have hne : (1 : (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor)
      CommRingCat.{u + 1}).obj (structurePresheaf X.X.toSchPseudofunctor)).obj.obj
        (op A))) ≠ 0 := one_ne_zero
  exact hne h

/-- At a prime divisor `D` of `aV.source`, some positive tensor power `M^{\otimes N}` admits a
nonzero rational section `t₂` with `ord_D(t₂) = 0` whose pullback along `q` is nonzero and has
`ord_E(q^* t₂) = 0` at every prime divisor `E` of `aW.source` mapping dominantly to `D`. -/
@[blueprint "section_divisor_pullback_generically_finite.coeff_q.local_unit_section"]
theorem sectionDivisor_pullback_generically_finite_coeff_q_local_unit_section
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqprop : IsProperMorphismDMStacks
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ q)
    (M : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M)
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (D : {D : IntegralClosedSubstack aV.source //
      D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1}) :
    ∃ (N : ℕ) (hN : 1 ≤ N),
      let MN : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison aV.source.X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing aV.source.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison aV.source.X).hom).obj M) N).1
      let hMN : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf aV.source.X.toSchPseudofunctor) MN :=
        isInvertible_restrictScalars_of_isIso
          (structureSheafComparison aV.source.X).inv _
          (hM := isInvertible_nFoldSheafTensorPower
            (structureSheafCommRing aV.source.X.toSchPseudofunctor) _ N hN
            (hE := isInvertible_restrictScalars_of_isIso
              (structureSheafComparison aV.source.X).hom M (hM := hM)))
      let MNq := rationalSectionPullbackTarget q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford MN
      let hMNq := isInvertible_rationalSectionPullbackTarget q.left
        aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford MN hMN
      ∃ (t₂ : rationalSection aV.source.X MN)
        (ht₂ : t₂ ≠ zeroRationalSection aV.source.X MN),
        let t₂Pull : rationalSection aW.source.X MNq :=
          rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
            aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ t₂
        ∃ (ht₂Pull : t₂Pull ≠ zeroRationalSection aW.source.X MNq),
          @sectionOrder _ _ _ _ Y V aV MN hMN t₂ ht₂ D.val = 0 ∧
          ∀ (E : {E : IntegralClosedSubstack aW.source //
              E.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1}),
            cyclePushforward
              ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
                aW.sourceWhole.isFiniteType⟩
              ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
                aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
              (Finsupp.single E 1) D ≠ 0 →
            @sectionOrder _ _ _ _ X W aW MNq hMNq t₂Pull ht₂Pull E.val = 0 := by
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
  -- The reduced image of the whole source covers the target on points.
  -- Thus q cannot increase dimension, even when m is unrelated to dim W.
  have hdim : V.dimension ≤ W.dimension := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points aV.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aV.source.X
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points aV.source.X) :=
      hirr aV.source aV.sourceWhole aV.source_is_whole
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      hirr aW.source aW.sourceWhole aW.source_is_whole
    have hq : qPts = stackPointsMap (X := aW.source.X) (Y := aV.source.X) q.left := by
      obtain ⟨_, _, huniq⟩ := points_map_continuous_existsUnique
        (X := aW.source.X) (Y := aV.source.X) q.left
      refine (huniq _ ⟨hqPts, hqPtsEq⟩).trans (huniq _ ⟨?_, fun _ t x =>
        stackPointsMap_ofScheme_comp t q.left x⟩).symm
      obtain ⟨g, hg, hrep⟩ := stackPoints_map_continuous
        (X := aW.source.X) (Y := aV.source.X) q.left
      have he : g = stackPointsMap (X := aW.source.X) (Y := aV.source.X) q.left := by
        funext y
        obtain ⟨a, rfl⟩ := Quot.exists_rep y
        exact (hrep a).trans (stackPointsMap_mk q.left a.S a.isSpecOfField a.x).symm
      exact he ▸ hg
    obtain ⟨Z, _, _, f, hf, ⟨e⟩, hd⟩ :=
      reducedImageFactorization _ _ q hqprop aW.sourceWhole
    let i : StackInGroupoids.Hom aW.sourceWhole.W.toStack aW.source.X :=
      (aW.sourceWhole.W.inclusionOver aW.source).left
    let j : StackInGroupoids.Hom Z.W.toStack aV.source.X :=
      (Z.W.inclusionOver aV.source).left
    have hcomp := (stackPointsMap_comp_of_iso i q.left (i.vcomp q.left) (Iso.refl _)).trans
      (stackPointsMap_comp_of_iso f.left j (i.vcomp q.left) e).symm
    have hsurj : Function.Surjective Z.W.pointsMap := by
      intro y
      by_contra hy
      have ho : IsOpen (Set.range Z.W.pointsMap)ᶜ := Z.W.pointsMap_isClosed_range.isOpen_compl
      obtain ⟨w, hw⟩ := (hPullQ _ ho (ho.dense ⟨y, hy⟩)).nonempty
      obtain ⟨w', hw'⟩ := aW.sourceWhole.W.pointsMap_surjective_of_objects_top
        aW.source_is_whole w
      have hi : stackPointsMap i w' = w :=
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver aW.source aW.sourceWhole.W)
          w').trans hw'
      apply hw
      exact ⟨stackPointsMap f.left w',
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver aV.source Z.W) _).symm.trans
          ((congrFun hcomp w').symm.trans
            ((congrArg (stackPointsMap q.left) hi).trans (congrFun hq w).symm))⟩
    have htop : ∀ I : IntegralClosedSubstack aV.source, Function.Surjective I.W.pointsMap →
        I.dimension = topologicalKrullDim (dmFiniteTypeProperStacks.points aV.source.X) := by
      intro I hi
      let : TopologicalSpace (dmFiniteTypeProperStacks.points I.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology I.W.toStack
      have homeo : IsHomeomorph I.W.pointsMap :=
        isHomeomorph_iff_isEmbedding_surjective.mpr ⟨I.W.pointsMap_embedding, hi⟩
      exact (integralClosedSubstack_points_dimension aV.source I).symm.trans
        (IsHomeomorph.topologicalKrullDim_eq _ homeo)
    exact (source_dimension_eq Y V aV).symm.le.trans
      ((htop aV.sourceWhole (aV.sourceWhole.W.pointsMap_surjective_of_objects_top
        aV.source_is_whole)).le.trans ((htop Z hsurj).symm.le.trans
        ((image_dimension_le aW.sourceWhole Z f hf hd).trans (source_dimension_eq X W aW).le)))
  -- A higher-codimension D requires no control of the section there:
  -- both orders vanish by dimension. Choose a frame generically instead.
  obtain ⟨Z, hcodim, hZ⟩ : ∃ Z : IntegralClosedSubstack aV.source,
      aV.sourceWhole.dimension ≤ Z.dimension + 1 ∧
      (V.dimension ≤ WithBot.some (Int.toNat m : ℕ∞) → Z = D.val) := by
    by_cases h : V.dimension ≤ WithBot.some (Int.toNat m : ℕ∞)
    · refine ⟨D.val, ?_, fun _ => rfl⟩
      rw [source_dimension_eq Y V aV, D.property.1]
      refine h.trans (le_of_eq ?_)
      have hm : m.toNat = (m - 1).toNat + 1 := by omega
      rw [hm]
      change ((↑((m - 1).toNat + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = _
      rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]
    · refine ⟨aV.sourceWhole, ?_, fun h' => (h h').elim⟩
      exact le_add_of_nonneg_right zero_le_one
  obtain ⟨N, hN, r, U, p, hp, hU, hgen, hframe⟩ :=
    exists_tensorPower_frame_chart_generic V aV M hM Z hcodim
  obtain ⟨cD⟩ := sectionOrderChartEtale_exists Y V aV Z
  obtain ⟨TD, tD, xD, hxD, -⟩ := cD.hGeneric
  obtain ⟨u, hu⟩ := hgen TD tD xD hxD
  refine ⟨N, hN, ?_⟩
  intro MN hMN MNq hMNq
  have hr : rationalSection.mk r ≠ zeroRationalSection aV.source.X MN := by
    exact rationalSection_mk_ne_zero_of_chart_frame aV.source aV.sourceWhole MN
      r U p hp u hU hframe
  refine ⟨rationalSection.mk r, hr, ?_⟩
  intro s
  have hs : s ≠ zeroRationalSection aW.source.X MNq := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points aV.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology aV.source.X
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points aV.source.X) :=
      hirr aV.source aV.sourceWhole aV.source_is_whole
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points aW.source.X) :=
      hirr aW.source aW.sourceWhole aW.source_is_whole
    have hopen : IsOpen (Set.range (dmFiniteTypeProperStacks.pointOfScheme aV.source.X U p)) :=
      (etaleChart_isOpenMap p hp).isOpen_range
    obtain ⟨w, hw⟩ := (hPullQ _ hopen (hopen.dense ⟨_, u, rfl⟩)).nonempty
    obtain ⟨v, P, i, hi, y, hP, hv, -, hvframe⟩ :=
      exists_pointed_pullback_frame q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ r U p hp hU
        hframe (rationalSection.mk r) rfl w hw
    exact fun hz => rationalSection_mk_ne_zero_of_chart_frame aW.source aW.sourceWhole MNq
      v P i hi y hP hvframe (hv.trans hz)
  refine ⟨hs, ?_⟩
  by_cases low : V.dimension ≤ WithBot.some (Int.toNat m : ℕ∞)
  swap
  · have hV : V.dimension ≠ WithBot.some (Int.toNat m : ℕ∞) := fun h => low h.le
    have hW : W.dimension ≠ WithBot.some (Int.toNat m : ℕ∞) := fun h => low (hdim.trans h.le)
    refine ⟨@sectionOrder_eq_zero_of_dim_ne _ _ Y V aV MN hMN (rationalSection.mk r)
      hr m hm1 hV D.val D.property.1, ?_⟩
    intro E _
    exact @sectionOrder_eq_zero_of_dim_ne _ _ X W aW MNq hMNq s hs m hm1 hW E.val E.property.1
  have heZ := hZ low
  subst Z
  constructor
  · exact @sectionOrder_zero_of_pointed_frame _ _ _ _ Y V aV MN hMN
      (rationalSection.mk r) hr r rfl D.val TD tD xD hxD U p hp u hu hU hframe
  · intro E hE
    obtain ⟨cE⟩ := sectionOrderChartEtale_exists X W aW E.val
    obtain ⟨T, t, x, hx, -⟩ := cE.hGeneric
    obtain ⟨t', hx', he⟩ := generic_lift_of_cyclePushforward_ne_zero _ _ q hqprop
      (m - 1) E D hE T t x hx
    let b := t.vcomp (E.val.W.inclusionOver aW.source).left
    have hy : qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T b x) ∈
        Set.range (dmFiniteTypeProperStacks.pointOfScheme aV.source.X U p) := by
      obtain ⟨y, hy⟩ := hgen T t' x hx'
      exact ⟨y, hy.trans ((hqPtsEq T b x).trans he).symm⟩
    obtain ⟨v, P, i, hi, y, hP, hv, hy', hvframe⟩ :=
      exists_pointed_pullback_frame q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford MN qPts hqPts hqPtsEq hPullQ r U p hp hU
        hframe (rationalSection.mk r) rfl
        (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T b x) hy
    exact @sectionOrder_zero_of_pointed_frame _ _ _ _ X W aW MNq hMNq s hs v hv
      E.val T t x hx P i hi y hy' hP hvframe

end HodgeAtoms.Stack
