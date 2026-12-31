module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.exists_pointed_pullback_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.sectionOrder_zero_of_pointed_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image_factorization_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open AlgebraicGeometry.Scheme.Modules (trivializationGenerator)

/-- Cancel the closed immersion on points to identify the image of the generic point. -/
private theorem generic_of_dense_factorization
    {B : Scheme.{u}} {Y : StackOver B} (V : IntegralClosedSubstack Y)
    {D : StackInGroupoids.{u}} (r f : StackInGroupoids.Hom D V.W.toStack)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (r ≫ (V.W.inclusionOver Y).left) (f ≫ (V.W.inclusionOver Y).left))
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint D.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D) (x : T)
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D)
      (dmFiniteTypeProperStacks.pointOfScheme D T t x) Set.univ) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T (t.vcomp f) x) Set.univ := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D) :=
    dmFiniteTypeProperStacks.pointsTopology D
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let j : StackInGroupoids.Hom V.W.toStack Y.X := (V.W.inclusionOver Y).left
  have hcomp := (stackPointsMap_comp_of_iso r j (f.vcomp j) e).trans
    (stackPointsMap_comp_of_iso f j (f.vcomp j) (Iso.refl _)).symm
  have hinj := stackPointsMap_injective_of_fullyFaithful j
    (fun U => closedSubstack_inclusionOver_fullyFaithful Y V.W (op U))
  obtain ⟨g, hg, hrep⟩ := stackPoints_map_continuous r
  have hrange : DenseRange g := by
    apply Dense.mono _ hd
    rintro _ ⟨a, rfl⟩
    exact ⟨Quot.mk _ a, hrep a⟩
  have heq : g = stackPointsMap f := by
    funext y
    refine Eq.trans ?_ (hinj (congrFun hcomp y))
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    exact (hrep a).trans (stackPointsMap_mk r a.S a.isSpecOfField a.x).symm
  have hpoint : g (dmFiniteTypeProperStacks.pointOfScheme D T t x) =
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T (t.vcomp f) x :=
    (congrFun heq _).trans (stackPointsMap_ofScheme_comp t f x)
  exact hpoint ▸ isGenericPoint_map_of_denseRange hg hrange hx

/-- A divisor lying over the generic point of the target has zero coefficient
in the normalized divisor of a pulled-back rational section. -/
theorem normalizedDivisor_coeff_zero_over_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X Y : StackOver B} (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) F)
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (s : rationalSection V.W.toStack F)
    (hs : s ≠ zeroRationalSection V.W.toStack F)
    (hsPull : rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack _)
    (a : normalizationDatum X W) (d : ℤ)
    (i : {D : IntegralClosedSubstack a.source //
      D.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (hgen : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) i.val.W.toStack)
      (x : T), @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology i.val.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme i.val.W.toStack T t x) Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (t.vcomp (((i.val.W.inclusionOver a.source).left.vcomp a.nu.left).vcomp φ)) x)
        Set.univ) :
    firstChernNormalizedDivisor X W hWDM _
      (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF) _ hsPull a d i = 0 := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let S := a.source.X
  let L := rationalSectionPullbackTarget φ hWDM hVDM F
  let w : rationalSection W.W.toStack L :=
    rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s
  -- Keep the normalization map abstract when working with the iterated pullback.
  obtain ⟨ν, hν, g, hg, hg', hd, hz⟩ :
      ∃ (ν : StackInGroupoids.Hom a.source.X W.W.toStack) (_ : ν = a.nu.left)
      (g : dmFiniteTypeProperStacks.points a.source.X → dmFiniteTypeProperStacks.points W.W.toStack)
      (hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) g)
      (hg' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (x : T),
        g (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T (t.vcomp ν) x)
      (hd : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (g ⁻¹' A)),
      rationalSectionPullback ν a.sourceWhole.isDeligneMumford hWDM L g hg hg' hd w ≠
        zeroRationalSection a.source.X _ := by
    let pts := points_map_continuous_existsUnique
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
    let g := pts.choose
    let hg := pts.choose_spec.1.1
    let hg' := pts.choose_spec.1.2
    let hd := fun A ho he => normalization_points_dense_preimage X W a g hg hg' A ho he
    refine ⟨a.nu.left, rfl, g, hg, hg', hd, ?_⟩
    exact normalization_rationalSectionPullback_ne_zero X W a hWDM L g hg hg' hd w hsPull
  let M := rationalSectionPullbackTarget ν a.sourceWhole.isDeligneMumford hWDM L
  let z := rationalSectionPullback ν a.sourceWhole.isDeligneMumford hWDM L g hg hg' hd w
  let hL := isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF
  let hM := isInvertible_rationalSectionPullbackTarget ν a.sourceWhole.isDeligneMumford hWDM L hL
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X W a i.val
  obtain ⟨T, t, x, hx, -⟩ := c.hGeneric
  let b : StackInGroupoids.Hom (schemeStack T) S :=
    t.vcomp (i.val.W.inclusionOver a.source).left
  let y := dmFiniteTypeProperStacks.pointOfScheme S T b x
  have hy : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (fPts (g y)) Set.univ := by
    let j : StackInGroupoids.Hom i.val.W.toStack S := (i.val.W.inclusionOver a.source).left
    have heq : fPts (g y) = dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
        (t.vcomp ((j.vcomp ν).vcomp φ)) x := by
      refine ((congrArg fPts (hg' T b x)).trans (hfPtsEq T (b.vcomp ν) x)).trans ?_
      exact (pointOfScheme_eq_quot_public ((b.vcomp ν).vcomp φ) x).trans
        (pointOfScheme_eq_quot_public (t.vcomp ((j.vcomp ν).vcomp φ)) x).symm
    rw [heq, hν]
    exact hgen T t x hx
  obtain ⟨r, hr⟩ : ∃ r : rationalSectionRepresentative V.W.toStack F, rationalSection.mk r = s := by
    exact rationalSection.inductionOn s (motive := fun v => ∃ r, rationalSection.mk r = v)
      (fun r => ⟨r, rfl⟩)
  obtain ⟨U, q, hq, hU, ⟨u⟩, hopen, hframe⟩ :=
    exists_rationalSection_frame_chart V hVDM F r (fun h => hs (hr.symm.trans h))
  have hu : fPts (g y) ∈ Set.range (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q) :=
    (hy.mem_open_set_iff hopen).mpr
      ⟨dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U q u, Set.mem_univ _, ⟨u, rfl⟩⟩
  obtain ⟨rw', P, p, hp, yp, hP, hrw, hyp, hpframe⟩ :=
    exists_pointed_pullback_frame φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense r
      U q hq hU hframe s hr (g y) hu
  obtain ⟨rs, Q, v, hv, yq, hQ, hrs, hyq, hvframe⟩ :=
    exists_pointed_pullback_frame ν
      a.sourceWhole.isDeligneMumford hWDM L g hg hg' hd rw'
      P p hp hP hpframe w hrw y ⟨yp, hyp⟩
  rw [firstChernNormalizedDivisor_eq_sectionDivisor_of_eq X W hWDM L hL w hsPull a d
    ν hν g hg hg' hd hM hz]
  refine (@IntegralSubstack.sectionDivisor_apply _ _ _ _ X W a M hM z hz d i).trans ?_
  apply Int.cast_eq_zero.mpr
  exact @sectionOrder_zero_of_pointed_frame _ _ _ _ X W a M hM z hz rs hrs i.val
    T t x hx Q v hv yq hyq hQ hvframe

/-- Contracted-image vanishing at the cycle level: if `p : X ⟶ Y` is proper, `W` is an integral
closed substack of `X` of dimension `m ≥ 0` whose reduced image `V` in `Y` via a proper dominant
morphism `factor : W ⟶ V` has dimension different from `m`, then for any invertible sheaf `F` on
`V`, any nonzero rational section `s` of `F`, and any normalization `aW` of `W`, pushing forward
the degree-`(m - 1)` normalized section divisor of `factor^* s` along `p ∘ i_W ∘ aW.nu` vanishes
in `Z_{m-1}(Y)_ℚ`. -/
@[blueprint "section_divisor_pullback_contracted_eq_zero"]
theorem sectionDivisor_pullback_contracted_eq_zero
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (m : ℤ)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension ≠ WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (F : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) F)
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (hφ : φ = factor.left)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (s : rationalSection V.W.toStack F)
    (hs : s ≠ zeroRationalSection V.W.toStack F)
    (hsPull : rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack _)
    (aW : normalizationDatum X W) :
    cyclePushforward hX hY p hp (m - 1)
      (cyclePushforward
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated, aW.sourceWhole.isFiniteType⟩
        hX
        (show aW.source.toOver ⟶ X.toOver from aW.nu ≫ ClosedSubstack.inclusionOver X W.W)
        (normalization_pushforward_proper X W aW)
        (m - 1)
        (firstChernNormalizedDivisor X W hWDM _
          (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
          _ hsPull aW (m - 1))) = 0 := by
  classical
  let hS : IsDeligneMumford aW.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack aW.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack aW.source :=
    ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
    aW.sourceWhole.isFiniteType⟩
  let q : StackOver.Hom aW.source Y :=
    (show aW.source.toOver ⟶ X.toOver from aW.nu ≫ ClosedSubstack.inclusionOver X W.W) ≫ p
  have hq : IsProperMorphismDMStacks hS hY q :=
    dmStackProperComposition hS hX hY _ p (normalization_pushforward_proper X W aW) hp
  have hcomp := (properCyclePushforwardFunctoriality aW.source hS (m - 1)).2 X Y hX hY
    _ p (normalization_pushforward_proper X W aW) hp hq
  refine (LinearMap.congr_fun hcomp _).symm.trans ?_
  ext t
  simp only [Finsupp.zero_apply]
  by_cases htV : t.1 = V
  · let z := firstChernNormalizedDivisor X W hWDM _
        (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
        _ hsPull aW (m - 1)
    change (cyclePushforward hS hY q hq (m - 1) z) t = 0
    have hvan : ∀ i : {D : IntegralClosedSubstack aW.source //
        D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1},
        (cyclePushforward hS hY q hq (m - 1) (Finsupp.single i (z i))) t = 0 := by
      intro i
      obtain ⟨V_D, r_D, d₀, hproperD, hcommD, hdenseD, hCoarseD, hEqD, hZeroD⟩ :=
        cyclePushforward_single_spec hS hY q hq (m - 1) i
      by_cases hdimD : V_D.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1
      · have hscale : (cyclePushforward hS hY q hq (m - 1) (Finsupp.single i (z i))) t =
            (z i) * ((cyclePushforward hS hY q hq (m - 1) (Finsupp.single i 1)) t) := by
          rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [hscale, hEqD hdimD]
        by_cases hVDt : (⟨V_D, hdimD⟩ : {T : IntegralClosedSubstack Y //
            T.dimension = WithBot.some (Int.toNat (m - 1) : ℕ∞) ∧ 0 ≤ m - 1}) = t
        · have hVDV : V_D = V := (Subtype.ext_iff.mp hVDt).trans htV
          have hz : z i = 0 := by
            subst V_D
            subst φ
            obtain ⟨e⟩ := supportInImageFactorizationIso W V aW p factor hcomm i.val
            obtain ⟨eD⟩ := hcommD
            refine normalizedDivisor_coeff_zero_over_generic W V F hF hWDM hVDM factor.left
              fPts hfPts hfPtsEq hPullDense s hs hsPull aW (m - 1) i ?_
            intro T tD x hx
            exact generic_of_dense_factorization V r_D.left
              (((i.val.W.inclusionOver aW.source).left.vcomp aW.nu.left).vcomp factor.left)
              (eD ≪≫ e.symm) hdenseD T tD x hx
          simp [hz]
        · rw [Finsupp.single_apply, ite_eq_right hVDt, mul_zero]
      · rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, hZeroD hdimD]
        simp
    rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => hvan i
  · have hW' : W.dimension =
        if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥ := by
      simpa [hm] using hWdim
    have hV' : V.dimension ≠
        if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥ := by
      simpa [hm] using hVdim
    exact pushforward_normalization_coeff_eq_zero_of_ne_image hX hY p hp (m - 1) W hW' aW V
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) factor hfactor hcomm hdense hq hV'
      _ t htV

end HodgeAtoms.Stack
