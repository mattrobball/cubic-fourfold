module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_weight_zero_morphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.resolvedMoving_negativeCoefficient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_range
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient.degree_zero.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.component_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.component_geometry
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.component_chern_cap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_chern_cap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.component_vanishing

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))

/-- Before character localization, moving pullback caps the fixed virtual class by the
top Chern class of the degree-one moving bundle on every rank locus. -/
@[blueprint "moving_pullback_cone_comparison"]
theorem movingPullbackConeComparison {k : Type} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (x : (equivariantChowTotalModule D.ambient : Type _))
    (y : (equivariantChowTotalModule D.fixed : Type _))
    (hx : ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent x)
    (hy : FixedTruncatedVirtualClass R y) :
    ∃ N₁, IsDescendedMovingCoefficient R (-1) N₁ ∧
      let L := equivariantRankLocus D.fixed N₁
      let push := fun s => equivariantChowTotalMap (L s).locus D.fixed id
        (equivariantChowPushforward (L s).locus D.fixed (L s).inclusion (L s).proper)
      ∃ z : ⨁ s : ℕ, (equivariantChowTotalModule (L s).locus : Type _),
        DirectSum.toModule ℚ ℕ _ push z = y ∧
        movingVirtualPullback R x = DirectSum.toModule ℚ ℕ _ (fun s =>
          let F := (L s).locus
          let N := stackFiniteLocallyFree_pullback (equivariantQuotientMap F D.fixed (L s).inclusion) N₁
          let c := equivariantChowChernClass F N s
          (push s).comp (equivariantOpCap F ⟨c.val, equivariantOperationalChowClass_mem_ring F s c⟩)) z := by
  classical
  obtain ⟨N₁, hN₁⟩ := resolvedMoving_negativeCoefficient R
  refine ⟨N₁, hN₁, ?_⟩
  -- The component presentations of `x` and `y`.
  obtain ⟨I, Z, g, hgp, vX, zX, hI, hginc, hgres, rfl⟩ := hx.exists_component
  rw [fixedTruncatedVirtualClass_iff_arrow] at hy
  obtain ⟨C, d, hd, hyc⟩ := hy
  obtain ⟨J, Y, b, hbp, vF, zF, hJ, hbinc, hbres, rfl⟩ := hyc.exists_component
  let N₀ : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X :=
    (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
  let q : StackConormalSurjection
      (equivariantQuotientMap D.fixed D.ambient D.equivariantInclusion) N₀ :=
    (descendedMovingBundleChoice R).conormal
  have hN₀ : IsDescendedMovingCoefficient R 0 N₀ :=
    isDescendedMovingCoefficient_bundle R (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R)
  -- Ranks and restrictions on the components of the fixed stack.
  choose s₀ hs₀ using fun c => exists_rank_on_component (b c) c (hbinc c) N₀
  choose s₁ hs₁ using fun c => exists_rank_on_component (b c) c (hbinc c) N₁
  choose q' hq' using fun c =>
    exists_isRestriction_component D.equivariantInclusion D.inclusion.closed q (b c) c (hbinc c)
  choose p hp using fun c =>
    exists_component_containing_range (b c) c (hbinc c) (b c ≫ D.equivariantInclusion)
  -- Every fixed component class comes from its rank locus.
  choose u hu using fun c => equivariantChowPushforward_range_rankLocus (Y c) D.fixed (b c) (hbp c)
    N₁ (s₁ c) (hs₁ c) (vF c) (zF c)
  refine ⟨∑ c ∈ J, DirectSum.lof ℚ ℕ
      (fun s => (equivariantChowTotalModule (equivariantRankLocus D.fixed N₁ s).locus : Type _))
      (s₁ c) (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup
        (equivariantRankLocus D.fixed N₁ (s₁ c)).locus j) (vF c) (u c)), ?_, ?_⟩
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DirectSum.toModule_lof]
    exact (equivariantChowTotalMap_lof _ _ id _ (vF c) (u c)).trans
      (congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup D.fixed j) (vF c)) (hu c))
  · have hterm : ∀ j ∈ I, movingVirtualPullback R
        (DirectSum.lof ℚ ℤ (fun n => EquivariantChowGroup D.ambient n) (vX j)
          (equivariantChowPushforward (Z j) D.ambient (g j) (hgp j) (vX j) (zX j))) =
        ∑ c ∈ J, if p c = j then
          equivariantChowTotalMap (Y c) D.fixed id
            (equivariantChowPushforward (Y c) D.fixed (b c) (hbp c))
            (equivariantOpCap (Y c) ⟨(equivariantChowChernClass (Y c)
                (stackFiniteLocallyFree_pullback (equivariantQuotientMap (Y c) D.fixed (b c)) N₁)
                (s₁ c)).val,
              equivariantOperationalChowClass_mem_ring (Y c) (s₁ c) (equivariantChowChernClass (Y c)
                (stackFiniteLocallyFree_pullback (equivariantQuotientMap (Y c) D.fixed (b c)) N₁)
                (s₁ c))⟩
              (DirectSum.lof ℚ ℤ (fun n => EquivariantChowGroup (Y c) n) (vF c) (zF c)))
          else 0 := by
      intro j _
      rw [movingVirtualPullback_eq_conormal]
      refine (conormalSurjectionTotalPullback_lof_eq_sum_components D.equivariantInclusion
        D.inclusion.closed q J hJ Y b hbinc hbp s₀ hs₀ q' hq' (vX j) _).trans
        (Finset.sum_congr rfl fun c _ => ?_)
      refine (equivariantChowTotalMap_lof (Y c) D.fixed id
        (equivariantChowPushforward (Y c) D.fixed (b c) (hbp c)) (vX j - (s₀ c : ℤ)) _).symm.trans ?_
      by_cases h : p c = j
      · rw [ite_eq_left h]
        subst h
        refine congrArg _ ?_
        refine movingPullback_component_eq_chernCap R N₀ N₁ hN₀ hN₁ C d hd (Y c) (b c) c (hbinc c)
          (vF c) (zF c) (hbres c) (Z (p c)) (g (p c)) (p c) (hginc (p c)) (hgp (p c)) ?_
          (vX (p c)) (zX (p c)) (hgres (p c)) (q' c) (s₀ c) (s₁ c) (hs₀ c) (hs₁ c)
        exact (hp c).trans (isStackConnectedComponentInclusion_range_eq (hginc (p c))).ge
      · rw [ite_eq_right h]
        refine (congrArg _ (congrArg _ (conormalSurjectionPullback_push_eq_zero_of_component
          (b c ≫ D.equivariantInclusion) _ (q' c) (s₀ c) (hs₀ c) (g j)
          (isStackConnectedComponentInclusion_isClosedImmersion (hginc j)) (hgp j) ?_
          (vX j) (zX j)))).trans ((congrArg _ (map_zero _)).trans (map_zero _))
        rw [isStackConnectedComponentInclusion_range_eq (hginc j)]
        refine Set.disjoint_left.mpr fun x hx hx' => h ((hp c hx).symm.trans hx')
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq I (p c), ite_eq_left (hI (p c)), DirectSum.toModule_lof]
    refine (totalMap_chernCap_pullback (b c) (hbp c) N₁ (s₁ c) _).trans ?_
    refine Eq.trans (congrArg _ ?_) (totalMap_chernCap_pullback
      (equivariantRankLocus D.fixed N₁ (s₁ c)).inclusion
      (equivariantRankLocus D.fixed N₁ (s₁ c)).proper N₁ (s₁ c) _).symm
    refine (equivariantChowTotalMap_lof (Y c) D.fixed id _ (vF c) (zF c)).trans
      (Eq.trans ?_ (equivariantChowTotalMap_lof _ D.fixed id _ (vF c) (u c)).symm)
    exact congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup D.fixed j) (vF c)) (hu c).symm

end HodgeAtoms
