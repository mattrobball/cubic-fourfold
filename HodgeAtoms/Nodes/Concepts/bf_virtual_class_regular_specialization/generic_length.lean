module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.orders_back
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_dim_cycle
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.single_generator_point_coefficient

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

variable {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)

/-- The point coefficient at the generic point of an integral closed substack
is its original basis coefficient. -/
theorem regularSpecialization_basisCoefficient (d : ℤ)
    (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (ξ : StackPoints X.X) (hξ : closure {ξ} = Set.range (ClosedSubstack.pointsMap W.val.W)) :
    rationalCyclePointCoefficient ξ ((rationalCycleBasisComparison X hX d).choose z) = z W := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => rw [map_add, map_add, h, h', Finsupp.add_apply]
  | single V c =>
    obtain ⟨T, t, ht, hs⟩ := V.val.etaleAtlas_exists
    obtain ⟨η, α, he, hu, ha, hb⟩ :=
      (rationalCycleBasisComparison X hX d).choose_spec V T t ht hs
    have hη := he.trans (cartier_range_ofScheme_atlas X V.val.W t ht hs)
    have iff : ξ = η ↔ V = W := by
      constructor
      · intro h
        have eq := hη.symm.trans (h ▸ hξ : closure {η} = _)
        exact Subtype.ext (integralClosedSubstack_eq_of_W_eq (le_antisymm
          (integralClosedSubstack_le_of_range_points_subset V.val W.val.W eq.subset)
          (integralClosedSubstack_le_of_range_points_subset W.val V.val.W eq.symm.subset)))
      · rintro rfl
        exact hu ξ (hξ.trans hη.symm)
    rw [rationalCyclePointCoefficient_singleGenerator hX d _ V η α hb ha ξ c,
      Finsupp.single_apply, if_congr iff rfl rfl]

/-- At a generic point of an étale atlas of a closed substack, its fundamental
cycle has the local length as point coefficient in the degree of the image. -/
theorem regularSpecialization_genericLength (F : ClosedSubstack X.X)
    {A : Scheme.{u}} [IsLocallyNoetherian A]
    (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
    (pA : A ⟶ Spec (.of K)) [LocallyOfFiniteType pA]
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (a : A) (ha : a ∈ genericPoints A) (d : ℤ) :
    let ξ := StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a
    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = d) →
    rationalCyclePointCoefficient ξ ((rationalCycleBasisComparison X hX d).choose
      (closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose) =
      ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ) : ℚ) := by
  intro ξ hξ
  obtain ⟨V, hVF, hmax, hcl⟩ := exists_component_of_genericPoint hX F p pA hpE hpS a ha
  have hd : 0 ≤ d := by obtain ⟨m, _, rfl⟩ := hξ; exact Int.natCast_nonneg _
  obtain ⟨W, T, t, hw, ht, hs, he⟩ := (pointHeight_iff_substackDimension X hX d ξ).mp hξ
  have eq := (he.trans (cartier_range_ofScheme_atlas X W.W t ht hs)).symm.trans hcl
  have hWV : W = V := integralClosedSubstack_eq_of_W_eq (le_antisymm
    (integralClosedSubstack_le_of_range_points_subset W V.W eq.subset)
    (integralClosedSubstack_le_of_range_points_subset V W.W eq.symm.subset))
  subst W
  rw [ite_eq_left hd] at hw
  let Z : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} := ⟨V, hw, hd⟩
  refine (regularSpecialization_basisCoefficient hX d _ Z ξ hcl).trans ?_
  obtain ⟨J, i, q, hi, hJ, hqE, hqS, -, hpt, hmem, -, -⟩ :=
    exists_component_atlas F p pA hpE hpS V hVF
  obtain ⟨j, hja⟩ := hmem a (hcl ▸ subset_closure rfl)
  subst a
  have hj : j ∈ genericPoints J := cartier_mem_genericPoints_of_finite i j ha
  exact cartier_fundamentalCycle_eq_length_of_atlas hX F d Z ⟨hVF, hmax⟩ A inferInstance p hpE hpS
    (i.base j) ha ⟨J, q, j, closure_pointOfScheme_eq_univ_of_genericPoint V q hqE hqS j hj, hpt j⟩

end HodgeAtoms.Stack
