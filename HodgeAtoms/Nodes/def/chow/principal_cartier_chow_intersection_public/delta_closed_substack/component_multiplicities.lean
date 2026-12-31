module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.scheme_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range

/-! # The multiplicities of the components of a closed substack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- Let all points of an étale atlas `A` of a closed substack `F` have dimension at most `k`. The
coefficients of the fundamental cycle of `F` are integers, its components are contained in `F`, and
at every point of dimension `k` the local length of `A` is the sum of the coefficients of the
components which contain the point below. -/
theorem exists_component_multiplicities {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) (F : ClosedSubstack X.X)
    {A : Scheme.{u}} [IsLocallyNoetherian A]
    (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
    (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA]
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (k : ℤ) (hk : 0 ≤ k) (hdim : ∀ a : A, dimAt[pA] a ≤ k)
    (hF : ∀ V : IntegralClosedSubstack X, V.W ≤ F →
      (∀ Y : IntegralClosedSubstack X, Y.W ≤ F → V.W ≤ Y.W → Y.W ≤ V.W) →
      V.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k)
    (hα : α = (closedSubstackFundamentalCycle_existsUnique X hX F k).exists.choose) :
    (∀ V ∈ α.support, V.1.W ≤ F) ∧
    ∃ m : α.support → ℤ, (∀ V : α.support, α V.1 = m V) ∧
      ∀ a : A, dimAt[pA] a = k →
        SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a =
          ∑ V : α.support, m V * (open Classical in
            if StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
              Set.range (ClosedSubstack.pointsMap V.1.1.W) then 1 else 0) := by
  classical
  have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
  have hspec : IsClosedSubstackFundamentalCycle X hX F k α := by
    rw [hα]
    exact (closedSubstackFundamentalCycle_existsUnique X hX F k).exists.choose_spec
  have hmax : ∀ V ∈ α.support, V.1.W ≤ F ∧
      ∀ Y : IntegralClosedSubstack X, Y.W ≤ F → V.1.W ≤ Y.W → Y.W ≤ V.1.W := by
    intro V hV
    by_contra h
    exact Finsupp.mem_support_iff.mp hV ((hspec V).2 h)
  have hlen : ∀ (V : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}), V.1.W ≤ F →
      ∀ a : A, dimAt[pA] a = k →
        StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
          Set.range (ClosedSubstack.pointsMap V.1.W) →
        α V = ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ) : ℚ) := by
    intro V hVF a ha haV
    rw [hα]
    exact (fundamentalCycle_eq_length_of_dimension hX F p pA hpE hpS k hdim V hVF a ha haV).1
  have hint : ∀ V : α.support, ∃ n : ℤ, α V.1 = n := by
    intro V
    obtain ⟨-, a, ha, hcl⟩ := exists_point_of_dimension_eq hX F p pA hpE hpS k.toNat
      (fun a => (hdim a).trans hkn.ge) V.1.1 (hmax V.1 V.2).1 V.1.2.1
    exact ⟨_, hlen V.1 (hmax V.1 V.2).1 a (ha.trans hkn) (hcl ▸ subset_closure rfl)⟩
  choose m hm using hint
  refine ⟨fun V hV => (hmax V hV).1, m, hm, fun a ha => ?_⟩
  have hgen : a ∈ genericPoints A :=
    mem_genericPoints_of_relativeDimension_le pA a fun y _ => (hdim y).trans ha.ge
  obtain ⟨V₀, hV₀F, hV₀max, hcl⟩ := exists_component_of_genericPoint hX F p pA hpE hpS a hgen
  let V : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := ⟨V₀, hF V₀ hV₀F hV₀max, hk⟩
  have haV : StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
      Set.range (ClosedSubstack.pointsMap V₀.W) := hcl ▸ subset_closure rfl
  have hVa := hlen V hV₀F a ha haV
  have huniq : ∀ V' : α.support,
      StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
        Set.range (ClosedSubstack.pointsMap V'.1.1.W) → V'.1 = V := by
    intro V' h
    have h₁ : V₀.W ≤ V'.1.1.W := by
      refine integralClosedSubstack_le_of_range_points_subset V₀ V'.1.1.W ?_
      rw [← hcl]
      exact closure_minimal (Set.singleton_subset_iff.mpr h)
        (ClosedSubstack.pointsMap_isClosed_range V'.1.1.W)
    exact Subtype.ext (integralClosedSubstack_eq_of_W_eq
      (le_antisymm (hV₀max V'.1.1 (hmax V'.1 V'.2).1 h₁) h₁))
  by_cases hV : V ∈ α.support
  · rw [Finset.sum_eq_single (⟨V, hV⟩ : α.support)]
    · rw [ite_eq_left haV, mul_one]
      exact Int.cast_injective (α := ℚ) (hVa.symm.trans (hm ⟨V, hV⟩))
    · intro V' _ hne
      rw [ite_eq_right fun h => hne (Subtype.ext (huniq V' h)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · have h0 : α V = 0 := Finsupp.notMem_support_iff.mp hV
      exact Int.cast_injective (α := ℚ) ((hVa.symm.trans h0).trans Int.cast_zero.symm)
    · intro V' _
      rw [ite_eq_right fun h => hV (huniq V' h ▸ V'.2), mul_zero]

end HodgeAtoms.Stack
