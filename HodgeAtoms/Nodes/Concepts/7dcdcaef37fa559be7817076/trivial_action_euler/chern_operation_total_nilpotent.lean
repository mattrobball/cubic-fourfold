module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On a separated finite-type Deligne–Mumford stack over a field, the rational Chow
group of degree `a` is a subsingleton when there are no integral closed substacks of
dimension `Int.toNat a` (for `a >= 0`): the evaluation on generators is zero. -/
theorem rationalChowGroup_subsingleton_of_forall_dimension_ne
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (a : ℤ)
    (h : ∀ T : IntegralClosedSubstack X,
      T.dimension = WithBot.some (Int.toNat a : ℕ∞) → 0 ≤ a → False) :
    Subsingleton (rationalChowGroup X.X a) := by
  have hzero : (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a) = 0 := by
    apply rationalChowGroup_linearMap_ext hX a
    intro T
    exact (h T.1 T.2.1 T.2.2).elim
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have := LinearMap.congr_fun hzero x
    simpa using this
  have hy : y = 0 := by
    have := LinearMap.congr_fun hzero y
    simpa using this
  rw [hx, hy]

/-- On a separated finite-type Deligne–Mumford stack over a field, capping with a
positive-degree Chern class of a constant-rank bundle is nilpotent on the total
rational Chow group: the exponent only depends on the dimension bound of integral
closed substacks. -/
theorem chernOperationTotal_isNilpotent
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) (hj : 1 ≤ j) :
    IsNilpotent (chernOperationTotal Y hY F r hF j) := by
  classical
  obtain ⟨n, hn⟩ := exists_integralClosedSubstack_dimension_le Y hY
  refine ⟨n + 1, ?_⟩
  let op := chernOperationTotal Y hY F r hF j
  have hpow : ∀ (N : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      ∃ z : rationalChowGroup Y.X (m - (N : ℤ) * (j : ℤ)),
        (op ^ N) (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
            (m - (N : ℤ) * (j : ℤ)) z := by
    intro N
    induction N with
    | zero =>
        intro m γ
        have heq : m = m - (0 : ℕ) * (j : ℤ) := by ring
        refine ⟨cast (congrArg (rationalChowGroup Y.X) heq) γ, ?_⟩
        rw [pow_zero]
        change DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ =
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
            (m - (0 : ℕ) * (j : ℤ)) (cast (congrArg (rationalChowGroup Y.X) heq) γ)
        exact (lof_cast_rationalChowGroup heq γ).symm
    | succ N ih =>
        intro m γ
        obtain ⟨z, hz⟩ := ih m γ
        have heq : m - ((N : ℤ) * (j : ℤ)) - (j : ℤ) =
            m - ((N + 1 : ℕ) : ℤ) * (j : ℤ) := by push_cast; ring
        refine ⟨cast (congrArg (rationalChowGroup Y.X) heq)
            (chernOperationsDMStacks Y hY F r hF j
              (m - (N : ℤ) * (j : ℤ)) z), ?_⟩
        rw [pow_succ']
        change op ((op ^ N)
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) = _
        rw [hz]
        rw [chernOperationTotal_lof]
        exact (lof_cast_rationalChowGroup heq _).symm
  apply DirectSum.linearMap_ext ℚ
  intro m
  apply LinearMap.ext
  intro γ
  change (op ^ (n + 1))
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) = 0
  by_cases hm : (n : ℤ) < m
  · have hsub : Subsingleton (rationalChowGroup Y.X m) := by
      apply rationalChowGroup_subsingleton_of_forall_dimension_ne hY m
      intro T hT h0
      have hle := hn T
      have h1 : Int.toNat m ≤ n := by
        exact_mod_cast (hT ▸ hle)
      have hmle : m ≤ (n : ℤ) := by
        have h2 : (m.toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
        rwa [Int.toNat_of_nonneg h0] at h2
      omega
    have hγ : γ = 0 := Subsingleton.elim γ 0
    rw [hγ, map_zero, map_zero]
  · have hneg : m - (((n + 1 : ℕ) : ℤ)) * (j : ℤ) < 0 := by
      have hmle : m ≤ (n : ℤ) := by omega
      have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
      have hmul : ((n + 1 : ℕ) : ℤ) * (j : ℤ) ≥ (n : ℤ) + 1 := by
        have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
        have hnj : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [hnj]
        nlinarith
      nlinarith
    obtain ⟨z, hz⟩ := hpow (n + 1) m γ
    rw [hz]
    have hz0 : z = 0 :=
      @Subsingleton.elim _ (rationalChowGroup_subsingleton_of_neg Y.X _ hneg) z 0
    rw [hz0, map_zero]

end HodgeAtoms.Stack

