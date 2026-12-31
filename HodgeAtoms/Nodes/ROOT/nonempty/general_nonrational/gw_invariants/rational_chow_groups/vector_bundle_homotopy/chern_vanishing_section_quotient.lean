module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_rank_zero_chow_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_section_cartesian_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_trivial_unit_chern

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nowhere-vanishing section reduces the top Chern operation to that of a bundle of rank one
less. At rank zero the operation vanishes. -/
@[blueprint "chern_vanishing_section_quotient"]
theorem chernVanishingSectionQuotient
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ) :
    (r = 0 → ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
      chernOperationsDMStacks Y hY F r hF r m γ = 0) ∧
    (1 ≤ r → ∃ (Q : StackFiniteLocallyFreeModule Y.X)
      (hQ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (Q.pullback x).rank t = r - 1),
      ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
        chernOperationsDMStacks Y hY F r hF r m γ =
          chernOperationsDMStacks Y hY Q (r - 1) hQ r m γ) := by
  refine ⟨fun hr0 m γ => ?_, fun hr => ?_⟩
  · have hγ : γ = 0 :=
      chernVanishingRankZeroChowVanishes Y hY F r hF hlf ξ hξ hr0 m γ
    rw [hγ]
    exact map_zero _
  · obtain ⟨Q, hQ, f, g, w, hw⟩ :=
      chernVanishingSectionCartesianQuotient Y hY F r hF hlf ξ hξ hr
    refine ⟨Q, hQ, fun m γ => ?_⟩
    have hU : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_unit Y.X).pullback x).rank t = 1 := by
      intro x t
      change ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base)).rank t = 1
      rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply]
    obtain ⟨hU0, hUpos⟩ := chernVanishingTrivialUnitChern Y hY hU
    have hTotal := ((chernOperations_whitney Y hY).2
      (stackFiniteLocallyFree_unit Y.X) F Q 1 r (r - 1) hU hF hQ f g w hw).1 r
    -- The `(m - r)`-component of a `lof` at an index propositionally equal to `m - r`.
    have key : ∀ (d : ℤ) (hd : d = m - (r : ℤ)) (x : rationalChowGroup Y.X d),
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) d x) =
        cast (congrArg (rationalChowGroup Y.X) hd) x := by
      intro d hd x
      subst hd
      simp
    have hterm : ∀ p ∈ Finset.antidiagonal r,
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))
          ((chernOperationTotal Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU p.1 *
            chernOperationTotal Y hY Q (r - 1) hQ p.2)
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
          if p = (0, r) then chernOperationsDMStacks Y hY Q (r - 1) hQ r m γ else 0 := by
      intro p hp
      obtain ⟨i, j⟩ := p
      rw [Finset.mem_antidiagonal] at hp
      have hidx : (m - (j : ℤ)) - (i : ℤ) = m - (r : ℤ) := by
        have hcast : ((i + j : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hp
        push_cast at hcast
        omega
      have hcomp :
          DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))
            ((chernOperationTotal Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU i *
              chernOperationTotal Y hY Q (r - 1) hQ j)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
          cast (congrArg (rationalChowGroup Y.X) hidx)
            (chernOperationsDMStacks Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU i
              (m - (j : ℤ)) (chernOperationsDMStacks Y hY Q (r - 1) hQ j m γ)) := by
        rw [Module.End.mul_apply,
          chernOperationTotal_lof Y hY Q (r - 1) hQ j m γ,
          chernOperationTotal_lof Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU i
            (m - (j : ℤ)) _]
        exact key _ hidx _
      rw [hcomp]
      by_cases hi : i = 0
      · subst hi
        have hj : j = r := by omega
        subst hj
        rw [if_pos rfl]
        exact hU0 _ _
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
        rw [if_neg (fun h => hi (congrArg Prod.fst h))]
        rw [hUpos i _ _ hi1]
        have hz : ∀ (d : ℤ) (hd : d = m - (r : ℤ)),
            cast (congrArg (rationalChowGroup Y.X) hd) (0 : rationalChowGroup Y.X d) = 0 := by
          intro d hd
          subst hd
          rfl
        exact hz _ hidx
    have happly :
        chernOperationTotal Y hY F r hF r
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
          ∑ p ∈ Finset.antidiagonal r,
            (chernOperationTotal Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU p.1 *
              chernOperationTotal Y hY Q (r - 1) hQ p.2)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) := by
      rw [hTotal]
      simp [LinearMap.sum_apply]
    have hL :
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))
          (chernOperationTotal Y hY F r hF r
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
          chernOperationsDMStacks Y hY F r hF r m γ := by
      rw [chernOperationTotal_lof]
      simp
    have hR :
        DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))
          (∑ p ∈ Finset.antidiagonal r,
            (chernOperationTotal Y hY (stackFiniteLocallyFree_unit Y.X) 1 hU p.1 *
              chernOperationTotal Y hY Q (r - 1) hQ p.2)
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) =
          chernOperationsDMStacks Y hY Q (r - 1) hQ r m γ := by
      rw [map_sum]
      rw [Finset.sum_eq_single (0, r)]
      · have := hterm (0, r) (by simp)
        simpa using this
      · intro p hp hpne
        rw [hterm p hp]
        simp [hpne]
      · intro hmem
        simp at hmem
    have hEq := congrArg
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (r : ℤ))) happly
    rw [hL, hR] at hEq
    exact hEq

end HodgeAtoms.Stack
