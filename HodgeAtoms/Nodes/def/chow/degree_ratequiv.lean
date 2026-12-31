module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.principal_divisor_degree_zero
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Rationally trivial zero-cycles on a proper scheme have degree zero (Stacks 0AZ1)

Let `k` be a field and `P` a scheme proper over `k`. A zero-cycle on `P` rationally equivalent to
zero is a locally finite sum `Σ_j (i_j)_* div(r_j)` over integral closed subschemes `W_j` of
dimension one with nonzero rational functions `r_j`. Since `P` is quasi-compact, the family is
finite; pushforward along `i_j` keeps degrees, and each `W_j` is an integral curve proper over
`k`, on which `deg div(r_j) = 0` by Stacks 02RU
(`HodgeAtoms.AlgebraicCycle.degree_div_eq_zero`). Hence the degree vanishes, and the degree of
zero-cycles descends to `CH_0(P)` (Stacks, Lemma 42.41.2, tag 0AZ1).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/Degrees/ZeroCycleDegree.lean
(`Stacks.Chow.cycleDegree_eq_zero_of_mem_rationalEquivalences`), Apache-2.0. Their proof goes
through the factorization of proper pushforward through rational equivalence (02S2); here, as for
a field base only curves occur, the curve lemma 02RU is applied to each member of the family.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Stacks 0AZ1.** Let `k` be a field and `P` a scheme proper over `k`. Every zero-cycle on `P`
rationally equivalent to zero has degree zero: `Σ_x n_x [κ(x) : k] = 0`. -/
@[blueprint "def.chow.degree_ratequiv", stacks 0AZ1]
theorem cyclesDegree_eq_zero_of_mem_ratEquiv (k : Type u) [Field k] {P : Scheme.{u}}
    [P.Over (Spec (.of k))] [IsProper (P ↘ Spec (.of k))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
    haveI : CompactSpace P := (quasiCompact_iff_compactSpace (P ↘ Spec (.of k))).mp inferInstance
    ∀ α ∈ RatEquiv P 0, cyclesDegree k P α = 0 := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
  have : CompactSpace P := (quasiCompact_iff_compactSpace (P ↘ Spec (.of k))).mp inferInstance
  intro α hα
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  -- The family is finite: its members are nonempty and locally finite on a compact space.
  have hfin : Finite F.ι := by
    have h := F.locallyFinite.finite_nonempty_of_compact
    have : {j | (Set.range (F.i j)).Nonempty} = Set.univ :=
      Set.eq_univ_of_forall fun j ↦ Set.range_nonempty (F.i j)
    rw [this] at h
    exact Set.finite_univ_iff.mp h
  have := Fintype.ofFinite F.ι
  have hcyc : F.cycle = ∑ j, F.component j := by
    ext x
    simp [finsum_eq_sum_of_fintype]
  -- Each summand has degree zero.
  have hj : ∀ j, AlgebraicCycle.degree (P ↘ Spec (.of k)) (F.component j) = 0 := by
    intro j
    let _ : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ (P ↘ Spec (.of k))⟩
    have : (F.i j).IsOver (Spec (.of k)) := ⟨rfl⟩
    have : IsProper (F.W j ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (F.i j ≫ (P ↘ Spec (.of k))))
    have : LocallyOfFiniteType (F.W j ↘ Spec (.of k)) := inferInstance
    have : CompactSpace (F.W j) :=
      (quasiCompact_iff_compactSpace (F.W j ↘ Spec (.of k))).mp inferInstance
    have hdim : topologicalKrullDim (F.W j) = 1 := by
      obtain ⟨n, hn, hn1⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem j)
      have hn' : n = 1 := by omega
      subst hn'
      rw [← TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim k
        (genericPoint (F.W j)), hn]
      have : coheight (genericPoint (F.W j)) = 0 :=
        coheight_eq_zero.mpr fun y _ ↦ (genericPoint_specializes y)
      simp [this]
    rw [F.component_def, AlgebraicCycle.degree_map_height k (F.i j)]
    exact HodgeAtoms.AlgebraicCycle.degree_div_eq_zero k hdim (F.r j)
  rw [cyclesDegree_apply, ← AlgebraicCycle.degree_apply]
  rw [← hF, hcyc, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ hj j

end HodgeAtoms.Chow
