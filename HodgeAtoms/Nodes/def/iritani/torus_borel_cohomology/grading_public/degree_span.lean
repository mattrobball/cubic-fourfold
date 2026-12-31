module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public section

namespace HodgeAtoms

/-- Torus-equivariant Borel cohomology is the sum of its subspaces of pure degree. -/
@[blueprint "torus_borel_degree_span"]
theorem torusBorelDegree_coe_surjective (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (D : ℤ → Submodule ℂ (torusBorelCohomology ι Y))
    (hD : ∀ (w : ℤ) (x : torusBorelCohomology ι Y),
      x ∈ D w ↔ ∀ (n k : ℕ), (k : ℤ) ≠ w → (x.val n) k = 0) :
    Function.Surjective (DirectSum.coeAddMonoidHom D) := by
  classical
  intro x
  obtain ⟨N, hN⟩ := ((mem_torusBorelCohomology_iff x.val).mp x.property).2
  -- the degree-`k` part of `x`
  let y : ℕ → torusBorelCohomology ι Y := fun k =>
    ⟨fun n => DirectSum.of _ k ((x.val n) k), by
      refine (mem_torusBorelCohomology_iff _).mpr ⟨fun n m h => ?_, k, fun n j hj => ?_⟩
      · refine DirectSum.ext fun j => ?_
        rw [Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion ι Y h)]
        by_cases hjk : j = k
        · subst hjk
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same,
            ← Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion ι Y h),
            torusBorelCohomology_pullback_inclusion x h]
        · rw [DirectSum.of_eq_of_ne k j _ hjk, DirectSum.of_eq_of_ne k j _ hjk, map_zero]
      · exact DirectSum.of_eq_of_ne _ _ _ (by omega)⟩
  have hyD : ∀ k : ℕ, y k ∈ D (k : ℤ) := fun k =>
    (hD k (y k)).mpr fun n j hj => DirectSum.of_eq_of_ne _ _ _ (by omega)
  refine ⟨∑ k ∈ Finset.range (N + 1), DirectSum.of (fun w => D w) (k : ℤ) ⟨y k, hyD k⟩, ?_⟩
  rw [map_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  have e1 : ∀ (s : Finset ℕ) (n j : ℕ), ((∑ k ∈ s, y k).val n) j =
      ∑ k ∈ s, ((y k).val n) j := by
    intro s n j
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  refine Subtype.ext (funext fun n => DirectSum.ext fun j => ?_)
  rw [e1]
  by_cases hj : j ≤ N
  · rw [Finset.sum_eq_single j]
    · exact DirectSum.of_eq_same _ _
    · intro k _ hk
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)
    · intro hj'
      exact absurd (Finset.mem_range.mpr (by omega)) hj'
  · rw [hN n j (by omega)]
    exact Finset.sum_eq_zero fun k hk =>
      DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.mp hk; omega)

end HodgeAtoms
