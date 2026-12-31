module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]








/-- The map from `H_T^*(Y)[z]` to the equivariant cohomology of a fibre preserves degrees. -/
@[blueprint "seidel_fibre_from_loop_degree"]
theorem seidelFibreFromLoop_degree (w : ℤ) :
    (borelLoopIntegerGrading Y).piece w ≤
      ((seidelFibreGrading k Y).piece w).comap (seidelFibreFromLoop k Y).toLinearMap := by
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  rw [borelLoopIntegerGrading_piece]
  intro p hp
  rw [mem_borelLoopIntegerDegree_iff] at hp
  change seidelFibreFromLoop k Y p ∈ (seidelFibreGrading k Y).piece w
  change seidelFibreFromLoop k Y p ∈ (torusBorelGrading Bool Y).piece w
  rw [torusBorelGrading_piece]
  rw [seidelFibreFromLoop_apply]
  rw [Polynomial.eval₂_eq_sum_range]
  refine (torusBorelDegree Bool Y w).sum_mem ?_
  intro n hn
  by_cases hdeg : ∃ j : ℕ, (j : ℤ) + 2 * (n : ℤ) = w
  · obtain ⟨j, hj⟩ := hdeg
    have hcoeff : seidelFibrePullback k Y (p.coeff n) ∈ torusBorelDegree Bool Y (j : ℤ) := by
      apply borelToTorusPullback_mem_degree_support
      intro m hm
      apply hp n m
      omega
    have hparam : seidelFibreLoopParameter k Y ∈ torusBorelDegree Bool Y 2 := by
      rw [seidelFibreLoopParameter_def]
      exact torusBorelCharacterClass_mem_degree Bool Y _ _
    have hpow : ∀ r : ℕ,
        (seidelFibreLoopParameter k Y) ^ r ∈ torusBorelDegree Bool Y (2 * (r : ℤ)) := by
      intro r
      induction r with
      | zero =>
        rw [torusBorelDegree_mem_iff]
        intro n j hj
        have hj0 : j ≠ 0 := by omega
        simp only [pow_zero]
        change (1 : OrdinaryCohomologyRing (torusBorelApproximation Bool Y n) ℂ) j = 0
        rw [DirectSum.one_def]
        exact DirectSum.of_eq_of_ne 0 j _ hj0
      | succ r ih =>
        rw [pow_succ, show 2 * ((r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 2 by omega]
        exact torusBorelDegree_mul_mem Bool Y ih hparam
    have hterm := torusBorelDegree_mul_mem Bool Y hcoeff (hpow n)
    rw [hj] at hterm
    exact hterm
  · have hzero : p.coeff n = 0 := by
      ext m
      apply hp n m
      intro heq
      apply hdeg
      exact ⟨m, by omega⟩
    simp [hzero]

end

section





end

end HodgeAtoms
