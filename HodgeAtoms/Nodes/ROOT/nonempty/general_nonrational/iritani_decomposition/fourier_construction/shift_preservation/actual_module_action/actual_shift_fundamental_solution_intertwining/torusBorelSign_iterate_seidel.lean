module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api

public noncomputable section

namespace HodgeAtoms

/-- For a class `a` of `H_T^*(Y; ℂ)` supported in cohomological degree `n`, the iterated torus
sign operator moves past the distinguished homogeneous Seidel fibre insertion
`seidelFibreFromLoop k Y (C a)` with scalar `(-1)^(n * m)`. -/
lemma torusBorelSign_iterate_seidel
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (a : BorelCohomologyRing Y ℂ) (n : ℕ)
    (ha : ∀ q : ℕ, q ≠ n → a q = 0)
    (k : ℤ) (m : ℕ) :
    letI := seidelFibreAction k Y
    (torusBorelSign Bool Y)^[m] (seidelFibreFromLoop k Y (Polynomial.C a)) =
      ((-1 : ℂ) ^ (n * m)) • seidelFibreFromLoop k Y (Polynomial.C a) := by
  letI := seidelFibreAction k Y
  have hCdeg : Polynomial.C a ∈ (borelLoopIntegerGrading (R := ℂ) Y).piece (n : ℤ) := by
    rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff]
    intro j q hne
    rcases j with _ | j
    · rw [Polynomial.coeff_C_zero]
      apply ha q
      intro hq
      apply hne
      rw [hq]
      simp
    · rw [Polynomial.coeff_C_succ]
      simp
  have hxdeg : seidelFibreFromLoop k Y (Polynomial.C a) ∈
      (seidelFibreGrading k Y).piece (n : ℤ) := by
    exact seidelFibreFromLoop_degree k Y (n : ℤ) hCdeg
  have hsign : ∀ x : torusBorelCohomology Bool Y,
      x ∈ torusBorelDegree Bool Y (n : ℤ) →
      torusBorelSign Bool Y x = ((-1 : ℂ) ^ n) • x := by
    intro x hx
    rw [torusBorelDegree_mem_iff] at hx
    apply Subtype.ext
    funext s
    refine DFinsupp.ext fun q => ?_
    rw [torusBorelSign_apply Bool Y x s q]
    change (-1 : ℂ) ^ q • (x.val s) q = ((-1 : ℂ) ^ n) • (x.val s) q
    by_cases hq : q = n
    · subst hq
      rfl
    · have hzero : (x.val s) q = 0 := hx s q (by exact_mod_cast hq)
      rw [hzero, smul_zero, smul_zero]
  have hiter : ∀ (m : ℕ) (x : torusBorelCohomology Bool Y),
      x ∈ torusBorelDegree Bool Y (n : ℤ) →
      (torusBorelSign Bool Y)^[m] x = (((-1 : ℂ) ^ n) ^ m) • x := by
    intro m
    induction m with
    | zero =>
      intro x _
      simp
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ih x hx, map_smul, hsign x hx, smul_smul, pow_succ]
  have hx' : seidelFibreFromLoop k Y (Polynomial.C a) ∈ torusBorelDegree Bool Y (n : ℤ) := by
    rw [← torusBorelGrading_piece]
    exact hxdeg
  have h := hiter m (seidelFibreFromLoop k Y (Polynomial.C a)) hx'
  calc
    (torusBorelSign Bool Y)^[m] (seidelFibreFromLoop k Y (Polynomial.C a))
        = (((-1 : ℂ) ^ n) ^ m) • seidelFibreFromLoop k Y (Polynomial.C a) := h
    _ = ((-1 : ℂ) ^ (n * m)) • seidelFibreFromLoop k Y (Polynomial.C a) := by
          rw [pow_mul]

end HodgeAtoms
