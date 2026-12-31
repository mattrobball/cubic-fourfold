module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

public section

namespace HodgeAtoms

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {K : ℕ}

/-- Finitely many classes define an additive map which takes a family of scalar polynomials to the
polynomial loop whose coefficients are the corresponding combinations of the classes. -/
theorem exists_loopOfScalars (lifts : Fin K → BorelCohomologyRing Y ℂ) :
    ∃ σ : (Fin K → Polynomial ℂ) →+ BorelLoopCohomologyRing Y ℂ,
      ∀ c n, (σ c).coeff n = ∑ i, (c i).coeff n • lifts i := by
  classical
  let f (c : Fin K → Polynomial ℂ) : BorelLoopCohomologyRing Y ℂ :=
    ∑ n ∈ Finset.univ.biUnion fun i => (c i).support, Polynomial.monomial n (∑ i, (c i).coeff n • lifts i)
  have hf (c : Fin K → Polynomial ℂ) (n : ℕ) : (f c).coeff n = ∑ i, (c i).coeff n • lifts i := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have h1 : (c i).coeff n = 0 := by
        by_contra hne
        exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Polynomial.mem_support_iff.mpr hne⟩)
      rw [h1, zero_smul]
  refine ⟨AddMonoidHom.mk' f fun c c' => Polynomial.ext fun n => ?_, hf⟩
  rw [Polynomial.coeff_add, hf, hf, hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg (· • lifts i) (Polynomial.coeff_add (c i) (c' i) n)).trans (add_smul _ _ _)

/-- Families of scalar polynomials whose coefficients have a prescribed weight form a subgroup. -/
theorem exists_weightSubgroup (deg : Fin K → ℕ) (w : ℤ) :
    ∃ P : AddSubgroup (Fin K → Polynomial ℂ), ∀ c, c ∈ P ↔
      ∀ i k, (c i).coeff k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) = w := by
  refine ⟨{ carrier := {c | ∀ i k, (c i).coeff k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) = w}
            zero_mem' := fun i k h => absurd (Polynomial.coeff_zero k) h
            add_mem' := fun {c c'} hc hc' i k h => ?_
            neg_mem' := fun {c} hc i k h => hc i k fun h0 => h ?_ }, fun c => Iff.rfl⟩
  · by_cases h0 : (c i).coeff k = 0
    · refine hc' i k fun h1 => h ?_
      exact (Polynomial.coeff_add (c i) (c' i) k).trans (by rw [h0, h1, add_zero])
    · exact hc i k h0
  · exact (Polynomial.coeff_neg (c i) k).trans (by rw [h0, neg_zero])

/-- Scalars of a prescribed weight are the coefficients of polynomials. -/
theorem exists_scalar_polynomials (deg : Fin K → ℕ) (w : ℤ) (s : Fin K → ℕ → ℂ)
    (hs : ∀ i k, s i k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) = w) :
    ∃ c : Fin K → Polynomial ℂ, ∀ i k, (c i).coeff k = s i k := by
  classical
  refine ⟨fun i => ∑ k ∈ Finset.range (w.toNat + 1), Polynomial.monomial k (s i k), fun i k => ?_⟩
  show (∑ k ∈ Finset.range (w.toNat + 1), Polynomial.monomial k (s i k)).coeff k = s i k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra h0
    have h1 := hs i k (Ne.symm h0)
    exact h (Finset.mem_range.mpr (by omega))

/-- Scalar polynomials of complementary weight along homogeneous classes give a homogeneous
polynomial loop. -/
theorem loopOfScalars_mem_piece (lifts : Fin K → BorelCohomologyRing Y ℂ) (deg : Fin K → ℕ)
    (hdeg : ∀ i n, n ≠ deg i → (lifts i) n = 0) (c : Fin K → Polynomial ℂ)
    (p : BorelLoopCohomologyRing Y ℂ) (hp : ∀ n, p.coeff n = ∑ i, (c i).coeff n • lifts i) (w : ℤ)
    (hc : ∀ i k, (c i).coeff k ≠ 0 → (deg i : ℤ) + 2 * (k : ℤ) = w) :
    p ∈ (borelLoopIntegerGrading (R := ℂ) Y).piece w := by
  rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff]
  intro n k hk
  rw [hp, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : (c i).coeff n = 0
  · rw [h, zero_smul]
    rfl
  · have h1 := hc i n h
    have h2 : (lifts i) k = 0 := hdeg i k fun h3 => hk (by rw [h3]; exact h1)
    exact (DFinsupp.smul_apply _ _ _).trans ((congrArg _ h2).trans (smul_zero _))

end HodgeAtoms
