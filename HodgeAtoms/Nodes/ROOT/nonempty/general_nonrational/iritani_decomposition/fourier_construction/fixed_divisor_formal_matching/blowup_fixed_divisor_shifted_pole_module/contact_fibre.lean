module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.contact_line_leading_coefficient
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Ring.Divisibility.Basic

public section

namespace HodgeAtoms

universe u

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ret : A →ₐ[R] R) (t : A) (hker : RingHom.ker ret.toRingHom = Ideal.span {t})

include hker in
/-- Successive division by the parameter produces finite equations over the base
for order at least j in every fibre where the parameter remains regular. -/
theorem contactOrder_fibre_equations (a : A) (j : ℕ) :
    ∃ S : Set R, S.Finite ∧ (S ⊆ {0} → t ^ j ∣ a) ∧
      ∀ (p : Ideal R) (B : Type u) [CommRing B] (φ : A →+* B),
        IsSMulRegular B (φ t) →
        (∀ r, r ∈ p → φ (algebraMap R A r) = 0) →
        (∀ r, φ t ∣ φ (algebraMap R A r) → r ∈ p) →
        ((φ t) ^ j ∣ φ a ↔ S ⊆ (p : Set R)) := by
  induction j generalizing a with
  | zero =>
      refine ⟨∅, Set.finite_empty, fun _ => by simp, ?_⟩
      intro p B _ φ _ _ _
      simp
  | succ j ih =>
      have h : a - algebraMap R A (ret a) ∈ Ideal.span {t} := by
        rw [← hker, RingHom.mem_ker]
        change ret (a - algebraMap R A (ret a)) = 0
        rw [map_sub, AlgHom.commutes]
        simp
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
      obtain ⟨S, hS, hbase, hf⟩ := ih b
      refine ⟨insert (ret a) S, hS.insert _, ?_, ?_⟩
      · rw [Set.insert_subset_iff]
        rintro ⟨ha, hs⟩
        change ret a = 0 at ha
        obtain ⟨c, hc⟩ := hbase hs
        rw [ha, map_zero, sub_zero, hc, ← mul_assoc, ← pow_succ'] at hb
        exact ⟨c, hb⟩
      · intro p B _ φ ht hz hd
        have he := congrArg φ hb
        rw [map_sub, map_mul] at he
        rw [Set.insert_subset_iff, ← hf p B φ ht hz hd, pow_succ']
        constructor
        · rintro ⟨c, hc⟩
          have ha : ret a ∈ p := by
            apply hd
            have h₁ : φ t ∣ φ a := ⟨φ t ^ j * c, by rw [hc, mul_assoc]⟩
            have h₂ : φ t ∣ φ a - φ (algebraMap R A (ret a)) := ⟨φ b, he⟩
            simpa using dvd_sub h₁ h₂
          rw [hz _ ha, sub_zero, hc, mul_assoc] at he
          exact ⟨ha, c, ht he.symm⟩
        · rintro ⟨ha, c, hc⟩
          rw [hz _ ha, sub_zero, hc, ← mul_assoc] at he
          exact ⟨c, he⟩

include hker in
/-- On a reduced chart, exact order in each fibre gives a unique leading
coefficient in the base ring, and that coefficient is a unit. -/
theorem contactLeadingCoeff_of_exact_fibre_order [IsReduced R]
    (ht : IsSMulRegular A t) (a : A) (j : ℕ)
    (hf : ∀ p : Ideal R, p.IsPrime → ∃ (B : Type u) (inst : CommRing B) (φ : A →+* B),
      IsSMulRegular B (φ t) ∧
      (∀ r, r ∈ p → φ (algebraMap R A r) = 0) ∧
      (∀ r, φ t ∣ φ (algebraMap R A r) → r ∈ p) ∧
      φ t ^ j ∣ φ a ∧ ¬ φ t ^ (j + 1) ∣ φ a) :
    a ∈ (Ideal.span {t} : Ideal A) ^ j ∧
    ∃! r : R, IsUnit r ∧
      a - t ^ j * algebraMap R A r ∈ (Ideal.span {t} : Ideal A) ^ (j + 1) := by
  obtain ⟨S, _, hbase, heq⟩ := contactOrder_fibre_equations.{u} ret t hker a j
  have ha : a ∈ (Ideal.span {t} : Ideal A) ^ j := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    apply hbase
    intro r hr
    change r = 0
    apply IsReduced.eq_zero
    apply nilpotent_iff_mem_prime.mpr
    intro p hp
    obtain ⟨B, inst, φ, hφ, hz, hd, hj, _⟩ := hf p hp
    exact (heq p B φ hφ hz hd).mp hj hr
  obtain ⟨r, hr, hu⟩ := contactLeadingCoeff_exists_unique ret t hker ht j ha
  refine ⟨ha, r, ⟨?_, hr⟩, fun s hs => hu s hs.2⟩
  apply isUnit_of_forall_isPrime_notMem
  intro p hp hmem
  obtain ⟨B, inst, φ, _, hz, _, _, hn⟩ := hf p hp
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  obtain ⟨c, hc⟩ := hr
  have he := congrArg φ hc
  rw [map_sub, map_mul, hz _ hmem, mul_zero, sub_zero, map_mul, map_pow] at he
  exact hn ⟨φ c, he⟩

end HodgeAtoms
