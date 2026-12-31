module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value

public noncomputable section

namespace HodgeAtoms

open scoped Classical

/-- For the single-monomial exponent `single a' 1`, the descendant bulk coefficient is the
evaluation on the one-letter word `[a']`. -/
theorem descendantBulkCoefficient_single {I R : Type*} [LinearOrder I] [AddCommGroup R]
    [Module ℚ R] (odd : I → Bool) (a' : I) (G : List I → R) :
    descendantBulkCoefficient odd (Finsupp.single a' 1) G = G [a'] := by
  classical
  rw [descendantBulkCoefficient_eq_sum_words]
  · have hletters : (Finsupp.single a' 1).toMultiset.toList = [a'] := by
      rw [Finsupp.toMultiset_single]
      simp
    have hperm : (Finsupp.single a' 1).toMultiset.toList.permutations.toFinset = {[a']} := by
      rw [hletters]
      ext l
      simp only [List.mem_toFinset, Finset.mem_singleton]
      rw [List.mem_permutations]
      exact ⟨List.Perm.eq_singleton, fun h => h ▸ List.Perm.refl _⟩
    rw [hperm, Finset.sum_singleton, hletters]
    have hzero : List.countP odd [a'] * (List.countP odd [a'] - 1) / 2 +
        monomialInversionCount odd [a'] = 0 := by
      rw [monomialInversionCount_eq_tails]
      by_cases h : odd a' <;> simp [h]
    rw [hzero, pow_zero, one_smul]
    simp
  · intro h
    obtain ⟨i, hi, -, h1⟩ := h
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hi
    by_cases h : a' = i
    · subst h; rw [Finsupp.single_eq_same] at h1; omega
    · simp [h] at hi

/-- A one-letter Koszul sign is `1`. -/
theorem bulkKoszulSign_one {J : Type*} [LinearOrder J] (w : J → ℤ) (j : J) :
    bulkKoszulSign w (fun _ : Fin 1 => j) = 1 := by
  rw [bulkKoszulSign_pow_eq]
  have hsum : (∑ a : Fin 1, ∑ b : Fin 1,
      if a < b ∧ Odd (w ((fun _ : Fin 1 => j) a)) ∧ Odd (w ((fun _ : Fin 1 => j) b)) ∧
        (fun _ : Fin 1 => j) b < (fun _ : Fin 1 => j) a then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have hab : a = b := Subsingleton.elim a b
    rw [ite_eq_right (by rw [hab]; exact fun h => lt_irrefl _ h.1)]
  rw [hsum, pow_zero]

/-- The unit of the ordinary cohomology ring is the zero-degree unit class. -/
theorem one_ordinaryCohomologyRing (Z : Type) [TopologicalSpace Z] :
    (1 : OrdinaryCohomologyRing Z ℂ) =
      DirectSum.of (fun n : ℕ =>
        ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z)) := by
  rw [TopCat.singularCohomologyZeroOne_def]
  exact (singularCohomologyCupAlgebra (TopCat.of Z) ℂ).2.1

/-- If `b` is a homogeneous basis of a graded direct sum with degrees `deg`, and `x` is
homogeneous of degree `q`, then the `a`-th coordinate of `x` vanishes when `deg a ≠ q`. -/
theorem basis_coord_eq_zero_of_deg_ne {Hn : ℕ → Type*} [∀ n, AddCommGroup (Hn n)]
    [∀ n, Module ℂ (Hn n)]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (DirectSum ℕ Hn)) (deg : Fin N → ℕ)
    (hbdeg : ∀ a, ∃ c : Hn (deg a), b a = DirectSum.of Hn (deg a) c)
    (x : DirectSum ℕ Hn) (q : ℕ) (hx : ∃ c : Hn q, x = DirectSum.of Hn q c)
    (a : Fin N) (ha : deg a ≠ q) : b.repr x a = 0 := by
  classical
  obtain ⟨c', rfl⟩ := hx
  choose c hc using hbdeg
  set r : Fin N → ℂ := fun i => b.repr (DirectSum.of Hn q c') i with hr
  have hcomp : DirectSum.component ℂ ℕ Hn (deg a) (DirectSum.of Hn q c') = 0 := by
    rw [show DirectSum.of Hn q c' = DirectSum.lof ℂ ℕ Hn q c' from rfl, DirectSum.component.of]
    simp [Ne.symm ha]
  have hw : (∑ i : Fin N, (if deg i = deg a then r i else 0) • b i) = 0 := by
    apply DirectSum.ext
    intro d
    change DirectSum.component ℂ ℕ Hn d
      (∑ i : Fin N, (if deg i = deg a then r i else 0) • b i) = 0
    rw [map_sum]
    by_cases hd : d = deg a
    · subst hd
      have h1 : ∀ i : Fin N,
          DirectSum.component ℂ ℕ Hn (deg a) ((if deg i = deg a then r i else 0) • b i) =
            r i • DirectSum.component ℂ ℕ Hn (deg a) (b i) := by
        intro i
        by_cases h : deg i = deg a
        · rw [ite_eq_left h, map_smul]
        · rw [ite_eq_right h, zero_smul, map_zero, hc i, show DirectSum.of Hn (deg i) (c i) =
            DirectSum.lof ℂ ℕ Hn (deg i) (c i) from rfl, DirectSum.component.of]
          simp [h]
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      have h2 : (∑ i : Fin N, r i • DirectSum.component ℂ ℕ Hn (deg a) (b i)) =
          DirectSum.component ℂ ℕ Hn (deg a) (∑ i : Fin N, r i • b i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
      rw [h2, show (∑ i : Fin N, r i • b i) = DirectSum.of Hn q c' from b.sum_repr _, hcomp]
    · rw [Finset.sum_eq_zero]
      intro i _
      by_cases h : deg i = deg a
      · rw [ite_eq_left h, map_smul, hc i, show DirectSum.of Hn (deg i) (c i) =
          DirectSum.lof ℂ ℕ Hn (deg i) (c i) from rfl, DirectSum.component.of]
        have hne : deg i ≠ d := fun h' => hd (h'.symm.trans h)
        simp [hne]
      · rw [ite_eq_right h, zero_smul, map_zero]
  have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun i => if deg i = deg a then r i else 0) hw a
  simpa [r] using hzero

end HodgeAtoms
