module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

open IsLocalRing

namespace HodgeAtoms

/-- Dual-number evaluations that separate the functions also separate their cotangent classes. -/
@[blueprint "linear_independent_cotangent_of_dual_number_tests"]
theorem linear_independent_cotangent_of_dual_number_tests
    {R K : Type*} [CommRing R] [IsLocalRing R] [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ResidueField R ≃+* K) (f : ι → R) (hf : ∀ j, f j ∈ maximalIdeal R)
    (htest : ∀ i, ∃ φ : R →+* DualNumber K,
      (∀ z, (φ z).fst = r (residue R z)) ∧
      ∀ j, (φ (f j)).snd = if i = j then 1 else 0) :
    LinearIndependent (ResidueField R) fun j =>
      (maximalIdeal R).toCotangent ⟨f j, hf j⟩ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨φ, hfst, hsnd⟩ := htest i
  choose a ha using fun j => residue_surjective (R := R) (c j)
  let v (j : ι) : maximalIdeal R := ⟨f j, hf j⟩
  have hsum : (∑ j, c j • (maximalIdeal R).toCotangent (v j)) =
      (maximalIdeal R).toCotangent (∑ j, a j • v j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← ha j, ← ResidueField.algebraMap_eq, algebraMap_smul]
  have hmem : ((∑ j, a j • v j : maximalIdeal R) : R) ∈ maximalIdeal R ^ 2 :=
    ((maximalIdeal R).toCotangent_eq_zero _).mp (hsum.symm.trans hc)
  have hfst_zero (z : R) (hz : z ∈ maximalIdeal R) : (φ z).fst = 0 := by
    rw [hfst, (residue_eq_zero_iff z).mpr hz, map_zero]
  have hker : maximalIdeal R ^ 2 ≤ RingHom.ker φ := by
    rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    change φ (x * y) = 0
    rw [map_mul]
    ext <;> simp [TrivSqZeroExt.snd_mul, hfst_zero x hx, hfst_zero y hy]
  have hcoe : ((∑ j, a j • v j : maximalIdeal R) : R) = ∑ j, a j * f j := by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hzero : φ (∑ j, a j * f j) = 0 := by
    rw [← hcoe]
    exact hker hmem
  have hterm (j : ι) : (φ (a j * f j)).snd = if i = j then r (c j) else 0 := by
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst (a j), ha j, hfst_zero _ (hf j), hsnd]
    split_ifs <;> simp
  apply r.injective
  have hz := congrArg TrivSqZeroExt.snd hzero
  simpa only [map_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero, hterm,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero] using hz

end HodgeAtoms
