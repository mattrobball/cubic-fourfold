module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical

/-- Reading a bulk generator on the retained even coordinates gives its variable
if retained and zero otherwise. -/
theorem retainedCoefficient_natBulkGenerator
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {σ : Type} (hb : σ → {a : ℕ // 0 < a}) (hbi : Function.Injective hb)
    (heven : ∀ i, Even (d (hb i))) (k : {a : ℕ // 0 < a}) (c : M) (I : σ →₀ ℕ) :
    coneBulkCoefficient data c
      (I.mapDomain (fun i => (⟨hb i, heven i⟩ : {a // Even (d a)})), ∅)
      (degreewiseCompletionCanonicalMap data.quotData
        (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k)) =
      if c = 0 ∧ ∃ j, hb j = k ∧ I = Finsupp.single j 1 then 1 else 0 := by
  let f (i : σ) : {a // Even (d a)} := ⟨hb i, heven i⟩
  have hf : Function.Injective f := fun _ _ h => hbi (congrArg Subtype.val h)
  have hc0 : (1 : AddMonoidAlgebra R M).coeff c = if c = 0 then 1 else 0 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single_apply]
    by_cases hc : c = 0
    · subst c
      simp
    · simp [hc, Ne.symm hc]
  rw [finiteConeBulkCoefficientCanonical, coneTensorCoefficient_tmul, hc0]
  rcases Nat.even_or_odd (d k) with hk | hk
  · have hprof : Finsupp.single (⟨k,hk⟩ : {a // Even (d a)}) 1 = I.mapDomain f ↔
        ∃ j, hb j = k ∧ I = Finsupp.single j 1 := by
      constructor
      · intro h
        have hmem : (⟨k,hk⟩ : {a // Even (d a)}) ∈ Set.range f := by
          by_contra hnot
          have hzero := Finsupp.mapDomain_of_notMem_range I _ hnot
          rw [← h, Finsupp.single_eq_same] at hzero
          exact one_ne_zero hzero
        obtain ⟨j,hj⟩ := hmem
        refine ⟨j, congrArg Subtype.val hj, Finsupp.mapDomain_injective hf ?_⟩
        rw [Finsupp.mapDomain_single, hj, h]
      · rintro ⟨j, rfl, rfl⟩
        rw [Finsupp.mapDomain_single]
    dsimp only [f] at hprof
    rw [natBulkGenerator_of_even R d k hk, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, MvPolynomial.coeff_X,
      Module.Basis.exteriorAlgebra_repr_empty, map_one]
    simp only [← hprof]
    by_cases hc : c = 0
    · by_cases hi : Finsupp.single (⟨k,hk⟩ : {a // Even (d a)}) 1 =
          I.mapDomain (fun i => (⟨hb i, heven i⟩ : {a // Even (d a)}))
      · simp [hc, hi]
      · simp [hc, hi]
    · simp [hc]
  · have hnone : ¬ (c = 0 ∧ ∃ j, hb j = k ∧ I = Finsupp.single j 1) := by
      rintro ⟨-, j, rfl, -⟩
      exact (Nat.not_even_iff_odd.mpr hk) (heven j)
    rw [if_neg hnone, natBulkGenerator_of_odd R d k hk,
      Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.exteriorAlgebra_repr_empty,
      ExteriorAlgebra.algebraMapInv_ι]
    simp only [zero_smul]

end HodgeAtoms
