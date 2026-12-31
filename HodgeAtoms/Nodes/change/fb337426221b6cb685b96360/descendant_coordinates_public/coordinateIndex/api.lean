module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkBasis
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.coordinateIndex
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsDomain
import all HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.coordinateIndex

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)




/-- The coordinate `t_a` lies in the bulk ideal `J_(n+1)` when `n + 1 < a`. -/
theorem coordinate_mem_filtration (d : {a : ℕ // 0 < a} → ℕ) (a : {a : ℕ // 0 < a}) (n : ℕ)
    (h : n + 1 < a.1) : bulkBasis d (coordinateIndex d a) ∈
      coneBulkSuperFiltration ℂ d n := by
  classical
  erw [mem_coneBulkSuperFiltration, bulkBasis_symm_apply, natBulkBasis_eq]
  refine ((BlowupCoefficientRings.superPolyBulkFiltration ℂ d).2.2.2.2.2.2.2.2 n _).2 ?_
  intro μ hμ
  let B := (MvPolynomial.basisMonomials (ConeBulkEvenIndex d) ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := ConeBulkOddIndex d)).ExteriorAlgebra
  calc
    _ = (Finsupp.single (coordinateIndex d a) (1 : ℂ)) μ :=
      congrArg (fun c : BulkIndex d →₀ ℂ => c μ) (Module.Basis.repr_self B (coordinateIndex d a))
    _ = 0 := by
      refine Finsupp.single_eq_of_ne' ?_
      rintro rfl
      unfold coordinateIndex at hμ
      split_ifs at hμ with he
      · have hz := (hμ.1 ⟨a, he⟩).2 h
        change (Finsupp.single (⟨a, he⟩ : ConeBulkEvenIndex d) (1 : ℕ)) ⟨a, he⟩ = 0 at hz
        simp at hz
      · have := (hμ.2 ⟨a, Nat.not_even_iff_odd.1 he⟩ (Finset.mem_singleton_self _)).1
        exact absurd this (by simpa using h)

/-- The coordinate `t_a` is homogeneous of degree `2 - d_a`. -/
theorem coordinate_mem_degree (d : {a : ℕ // 0 < a} → ℕ) (a : {a : ℕ // 0 < a}) :
    bulkBasis d (coordinateIndex d a) ∈ (coneBulkSuperGrading ℂ d).piece (2 - d a) := by
  classical
  erw [mem_coneBulkSuperGrading_piece, bulkBasis_symm_apply, natConeBulkSuperGrading_piece,
    natBulkBasis_eq]
  refine Submodule.mem_iSup_of_mem
    (CountableSuperPolynomialAlgebra.monomialBidegree d (coordinateIndex d a)).2 ?_
  refine Submodule.subset_span ⟨coordinateIndex d a, ?_, rfl⟩
  refine Prod.ext ?_ rfl
  unfold coordinateIndex
  split_ifs with he
  · change (Finsupp.single (⟨a, he⟩ : ConeBulkEvenIndex d) (1 : ℕ)).sum
      (fun j m => (m : ℤ) * (2 - (d j.1 : ℤ))) +
      (∑ j ∈ (∅ : Finset (ConeBulkOddIndex d)), (2 - (d j.1 : ℤ))) = 2 - (d a : ℤ)
    rw [Finsupp.sum_single_index (by simp), Finset.sum_empty, add_zero, Nat.cast_one, one_mul]
  · change (0 : ConeBulkEvenIndex d →₀ ℕ).sum
      (fun j m => (m : ℤ) * (2 - (d j.1 : ℤ))) +
      (∑ j ∈ ({⟨a, Nat.not_even_iff_odd.1 he⟩} : Finset (ConeBulkOddIndex d)),
        (2 - (d j.1 : ℤ))) = 2 - (d a : ℤ)
    rw [Finsupp.sum_zero_index, Finset.sum_singleton, zero_add]






end HodgeAtoms.FormalLoop
