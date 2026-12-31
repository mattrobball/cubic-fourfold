module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkBasis
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.bulkLevel
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : PNat → ℕ)


/-- The coefficient of an ordered monomial vanishes on the steps of the bulk filtration from its
level on. -/
theorem bulkBasis_coord_eq_zero (μ : BulkIndex d) (n : ℕ) (hn : bulkLevel μ ≤ n)
    (x : ConeBulkSuperPoly ℂ d) (hx : x ∈ coneBulkSuperFiltration ℂ d n) :
    (bulkBasis d).coord μ x = 0 := by
  classical
  rw [bulkBasis_coord, natBulkBasis_eq]
  rw [mem_coneBulkSuperFiltration] at hx
  unfold bulkLevel at hn
  refine ((BlowupCoefficientRings.superPolyBulkFiltration ℂ d).2.2.2.2.2.2.2.2 n _).1 hx μ ⟨?_, ?_⟩
  · intro a
    by_cases ha : a ∈ μ.1.support
    · have h : a.1.1 + μ.1 a ≤ μ.1.support.sum fun a => a.1.1 + μ.1 a :=
        Finset.single_le_sum (f := fun a => a.1.1 + μ.1 a) (fun _ _ => Nat.zero_le _) ha
      exact ⟨fun _ => by omega, fun h' => by omega⟩
    · rw [Finsupp.notMem_support_iff.1 ha]
      exact ⟨fun _ => Nat.succ_pos n, fun _ => rfl⟩
  · intro a ha
    have h : a.1.1 ≤ μ.2.sum fun a => a.1.1 :=
      Finset.single_le_sum (f := fun a => a.1.1) (fun _ _ => Nat.zero_le _) ha
    exact ⟨by omega, by omega⟩







end HodgeAtoms.FormalLoop
