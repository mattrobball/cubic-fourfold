module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import Mathlib.Tactic

public noncomputable section
open scoped Classical
open Topology
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
namespace HodgeAtoms.BlowupCoefficientRings
variable {M S : Type} [AddCommMonoid M] [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {deg : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M deg wt d)

theorem chamber_filtration_homogeneous {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (G : ℤ × ZMod 2 → Submodule ℂ A) (P : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hG : IsActualConeBulkStructure data e G P F)
    (H : ℤ × ZMod 2 → AddSubgroup A) [g : GradedRing H]
    (he : H = fun w => (G w).toAddSubgroup) (j : ℕ) : (F j).IsHomogeneous H := by
  subst H
  let : GradedRing G :=
    { one_mem := SetLike.one_mem_graded (fun w => (G w).toAddSubgroup)
      mul_mem := fun {_ _ _ _} hx hy =>
        SetLike.mul_mem_graded (A := fun w => (G w).toAddSubgroup) hx hy
      decompose' := g.decompose'
      left_inv := g.left_inv
      right_inv := g.right_inv }
  intro i x hx
  exact hG.decompose_mem data e G P F j x hx i

theorem chamber_admissible
    [g : SupercommutativeRing (coneBulkCompletedAlgebra data)]
    [u : UniformSpace (coneBulkCompletedAlgebra data)]
    (G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data))
    (P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data))
    (F : ℕ → Ideal (coneBulkCompletedAlgebra data))
    (he : ∀ w, (G w).toAddSubgroup = g.grading w)
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)
    (ht : u.toTopologicalSpace = degreewiseCompletionTopology data.quotData)
    (hc : ∀ w, IsComplete (g.grading w : Set (coneBulkCompletedAlgebra data)))
    (hF : ∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra data), ∃ n, (F n : Set _) ⊆ U) :
    letI : GradedRing g.grading := g.graded
    (∀ U ∈ 𝓝 (0 : coneBulkCompletedAlgebra data), ∃ I : Ideal (coneBulkCompletedAlgebra data),
      I.IsTwoSided ∧ I.IsHomogeneous g.grading ∧ IsOpen (I : Set (coneBulkCompletedAlgebra data)) ∧ (I : Set (coneBulkCompletedAlgebra data)) ⊆ U) ∧
    (∀ w, IsComplete (g.grading w : Set (coneBulkCompletedAlgebra data))) ∧
    (∀ c : ℂ, algebraMap ℂ (coneBulkCompletedAlgebra data) c ∈ g.grading (0,0)) ∧
    (∀ w x, x ∈ g.grading (w,1) → x * x = 0) := by
  letI : GradedRing g.grading := g.graded
  refine ⟨?_,hc,?_,?_⟩
  · intro U hU
    obtain ⟨n,hn⟩ := hF U hU
    have hh := chamber_filtration_homogeneous data AlgEquiv.refl G P F hG g.grading (funext he).symm n
    refine ⟨F n, ?_, hh, isOpen_actualConeBulk_filtration data ht G P F hG n, hn⟩
    refine ⟨fun {x} b hx => ?_⟩
    rw [← DirectSum.sum_support_decompose g.grading x, ← DirectSum.sum_support_decompose g.grading b,
      Finset.sum_mul]
    refine Ideal.sum_mem (F n) fun i _ => ?_
    rw [Finset.mul_sum]
    refine Ideal.sum_mem (F n) fun j _ => ?_
    have hi : (DirectSum.decompose g.grading x i).val ∈ F n := hh i hx
    rw [g.supercomm (DirectSum.decompose g.grading x i).property
      (DirectSum.decompose g.grading b j).property]
    split
    · exact (F n).neg_mem (Ideal.mul_mem_left _ _ hi)
    · exact Ideal.mul_mem_left _ _ hi
  · intro c
    have h1 : (1 : coneBulkCompletedAlgebra data) ∈ g.grading (0,0) := SetLike.one_mem_graded _
    rw [← he] at h1 ⊢
    rw [Algebra.algebraMap_eq_smul_one]
    exact (G _).smul_mem c h1
  · intro w x hx
    have hh : x * x = -(x * x) := by simpa using g.supercomm hx hx
    have hz : (2 : ℂ) • (x * x) = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hh
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end HodgeAtoms.BlowupCoefficientRings
