module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Degree components of localization at a homogeneous element

The degree-`n` component consists of fractions `a / f ^ r` with numerator of
natural degree `d` satisfying `(d : ℤ) = n + r * m`. The natural degree witness
expresses both the numerator's degree and the condition `0 ≤ n + r * m`.
Scalars act through Mathlib's canonical algebra map from the degree-zero
homogeneous localization to the ordinary localization.
-/

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- The degree-`n` component of `A_f`, as a submodule over `(A_f)_0`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization"]
def degreeNLocalization {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) :
    Submodule (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f) where
  carrier := {c : Localization.Away f | ∃ (r d : ℕ), (d : ℤ) = n + (r * m : ℕ) ∧
    ∃ a : A, a ∈ 𝒜 d ∧ c = Localization.mk a
      (⟨f ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers f)}
  zero_mem' := by
    have hmul : n.natAbs ≤ n.natAbs * m := Nat.le_mul_of_pos_right _ hm
    have hnonneg : 0 ≤ n + (n.natAbs * m : ℕ) := by
      have habs : -(n.natAbs : ℤ) ≤ n := by omega
      omega
    refine ⟨n.natAbs, (n + (n.natAbs * m : ℕ)).toNat,
      Int.toNat_of_nonneg hnonneg, 0, zero_mem _, ?_⟩
    simp [Localization.mk_zero]
  add_mem' := by
    rintro x y ⟨r, d, hd, a, ha, rfl⟩ ⟨s, e, he, b, hb, rfl⟩
    have hdegree : r * m + e = s * m + d := by omega
    have hnum : f ^ r * b + f ^ s * a ∈ 𝒜 (s * m + d) := by
      apply add_mem
      · rw [← hdegree]
        exact SetLike.mul_mem_graded (SetLike.pow_mem_graded r hf) hb
      · exact SetLike.mul_mem_graded (SetLike.pow_mem_graded s hf) ha
    refine ⟨r + s, s * m + d, ?_, f ^ r * b + f ^ s * a, hnum, ?_⟩
    · simp only [Nat.add_mul, Nat.cast_add]
      omega
    · rw [Localization.add_mk]
      congr 1
      exact Subtype.ext (pow_add f r s).symm
  smul_mem' := by
    rintro c x ⟨r, d, hd, a, ha, rfl⟩
    obtain ⟨s, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf c
    refine ⟨s + r, s * m + d, ?_, b * a,
      SetLike.mul_mem_graded hb ha, ?_⟩
    · simp only [Nat.add_mul, Nat.cast_add]
      omega
    · change (HomogeneousLocalization.Away.mk 𝒜 hf s b hb).val *
        Localization.mk a (⟨f ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers f) = _
      rw [HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
      congr 1
      exact Subtype.ext (pow_add f s r).symm

end HodgeAtoms
