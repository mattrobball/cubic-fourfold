module
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite sum of complexes in a fixed interval stays in that interval,
with the pointwise sums as terms and the derived sum as its image. -/
theorem bigJFixed_sum_support {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {n : ℕ} (K : Fin n → CochainComplex A ℤ) {a b : ℤ}
    (hl : ∀ j, (K j).IsStrictlyGE a) (hr : ∀ j, (K j).IsStrictlyLE b) :
    ∃ C : CochainComplex A ℤ, C.IsStrictlyGE a ∧ C.IsStrictlyLE b ∧
      (∀ i, Nonempty (C.X i ≅ ⨁ fun j => (K j).X i)) ∧
      Nonempty (DerivedCategory.Q.obj C ≅ ⨁ fun j => DerivedCategory.Q.obj (K j)) := by
  let E (i : ℤ) : (⨁ K).X i ≅ ⨁ fun j => (K j).X i :=
    (HomologicalComplex.eval A (ComplexShape.up ℤ) i).mapBiproduct K
  have hz (i : ℤ) (h : ∀ j, IsZero ((K j).X i)) : IsZero ((⨁ K).X i) := by
    refine IsZero.of_iso ?_ (E i)
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro j
    exact (h j).eq_of_tgt _ _
  exact ⟨⨁ K, ((⨁ K).isStrictlyGE_iff a).2 (fun i hi =>
    hz i fun j => ((K j).isStrictlyGE_iff a).1 (hl j) i hi),
    ((⨁ K).isStrictlyLE_iff b).2 (fun i hi =>
    hz i fun j => ((K j).isStrictlyLE_iff b).1 (hr j) i hi),
    fun i => ⟨E i⟩, ⟨DerivedCategory.Q.mapBiproduct K⟩⟩

end HodgeAtoms.Stack
