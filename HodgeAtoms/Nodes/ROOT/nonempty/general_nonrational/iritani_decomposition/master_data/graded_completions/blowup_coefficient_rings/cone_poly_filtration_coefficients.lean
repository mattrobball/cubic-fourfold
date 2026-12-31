module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import Mathlib.Algebra.Polynomial.Basis

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The source cone-bulk ideal at level `L` is detected by its surviving scalar coefficients. -/
@[blueprint "cone_poly_filtration_coefficients"]
theorem conePolyFiltrationCoefficients
    {R : Type} [CommRing R] {d : {a : ℕ // 0 < a} → ℕ}
    {GPoly : ℤ → Submodule R (Polynomial R)}
    {M_src : Type} [AddCommMonoid M_src] {degSrc : M_src →+ ℤ} {wtSrc : M_src →+ ℝ}
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (L : ℕ) (p : (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) :
    let survives (mb : BulkIndex[d]) : Prop :=
      (∀ b : EvenIdx[d], (b.1.1 ≤ L + 1 → mb.1 b < L + 1) ∧
        (L + 1 < b.1.1 → mb.1 b = 0)) ∧
      (∀ b ∈ mb.2, b.1.1 ≤ L + 1 ∧ 0 < L)
    p ∈ src.J L ↔
      ∀ (j : ℕ) (c : M_src) (mb : BulkIndex[d]),
        wtSrc c < ((L + 1 : ℕ) : ℝ) → survives mb →
        (coneTensorCoefficient (S := Polynomial R) d c mb p).coeff j = 0 := by
  classical
  let survives (n : ℕ) (mb : BulkIndex[d]) : Prop :=
    (∀ b : EvenIdx[d], (b.1.1 ≤ n + 1 → mb.1 b < n + 1) ∧
      (n + 1 < b.1.1 → mb.1 b = 0)) ∧
    (∀ b ∈ mb.2, b.1.1 ≤ n + 1 ∧ 0 < n)
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let A := ((Polynomial.basisMonomials R).tensorProduct
    (AddMonoidAlgebra.basis M_src R)).tensorProduct B
  have coeff_tmul {U : Type} [AddCommGroup U] [Module R U]
      {M : Type} [AddCommMonoid M] (c : M) (mb : BulkIndex[d])
      (p : U) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]) :
      coneTensorCoefficient d c mb ((p ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • (m.coeff c • p) := by
    simp [coneTensorCoefficient, B, TensorProduct.map_tmul]
  have repr_eq (j : ℕ) (c : M_src) (mb : BulkIndex[d]) (p : _) :
      A.repr p ((j, c), mb) =
        (coneTensorCoefficient (S := Polynomial R) d c mb p).coeff j := by
    let left := (Finsupp.lapply ((j, c), mb)).comp A.repr.toLinearMap
    let right := (Polynomial.lcoeff R j).comp (coneTensorCoefficient d c mb)
    suffices h : left = right from LinearMap.congr_fun h p
    apply A.ext
    rintro ⟨⟨i, c'⟩, mb'⟩
    change A.repr (A ((i, c'), mb')) ((j, c), mb) =
      (coneTensorCoefficient d c mb (A ((i, c'), mb'))).coeff j
    simp only [A, Module.Basis.tensorProduct_apply, coeff_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, AddMonoidAlgebra.coeff_smul_apply]
    rfl
  have vanish (L : ℕ) (c : M_src) (mb : BulkIndex[d]) (hc : wtSrc c < ((L + 1 : ℕ) : ℝ))
      (hb : survives L mb) (p : _) (hp : p ∈ src.J L) :
      coneTensorCoefficient (S := Polynomial R) d c mb p = 0 := by
    have hp' : p ∈ (src.J L).restrictScalars R := hp
    rw [src.J_eq L] at hp'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
      (fun r _ _ h => by rw [map_smul, h, smul_zero]) hp'
    rintro _ ⟨s, m, b, rfl, hm | hB⟩
    · have hm0 : m.coeff c = 0 := by
        by_contra hn
        exact (not_le_of_gt hc) (AddMonoidAlgebra.mem_supported.mp hm
          (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hn)))
      rw [coeff_tmul, hm0, zero_smul, smul_zero]
    · have hb0 : B.repr b mb = 0 :=
        ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 L b).mp hB mb hb
      rw [coeff_tmul, hb0, zero_smul]
  -- In the monomial expansion, each term either has zero coefficient or lies in the ideal.
  have mem_of_coeff_zero (L : ℕ) (p : _)
      (hcoeff : ∀ (j : ℕ) (c : M_src) (mb : BulkIndex[d]),
        wtSrc c < ((L + 1 : ℕ) : ℝ) → survives L mb →
        (coneTensorCoefficient (S := Polynomial R) d c mb p).coeff j = 0) :
      p ∈ src.J L := by
    let J := (src.J L).restrictScalars R
    change p ∈ J
    rw [← A.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
    apply J.sum_mem
    rintro ⟨⟨j, c⟩, mb⟩ _
    by_cases h : wtSrc c < ((L + 1 : ℕ) : ℝ) ∧ survives L mb
    · rw [repr_eq, hcoeff j c mb h.1 h.2, zero_smul]
      exact J.zero_mem
    apply J.smul_mem
    change A ((j, c), mb) ∈ (src.J L).restrictScalars R
    rw [src.J_eq L]
    apply Submodule.subset_span
    refine ⟨Polynomial.basisMonomials R j, AddMonoidAlgebra.single c 1, B mb, ?_, ?_⟩
    · simp [A, AddMonoidAlgebra.basis_apply]
    by_cases hc : wtSrc c < ((L + 1 : ℕ) : ℝ)
    · right
      apply ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 L (B mb)).mpr
      intro mb' hm
      have hne : mb ≠ mb' := fun he => h ⟨hc, he.symm ▸ hm⟩
      change B.repr (B mb) mb' = 0
      simp [Module.Basis.repr_self, hne]
    · left
      apply AddMonoidAlgebra.mem_supported.mpr
      intro m hm
      have hmc : m = c := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      exact hmc.symm ▸ le_of_not_gt hc
  change p ∈ src.J L ↔ _
  constructor
  · intro hp j c mb hc hb
    rw [vanish L c mb hc hb p hp, Polynomial.coeff_zero]
  · exact mem_of_coeff_zero L p

end HodgeAtoms.BlowupCoefficientRings
