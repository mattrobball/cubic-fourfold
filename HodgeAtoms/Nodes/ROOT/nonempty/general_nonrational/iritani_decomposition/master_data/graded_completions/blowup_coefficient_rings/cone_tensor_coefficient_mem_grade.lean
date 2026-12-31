module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- Graded coordinate: for `x` in degree `w` of the cone-bulk grading, its coefficient at a
curve label `q` and bulk monomial `mb` lies in the scalar grade `w - degTgt q - (integer degree
of mb)`. -/
@[blueprint "cone_tensor_coefficient_mem_grade"]
theorem coneTensorCoefficient_mem_grade
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (GS : ℤ → Submodule R S)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (w : ℤ) (q : M_tgt) (mb : BulkIndex[d])
    (x : ConePoly[R, S, M_tgt, d]) (hx : x ∈ tgt.grading w) :
    coneTensorCoefficient d q mb x ∈
      GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
  classical
  -- Bulk coordinate lemma: a nonzero `mb`-coordinate of an element of the integer bulk grade
  -- `t` forces the integer degree of `mb` to be `t`.
  have bulk : ∀ (t : ℤ) (b : BulkPoly[R, d]),
      b ∈ (⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (t, p)) →
      (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb ≠ 0) →
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = t := by
    have bulk_p : ∀ (p : ZMod 2) (t : ℤ) (b : BulkPoly[R, d]),
        b ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d (t, p) →
        (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
          (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb = 0) ∨
        CountableSuperPolynomialAlgebra.monomialBidegree d mb = (t, p) := by
      intro p t b hb
      have hb' : b ∈ Submodule.span R
          ((((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
            (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra) ''
            {m | CountableSuperPolynomialAlgebra.monomialBidegree d m = (t, p)})) := hb
      refine Submodule.span_induction
        (p := fun b _ =>
          (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
            (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb = 0) ∨
          CountableSuperPolynomialAlgebra.monomialBidegree d mb = (t, p))
        ?mem ?zero ?add ?smul hb'
      · intro y hy
        obtain ⟨m', hm', rfl⟩ := hy
        by_cases h : mb = m'
        · subst h
          exact Or.inr hm'
        · refine Or.inl ?_
          simp [Module.Basis.repr_self, h]
      · exact Or.inl (by simp)
      · intro y z _ _ hy hz
        rcases hy with hy | hy <;> rcases hz with hz | hz
        · exact Or.inl (by simp [hy, hz])
        · exact Or.inr hz
        · exact Or.inr hy
        · exact Or.inr hy
      · intro a y _ hy
        rcases hy with hy | hy
        · exact Or.inl (by simp [hy])
        · exact Or.inr hy
    intro t b hb hbne
    refine (Submodule.iSup_induction _
      (motive := fun b : BulkPoly[R, d] =>
        (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
          (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr b mb ≠ 0) →
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = t)
      hb ?_ ?_ ?_) hbne
    · intro p b hb hbne
      rcases bulk_p p t b hb with h | h
      · exact absurd h hbne
      · rw [h]
    · intro hbne
      simp at hbne
    · intro y z hy hz hbne
      by_cases hy0 :
          (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
            (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr
              y mb) = 0
      · apply hz
        intro hz0
        apply hbne
        simp [hy0, hz0]
      · exact hy hy0
  obtain ⟨hS_int, hgrade⟩ := tgt.grading_eq
  have hle : tgt.grading w ≤ Submodule.comap (coneTensorCoefficient d q mb)
      (GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) := by
    rw [hgrade, TauCeti.InternalGrading.tensorProduct_piece_eq_iSup]
    apply iSup_le
    intro u
    rw [Submodule.map₂_le]
    intro y hySM b hbGB
    have hinner : ((TauCeti.InternalGrading.tensorProduct ⟨GS, hS_int⟩
          ⟨AddMonoidAlgebra.gradeBy R degTgt,
            AddMonoidAlgebra.gradeBy.isInternal degTgt⟩).piece u) ≤
        Submodule.comap ((coneTensorCoefficient d q mb).comp
          ((TensorProduct.mk R _ _).flip b)) (GS (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) := by
      rw [TauCeti.InternalGrading.tensorProduct_piece_eq_iSup]
      apply iSup_le
      intro v
      rw [Submodule.map₂_le]
      intro s hs m hm
      simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.flip_apply]
      show coneTensorCoefficient d q mb ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈ _
      rw [coneTensorCoefficient_tmul]
      by_cases hrepr :
          (((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
            (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra).repr
              b mb) = 0
      · simp [hrepr]
      by_cases hcoeff : m.coeff q = 0
      · simp [hcoeff]
      have hb' : b ∈ (⨆ p : ZMod 2,
          CountableSuperPolynomialAlgebra.homogeneousComponent R d (w - u, p)) := hbGB
      have hbulkdeg := bulk (w - u) b hb' hrepr
      have hs' : s ∈ GS v := hs
      have hm' : m ∈ AddMonoidAlgebra.gradeBy R (degTgt : M_tgt → ℤ) (u - v) := hm
      have hsupp : q ∈ m.coeff.support := Finsupp.mem_support_iff.mpr hcoeff
      have hcurvedeg : degTgt q = u - v := hm' q hsupp
      have hr : w - degTgt q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = v := by
        rw [hcurvedeg, hbulkdeg]; ring
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hs')
    exact hinner hySM
  exact hle hx

end HodgeAtoms.BlowupCoefficientRings
