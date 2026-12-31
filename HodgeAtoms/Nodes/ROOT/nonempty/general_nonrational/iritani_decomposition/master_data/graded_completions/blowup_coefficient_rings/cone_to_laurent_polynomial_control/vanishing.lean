module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_poly_filtration_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.Algebra.Polynomial.Laurent.Coeff

@[expose] public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

@[blueprint "cone_to_laurent_polynomial_control_vanishing"]
theorem coneToLaurentPolynomialControlVanishing
    (R : Type) [CommRing R]
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ))
    (F : ConePoly[R, Polynomial R, M_src, d] →ₐ[R] ConePoly[R, S, M_tgt, d])
    (hcoeff : ∀ (w : ℤ) (a : src.grading w) (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) =
        ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
          (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j) :
    ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (a : src.grading w), a.1 ∈ src.J K →
      ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        k < (M : ℤ) →
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) = 0 := by
  classical
  intro w N M
  obtain ⟨K₀, hK₀⟩ := hcutoff w N M
  let K := max N K₀
  refine ⟨K, ?_⟩
  intro a ha j k q mb hq hmb hk
  rw [hcoeff w a j k q mb]
  have hNK : N ≤ K := le_max_left _ _
  have hK₀K : ((K₀ + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (le_max_right N K₀) 1
  have hbulk :
      (∀ b : EvenIdx[d], (b.1.1 ≤ K + 1 → mb.1 b < K + 1) ∧
          (K + 1 < b.1.1 → mb.1 b = 0)) ∧
        (∀ b ∈ mb.2, b.1.1 ≤ K + 1 ∧ 0 < K) := by
    refine ⟨fun b => ⟨?_, ?_⟩, fun b hb => ?_⟩
    · intro _
      by_cases hb : b.1.1 ≤ N + 1
      · have := (hmb.1 b).1 hb
        omega
      · rw [(hmb.1 b).2 (by omega)]
        omega
    · intro hb
      exact (hmb.1 b).2 (by omega)
    · obtain ⟨hb₁, hb₂⟩ := hmb.2 b hb
      exact ⟨by omega, by omega⟩
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  let A := ((Polynomial.basisMonomials R).tensorProduct
    (AddMonoidAlgebra.basis M_src R)).tensorProduct B
  let degree (i : (ℕ × M_src) × BulkIndex[d]) : ℤ :=
    (i.1.1 : ℤ) * degZ + degSrc i.1.2 +
      (CountableSuperPolynomialAlgebra.monomialBidegree d i.2).1
  obtain ⟨hP, hsrc⟩ := src.grading_eq
  let Gp : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hP⟩
  let Gc : TauCeti.InternalGrading R (AddMonoidAlgebra R M_src) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degSrc, AddMonoidAlgebra.gradeBy.isInternal degSrc⟩
  let Gb : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
    ⟨fun z => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (z, p),
      (superPolyBulkFiltration R d).2.1⟩
  let G := (Gp.tensorProduct Gc).tensorProduct Gb
  have hA (i : (ℕ × M_src) × BulkIndex[d]) : A i ∈ G.piece (degree i) := by
    rcases i with ⟨⟨l, c⟩, b⟩
    have hp : Polynomial.basisMonomials R l ∈ GPoly ((l : ℤ) * degZ) := by
      apply (hGPoly _ _).2
      intro l' hl'
      by_contra hne
      exact hl' (by
        have hll' : l' ≠ l := by
          intro h
          exact hne (by rw [h])
        simp [Ne.symm hll'])
    have hb : B b ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d
        (CountableSuperPolynomialAlgebra.monomialBidegree d b) := by
      rw [CountableSuperPolynomialAlgebra.homogeneousComponent.eq_def]
      exact Submodule.subset_span ⟨b, rfl, rfl⟩
    have hb' : B b ∈ Gb.piece (CountableSuperPolynomialAlgebra.monomialBidegree d b).1 :=
      (le_iSup (fun p => CountableSuperPolynomialAlgebra.homogeneousComponent R d
        ((CountableSuperPolynomialAlgebra.monomialBidegree d b).1, p))
        (CountableSuperPolynomialAlgebra.monomialBidegree d b).2) hb
    simpa only [A, degree, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply]
      using (Gp.tensorProduct Gc).tmul_mem_tensorProduct Gb
        (Gp.tmul_mem_tensorProduct Gc hp (AddMonoidAlgebra.single_mem_gradeBy degSrc c (1 : R)))
        hb'
  have hag : a.1 ∈ G.piece w := by
    simpa only [hsrc] using a.2
  let : DirectSum.Decomposition G.piece := G.isInternal.chooseDecomposition
  let project := (G.piece w).subtype.comp ((DirectSum.component R ℤ (fun z => G.piece z) w).comp
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap)
  have project_apply (p : ConePoly[R, Polynomial R, M_src, d]) :
      project p = (DirectSum.decompose G.piece p w : ConePoly[R, Polynomial R, M_src, d]) := by
    rfl
  have hdegree (i : (ℕ × M_src) × BulkIndex[d]) (hi : i ∈ (A.repr a.1).support) :
      degree i = w := by
    by_contra hne
    let coord := (Finsupp.lapply i).comp A.repr.toLinearMap
    have hcoord : coord.comp project = 0 := by
      apply A.ext
      intro i'
      change coord (project (A i')) = 0
      by_cases hd' : degree i' = w
      · rw [project_apply, DirectSum.decompose_of_mem_same G.piece (hd' ▸ hA i')]
        have hii : i' ≠ i := fun h => hne (h ▸ hd')
        change A.repr (A i') i = 0
        simp [hii]
      · rw [project_apply, DirectSum.decompose_of_mem_ne G.piece (hA i') hd', map_zero]
    have hcoord_a : coord (project a.1) = 0 := LinearMap.congr_fun hcoord a.1
    rw [project_apply, DirectSum.decompose_of_mem_same G.piece hag] at hcoord_a
    exact (Finsupp.mem_support_iff.mp hi) hcoord_a
  have coeff_tmul {U : Type} [AddCommGroup U] [Module R U]
      {C : Type} [AddCommMonoid C] (c : C) (b : BulkIndex[d])
      (p : U) (m : AddMonoidAlgebra R C) (y : BulkPoly[R, d]) :
      coneTensorCoefficient d c b ((p ⊗ₜ[R] m) ⊗ₜ[R] y) =
        (B.repr y b) • (m.coeff c • p) := by
    simp [coneTensorCoefficient.eq_def, B, TensorProduct.map_tmul]
  have hrepr (c : M_src) : A.repr a.1 ((j, c), mb) =
      (coneTensorCoefficient (S := Polynomial R) d c mb a.1).coeff j := by
    let left := (Finsupp.lapply ((j, c), mb)).comp A.repr.toLinearMap
    let right := (Polynomial.lcoeff R j).comp (coneTensorCoefficient d c mb)
    suffices h : left = right from LinearMap.congr_fun h a.1
    apply A.ext
    rintro ⟨⟨l, c'⟩, b⟩
    change A.repr (A ((l, c'), b)) ((j, c), mb) =
      (coneTensorCoefficient (S := Polynomial R) d c mb (A ((l, c'), b))).coeff j
    rw [Module.Basis.repr_self_apply]
    simp only [A, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, coeff_tmul,
      Module.Basis.repr_self_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hl : l = j <;> by_cases hc : c' = c <;> by_cases hb : b = mb <;>
      simp [hl, hc, hb, Prod.mk.injEq]
  let laurCoeff : LaurentPolynomial (Polynomial R) →ₗ[R] Polynomial R :=
    (Finsupp.lapply k).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let raw := coneToLaurentPolyMap R π ν BulkPoly[R, d]
  let out := (Polynomial.lcoeff R j).comp ((laurCoeff.comp
    (coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb)).comp raw.toLinearMap)
  have hout (l : ℕ) (c : M_src) (b : BulkIndex[d]) :
      out (A ((l, c), b)) = if l = j ∧ π c = q ∧ ν c = k ∧ b = mb then 1 else 0 := by
    change ((coneTensorCoefficient d q mb (raw (A ((l, c), b)))).coeff k).coeff j = _
    dsimp only [raw]
    simp only [A, Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply,
      coneToLaurentPolyMap_tmul_single, coeff_tmul,
      Module.Basis.repr_self_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hl : l = j <;> by_cases hπ : π c = q <;> by_cases hν : ν c = k <;>
      by_cases hb : b = mb <;>
      simp [hl, hπ, hν, hb]
  change out a.1 = 0
  rw [← A.linearCombination_repr a.1, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨⟨l, c⟩, b⟩ hi
  rw [map_smul, hout]
  split_ifs with h
  · obtain ⟨hl, hπ, hν, hb⟩ := h
    subst l
    subst b
    have hwt := hK₀ j c mb (hdegree ((j, c), mb) hi) hmb (hπ.symm ▸ hq) (hν.symm ▸ hk)
    rw [hrepr, (conePolyFiltrationCoefficients src K a.1).mp ha j c mb
      (hwt.trans_le hK₀K) hbulk, zero_smul]
  · exact smul_zero _

end HodgeAtoms.BlowupCoefficientRings
