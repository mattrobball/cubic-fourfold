module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.quotient_matching.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.cone_restriction_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.completion_component_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.embedding_hom.api

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The constant term of the curve substitution reads, at the power `a ^ k`, the source
coefficient at the only curve class killed by `π` with shift `k`. -/
theorem coneTensorCoefficient_zero_coneToLaurentPolyMap
    {R : Type} [CommRing R] {M_src M_tgt : Type} [AddCommMonoid M_src] [AddCommMonoid M_tgt]
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c))) (d : {a : ℕ // 0 < a} → ℕ)
    (x : (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (k : ℤ) :
    (∀ c, π c = 0 → ν c = k →
      (coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (0 : M_tgt) (0, ∅)
        (coneToLaurentPolyMap R π ν _ x)).coeff k =
      coneTensorCoefficient (S := Polynomial R) d c (0, ∅) x) ∧
    ((∀ c, π c = 0 → ν c ≠ k) →
      (coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (0 : M_tgt) (0, ∅)
        (coneToLaurentPolyMap R π ν _ x)).coeff k = 0) := by
  classical
  have key : ∀ (p : Polynomial R) (c' : M_src) (b),
      (coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d (0 : M_tgt) (0, ∅)
        (coneToLaurentPolyMap R π ν _
          ((p ⊗ₜ[R] AddMonoidAlgebra.single c' (1 : R)) ⊗ₜ[R] b))).coeff k =
      (((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R)
          (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra).repr b (0, ∅)) •
        (if π c' = 0 ∧ ν c' = k then p else 0) := by
    intro p c' b
    rw [coneToLaurentPolyMap_tmul_single, coneTensorCoefficient_tmul,
      AddMonoidAlgebra.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T]
    by_cases h1 : π c' = 0
    · rw [h1, Finsupp.single_eq_same, one_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [true_and]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h1), zero_smul, smul_zero, if_neg (fun h => h1 h.1),
        smul_zero]
      rfl
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ⟨fun c _ _ => by simp only [map_zero]; rfl, fun _ => by simp only [map_zero]; rfl⟩
  | add a b ha hb =>
    refine ⟨fun c h1 h2 => ?_, fun h => ?_⟩
    · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha.1 c h1 h2,
        hb.1 c h1 h2]
    · simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha.2 h, hb.2 h,
        add_zero]
  | tmul s b =>
    induction s using TensorProduct.induction_on with
    | zero =>
      exact ⟨fun c _ _ => by simp only [TensorProduct.zero_tmul, map_zero]; rfl,
        fun _ => by simp only [TensorProduct.zero_tmul, map_zero]; rfl⟩
    | add s t hs ht =>
      refine ⟨fun c h1 h2 => ?_, fun h => ?_⟩
      · simp only [TensorProduct.add_tmul, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hs.1 c h1 h2, ht.1 c h1 h2]
      · simp only [TensorProduct.add_tmul, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hs.2 h, ht.2 h, add_zero]
    | tmul p m =>
      induction m using AddMonoidAlgebra.induction_linear with
      | zero =>
        exact ⟨fun c _ _ => by
            simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]; rfl,
          fun _ => by
            simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]; rfl⟩
      | add s t hs ht =>
        refine ⟨fun c h1 h2 => ?_, fun h => ?_⟩
        · simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs.1 c h1 h2, ht.1 c h1 h2]
        · simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs.2 h, ht.2 h, add_zero]
      | single c' r =>
        have hr : p ⊗ₜ[R] AddMonoidAlgebra.single c' r =
            (r • p) ⊗ₜ[R] AddMonoidAlgebra.single c' (1 : R) := by
          rw [TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hr]
        refine ⟨fun c h1 h2 => ?_, fun h => ?_⟩
        · rw [key, coneTensorCoefficient_tmul, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          have hiff : (π c' = 0 ∧ ν c' = k) ↔ c' = c :=
            ⟨fun h => hinj (Prod.ext (h.1.trans h1.symm) (h.2.trans h2.symm)),
              fun h => by subst h; exact ⟨h1, h2⟩⟩
          by_cases hc : c' = c
          · rw [if_pos (hiff.mpr hc), if_pos hc, one_smul]
          · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, zero_smul]
        · rw [key, if_neg (fun h' => h c' h'.1 h'.2), smul_zero]

/-- The restriction to `Q = b = 0` of the image of `y` under the cone-to-Laurent embedding
vanishes if at every level `y` is represented by cone tensors with no coefficient at a curve
class killed by `π`. -/
theorem coneToLaurentEmbedding_zeroRestriction
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [instTgt : AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hinj : Function.Injective (fun c => (π c, ν c)))
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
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
    (y : src.algebra)
    (hy : ∀ (w : ℤ) (n : ℕ), ∃ z,
      (∀ c, π c = 0 → coneTensorCoefficient (S := Polynomial R) d c (0, ∅) z = 0) ∧
      (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
          ((eqToIso src.algebra_eq).toAlgEquiv y) w) =
        (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData
          (degreewiseCompletionCanonicalMap src.quotData z) w)) :
    coneBulkZeroRestriction tgt ((eqToIso tgt.algebra_eq).toAlgEquiv
      ((coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc wtSrc
        M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1.hom y)) = 0 := by
  classical
  obtain ⟨f, hscalar, hmul, hmatch0, hemb0⟩ :=
    coneToLaurentEmbedding_exists_degreewise R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff
  have hemb := hemb0 y
  have hcomp : ∀ (x : degreewiseBulkCoordinateCompletion src.quotData) (w : ℤ),
      degreewiseCompletionComponent tgt.quotData
          ((degreewiseCompletionAlgHom src.quotData tgt.quotData f hscalar hmul).hom x) w =
        f w (degreewiseCompletionComponent src.quotData x w) := fun x w =>
    degreewiseCompletionComponent_algHom src.quotData tgt.quotData f hscalar hmul x w
  rw [hemb]
  let y' := (eqToIso src.algebra_eq).toAlgEquiv y
  let E := (LinearEquiv.ofBijective (DirectSum.coeLinearMap src.grading) src.quotData.internal).symm
  refine coneBulkZeroRestriction_eq_zero_of_level_zero_rep tgt _ fun w => ?_
  obtain ⟨b, hb⟩ := Quot.exists_rep
    ((tgt.quotData.quotientTowerLimEquiv w
      (f w (degreewiseCompletionComponent src.quotData y' w))).1 0)
  refine ⟨(b : (S ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))), ?_, ?_⟩
  · refine laur.eq_zero_of_coefficient _ fun j k => ?_
    obtain ⟨Lv, hL⟩ := quotientTowerCoefficientMatches_level _ _ w (f w) 0 _ _ (hmatch0 w j k)
    obtain ⟨z, hz0, hz⟩ := hy w Lv
    have ha := quotientTowerLimEquiv_eq_mk_of_canonicalMap src.quotData w
      (degreewiseCompletionComponent src.quotData y' w) z Lv hz
    have hmatch := hL _ (E z w) b ha hb.symm
    refine hmatch.trans ?_
    have hzero : ∀ c, π c = 0 →
        coneTensorCoefficient (S := Polynomial R) d c (0, ∅) (E z w).1 = 0 := by
      intro c hc
      have hmem : ∀ (u : ℤ) (g : src.grading u) (n : ℕ),
          (coneTensorCoefficient (S := Polynomial R) d c (0, ∅) g.1).coeff n ≠ 0 →
            (n : ℤ) * degZ + degSrc c = u := by
        intro u g n hn
        have h := coneTensorCoefficient_mem_grade R (Polynomial R) GPoly M_src degSrc wtSrc d src
          u c (0, ∅) g.1 g.2
        have hb0 : (CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅)).1 = 0 := by
          simp [CountableSuperPolynomialAlgebra.monomialBidegree]
        have := (hGPoly _ _).mp h n hn
        omega
      refine Polynomial.ext fun n => ?_
      rw [Polynomial.coeff_zero]
      by_contra hne
      have hw := hmem w (E z w) n hne
      have hsum : z = ∑ u ∈ (E z).support, ((E z u : src.grading u) : _) := by
        have h1 : DirectSum.coeLinearMap src.grading (E z) = z :=
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap src.grading)
            src.quotData.internal).apply_symm_apply z
        conv_lhs => rw [← h1, ← DirectSum.sum_support_of (E z), map_sum]
        exact Finset.sum_congr rfl fun u _ => DirectSum.coeLinearMap_of _ _ _
      have h0 := congrArg (fun p : Polynomial R => p.coeff n) (hz0 c hc)
      rw [hsum, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
        Finset.sum_eq_single w] at h0
      · exact hne h0
      · intro u _ hu
        by_contra hne'
        exact hu ((hmem u (E z u) n hne').symm.trans hw)
      · intro hw0
        rw [DFinsupp.notMem_support_iff.mp hw0]
        simp only [ZeroMemClass.coe_zero, map_zero, Polynomial.coeff_zero]
    have h := coneTensorCoefficient_zero_coneToLaurentPolyMap π ν hinj d (E z w).1 k
    by_cases hk : ∃ c, π c = 0 ∧ ν c = k
    · obtain ⟨c, h1, h2⟩ := hk
      rw [h.1 c h1 h2, hzero c h1, Polynomial.coeff_zero]
    · rw [h.2 (fun c h1 h2 => hk ⟨c, h1, h2⟩), Polynomial.coeff_zero]
  · rw [hcomp]
    exact limπ_eq_limπ_canonicalMap_of_quotientTowerLimEquiv tgt.quotData w _ b 0 hb.symm

end HodgeAtoms
