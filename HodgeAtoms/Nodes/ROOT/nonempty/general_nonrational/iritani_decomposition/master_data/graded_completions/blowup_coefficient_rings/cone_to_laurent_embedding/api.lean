module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom

public section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The level at which a cone-bulk coefficient is read sees its curve class and bulk monomial. -/
theorem coneBulkCoefficientLevel_surviving
    {M : Type} [AddCommMonoid M] (wt : M →+ ℝ) {d : {a : ℕ // 0 < a} → ℕ} (q : M)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    wt q < ((coneBulkCoefficientLevel wt q mb + 1 : ℕ) : ℝ) ∧
      (∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
        (a.1.1 ≤ coneBulkCoefficientLevel wt q mb + 1 →
            mb.1 a < coneBulkCoefficientLevel wt q mb + 1) ∧
          (coneBulkCoefficientLevel wt q mb + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ coneBulkCoefficientLevel wt q mb + 1 ∧
        0 < coneBulkCoefficientLevel wt q mb) := by
  have hn : coneBulkCoefficientLevel wt q mb = max (Nat.floor (max 0 (wt q)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1) := rfl
  obtain ⟨n, hnn⟩ : ∃ n, n = coneBulkCoefficientLevel wt q mb := ⟨_, rfl⟩
  rw [← hnn]
  have h1 : Nat.floor (max 0 (wt q)) ≤ n := by
    rw [hnn, hn]
    exact le_max_left _ _
  have h2 : max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1 ≤ n := by
    rw [hnn, hn]
    exact le_max_right _ _
  refine ⟨?_, fun a => ?_, fun a ha => ?_⟩
  · have h3 : wt q < (Nat.floor (max 0 (wt q)) : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_right 0 (wt q)) (Nat.lt_floor_add_one _)
    have h4 : (Nat.floor (max 0 (wt q)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  · by_cases ha : mb.1 a = 0
    · exact ⟨fun _ => by omega, fun _ => ha⟩
    · have h5 : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
        Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) (Finsupp.mem_support_iff.mpr ha)
      have h6 := le_max_left (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
        (mb.2.sup fun a => a.1.1)
      exact ⟨fun _ => by omega, fun _ => by omega⟩
  · have h5 : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
    have h6 := le_max_right (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
      (mb.2.sup fun a => a.1.1)
    exact ⟨by omega, by omega⟩

/-- A curve monomial with a homogeneous scalar is homogeneous in the raw cone-bulk ring. -/
theorem coneBulkMonomial_mem_grading
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (s : S) (i : ℤ) (hs : s ∈ GS i) (c : M) :
    ((s ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) ∈
      data.grading (i + degM c) := by
  obtain ⟨hS, hG⟩ := data.grading_eq
  let Gs : TauCeti.InternalGrading R S ℤ := ⟨GS, hS⟩
  let Gm : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let Gb : TauCeti.InternalGrading R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) ℤ :=
    ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
      (superPolyBulkFiltration R d).2.1⟩
  have hm : AddMonoidAlgebra.single c (1 : R) ∈ Gm.piece (degM c) :=
    AddMonoidAlgebra.single_mem_gradeBy degM c 1
  have hb : (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) ∈ Gb.piece 0 :=
    (superPolyBulkFiltration R d).2.2.1
  rw [hG]
  simpa only [add_zero] using
    TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
      (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm (x := s) hs hm) hb

variable (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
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

include hinj in
/-- The cone-to-Laurent embedding sends the canonical image of a homogeneous polynomial element to
the canonical image of any homogeneous target element with the same scalar coefficients. -/
theorem coneToLaurentEmbedding_canonicalMap (w : ℤ) (a : src.grading w) (b : tgt.grading w)
    (hab : ∀ (q : M_tgt)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (j : ℕ) (k : ℤ),
      laur.coefficient j k (coneTensorCoefficient (R := R) (S := S) (M := M_tgt) d q mb b.1) =
        ((coneTensorCoefficient (R := R) (S := LaurentPolynomial (Polynomial R)) (M := M_tgt) d q mb
          (coneToLaurentPolyMap R π ν
            (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
              ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) a.1)).coeff k).coeff j) :
    (eqToHom src.algebra_eq.symm ≫
          (coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
            wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1 ≫
          eqToHom tgt.algebra_eq).hom
        (degreewiseCompletionCanonicalMap src.quotData a.1) =
      degreewiseCompletionCanonicalMap tgt.quotData b.1 := by
  classical
  have key : ∃ (f : ∀ w : ℤ, (src.quotData.quotientTower w).lim →ₗ[R]
        (tgt.quotData.quotientTower w).lim)
      (hs : ∀ c : R, f 0 (src.quotData.scalarSequence c) = tgt.quotData.scalarSequence c)
      (hm : ∀ (u v : ℤ) (x : (src.quotData.quotientTower u).lim)
        (y : (src.quotData.quotientTower v).lim),
        f (u + v) (src.quotData.coordinatewiseProduct u v x y) =
          tgt.quotData.coordinatewiseProduct u v (f u x) (f v y)),
      (∀ (w : ℤ) (N j : ℕ) (k : ℤ) (q : M_tgt)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        wtTgt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        quotientTowerCoefficientMatches src.quotData tgt.quotData w (f w) N
          (fun a : src.grading w =>
            ((coneTensorCoefficient (R := R) (S := LaurentPolynomial (Polynomial R)) (M := M_tgt)
              d q mb (coneToLaurentPolyMap R π ν
                (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
                  ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) a.1)).coeff k).coeff j)
          (fun b : tgt.grading w =>
            laur.coefficient j k (coneTensorCoefficient (R := R) (S := S) (M := M_tgt) d q mb b.1))) ∧
      (coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
          wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1 =
        eqToHom src.algebra_eq ≫ degreewiseCompletionAlgHom src.quotData tgt.quotData f hs hm ≫
          eqToHom tgt.algebra_eq.symm := by
    have hext := coneToLaurentExtension R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hdeg hcutoff
    refine ⟨Classical.choose hext, (Classical.choose_spec hext).1, (Classical.choose_spec hext).2.1,
      (Classical.choose_spec hext).2.2, ?_⟩
    unfold coneToLaurentEmbedding
    cases src
    cases tgt
    subst_vars
    rfl
  obtain ⟨f, hs, hm, hmatch, heq⟩ := key
  rw [heq]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  let : Ring (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) := Algebra.TensorProduct.instRing
  let : Algebra R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) :=
    Algebra.TensorProduct.instAlgebra
  let : Ring (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) := Algebra.TensorProduct.instRing
  let : Algebra R (Polynomial R ⊗[R] AddMonoidAlgebra R M_src) := Algebra.TensorProduct.instAlgebra
  let : Ring ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
    Algebra.TensorProduct.instRing
  let : Algebra R ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
    Algebra.TensorProduct.instAlgebra
  obtain ⟨y, hy⟩ : ∃ y : (src.quotData.quotientTower w).lim,
      y = TauCeti.ModuleTower.toLimQuotients _ (src.quotData.kernel_antitone w) a := ⟨_, rfl⟩
  have hcan : degreewiseCompletionCanonicalMap src.quotData a.1 =
      degreewiseCompletionOf src.quotData w y := by
    rw [degreewiseCompletionOf, hy]
    exact (degreewiseCompletionCanonicalMap_of_mem src.quotData w a).trans
      (DirectSum.lof_eq_of R ℤ (fun u => ↥((src.quotData.quotientTower u).lim)) w _).symm
  have happ : (degreewiseCompletionAlgHom src.quotData tgt.quotData f hs hm).hom
      (degreewiseCompletionOf src.quotData w y) = degreewiseCompletionOf tgt.quotData w (f w y) := by
    rw [degreewiseCompletionOf, degreewiseCompletionOf]
    change DirectSum.toModule R ℤ _
      (fun w => (DirectSum.lof R ℤ (fun j => ↥((tgt.quotData.quotientTower j).lim)) w).comp (f w))
      (DirectSum.lof R ℤ (fun j => ↥((src.quotData.quotientTower j).lim)) w y) =
        DirectSum.lof R ℤ (fun j => ↥((tgt.quotData.quotientTower j).lim)) w (f w y)
    simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
  rw [hcan, happ]
  apply sub_eq_zero.mp
  refine coneBulkCoefficient_separation tgt _ fun q mb => ?_
  rw [map_sub, sub_eq_zero, finiteConeBulkCoefficientCanonical]
  obtain ⟨n, hn⟩ : ∃ n, n = coneBulkCoefficientLevel wtTgt q mb := ⟨_, rfl⟩
  obtain ⟨hq, hsur⟩ := coneBulkCoefficientLevel_surviving wtTgt q mb
  rw [← hn] at hq hsur
  obtain ⟨b', hb'⟩ := degreewiseCompletion_exists_rep tgt.quotData n w (f w y)
  rw [coneBulkCoefficient_eq_levelLift]
  subst hn
  rw [degreewiseCompletionLevelLift_of tgt.quotData _ _ _ w (f w y) b' hb']
  rw [← sub_eq_zero]
  refine laur.eq_zero_of_coefficient _ fun j k => ?_
  rw [map_sub, sub_eq_zero]
  obtain ⟨K₀, hK⟩ := hmatch w _ j k q mb hq hsur
  refine (hK ((src.quotData.quotientTowerLimEquiv w) y) a b' ?_ ?_).trans (hab q mb j k).symm
  · change TauCeti.ModuleTower.quotientsObjEquiv _ (src.quotData.kernel_antitone w) K₀
      (y.val K₀) = _
    rw [hy, TauCeti.ModuleTower.coe_toLimQuotients_apply,
      TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  · show (tgt.quotData.quotientTowerLimEquiv w (f w ((src.quotData.quotientTowerLimEquiv w).symm
        (src.quotData.quotientTowerLimEquiv w y)))).1 _ = _
    rw [LinearEquiv.symm_apply_apply]
    exact hb'

include hGPoly hinj in
/-- The cone-to-Laurent embedding sends the curve monomial of a class `c` to the monomial of its
image class, with the Laurent variable to the power `ν c`. -/
theorem coneToLaurentEmbedding_monomial (c : M_src) :
    (eqToHom src.algebra_eq.symm ≫
          (coneToLaurentEmbedding R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly M_src degSrc
            wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff).1 ≫
          eqToHom tgt.algebra_eq).hom
        (degreewiseCompletionCanonicalMap src.quotData
          (((1 : Polynomial R) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)) =
      degreewiseCompletionCanonicalMap tgt.quotData
        ((laur.polynomialMap (LaurentPolynomial.T (ν c)) ⊗ₜ[R]
          AddMonoidAlgebra.single (π c) (1 : R)) ⊗ₜ[R] 1) := by
  classical
  have hone : (1 : Polynomial R) ∈ GPoly 0 := by
    refine (hGPoly 0 1).mpr fun j hj => ?_
    rw [Polynomial.coeff_one] at hj
    obtain rfl : j = 0 := by
      by_contra h
      exact hj (if_neg h)
    simp
  have hT : ∀ (k : ℤ) (j : ℕ),
      ((LaurentPolynomial.T (ν c) : LaurentPolynomial (Polynomial R)).coeff k).coeff j ≠ 0 →
        (j : ℤ) * degZ + k * degA = ν c * degA := by
    intro k j h
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
    split_ifs at h with hk
    · rw [Polynomial.coeff_one] at h
      split_ifs at h with hj
      · subst hj hk
        simp
      · exact absurd rfl h
    · exact absurd (Polynomial.coeff_zero j) h
  have hsmem : laur.polynomialMap (LaurentPolynomial.T (ν c)) ∈ GS (ν c * degA) := by
    rw [laur.polynomialMap_eq (ν c * degA) ⟨LaurentPolynomial.T (ν c), hT⟩]
    exact SetLike.coe_mem _
  have ha := coneBulkMonomial_mem_grading src (1 : Polynomial R) 0 hone c
  rw [zero_add] at ha
  have hb := coneBulkMonomial_mem_grading tgt (laur.polynomialMap (LaurentPolynomial.T (ν c)))
    (ν c * degA) hsmem (π c)
  rw [add_comm, hdeg c] at hb
  refine coneToLaurentEmbedding_canonicalMap R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
    M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt hfin_tgt π ν hinj hdeg hcutoff (degSrc c)
    ⟨_, ha⟩ ⟨_, hb⟩ fun q mb j k => ?_
  let : Ring (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) := Algebra.TensorProduct.instRing
  let : Algebra R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) :=
    Algebra.TensorProduct.instAlgebra
  dsimp only
  rw [coneToLaurentPolyMap_tmul_single, map_one, one_mul, coneTensorCoefficient_tmul,
    coneTensorCoefficient_tmul]
  rw [map_smul, map_smul, laur.coefficient_polynomialMap_of_homogeneous (ν c * degA) _ hT]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Polynomial.coeff_smul]

end HodgeAtoms.BlowupCoefficientRings
