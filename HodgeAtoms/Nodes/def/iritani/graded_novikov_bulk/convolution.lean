module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public noncomputable section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

variable (R : Type) [CommRing R] {H : Type} [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M]
  (degM : M →+ ℤ) (wt : M →+ ℝ)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- The convolution operator of a homogeneous kernel on one homogeneous piece
of the graded Novikov and bulk completion. -/
theorem gradedNovikovBulkConvolution_pieceMap (hwt : ∀ q, 0 ≤ wt q)
    (K : M → BulkIndex[d] → (H →ₗ[R] H)) (s : ℤ)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + s - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (hKfin : ∀ B : ℝ, {q : M | wt q < B ∧ ∃ μ, K q μ ≠ 0}.Finite) (w : ℤ) :
    ∃ Φ : (gradedNovikovBulkPiece R GH degM wt d w) →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (a : gradedNovikovBulkPiece R GH degM wt d w) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (Φ a) =
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) a.1) := by
  classical
  have hbd : ∀ μ : BulkIndex[d], (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1 =
      μ.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
        μ.2.sum (fun a => 2 - (d a.1 : ℤ)) :=
    fun μ => rfl
  have hhom_a : ∀ (a : gradedNovikovBulkPiece R GH degM wt d w) (q : M) (mb : BulkIndex[d]),
      (∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K e.1 (p.1, t)
          (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) a.1)) ∈
        GH.piece (w + s - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro a q mb
    refine (GH.piece _).sum_mem fun e he => (GH.piece _).sum_mem fun p hp =>
      (GH.piece _).sum_mem fun t ht => ?_
    have hmem_ant : e.1 + e.2 = q := Finset.mem_antidiagonal.mp he
    have hmem_antp : p.1 + p.2 = mb.1 := Finset.mem_antidiagonal.mp hp
    have ht_sub : t ⊆ mb.2 := Finset.mem_powerset.mp ht
    have hdeg : degM e.1 + degM e.2 = degM q := by
      have h1 := congrArg degM hmem_ant
      rwa [map_add] at h1
    have hbulk : (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 +
        (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, mb.2 \ t)).1 =
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
      have hsum1 : (p.1.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) +
          p.2.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) =
          mb.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) := by
        rw [← hmem_antp]
        exact (Finsupp.sum_add_index (fun a _ => by simp)
          (fun a _ b₁ b₂ => by push_cast; ring)).symm
      have hdisj : Disjoint t (mb.2 \ t) :=
        Finset.disjoint_left.mpr (fun a ha1 ha2 => (Finset.mem_sdiff.mp ha2).2 ha1)
      have hsum2 : t.sum (fun a => 2 - (d a.1 : ℤ)) +
          (mb.2 \ t).sum (fun a => 2 - (d a.1 : ℤ)) =
          mb.2.sum (fun a => 2 - (d a.1 : ℤ)) := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset ht_sub]
      rw [hbd, hbd, hbd]
      dsimp only
      omega
    have hcoeff_mem := gradedNovikovBulkCoeff_mem_piece R GH degM wt d a.2 e.2 (p.2, mb.2 \ t)
    have hKmem := hK e.1 (p.1, t) _ _ hcoeff_mem
    have hidx : (w - degM e.2 -
          (CountableSuperPolynomialAlgebra.monomialBidegree d (p.2, mb.2 \ t)).1) +
        s - degM e.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d (p.1, t)).1 =
        w + s - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by omega
    rw [hidx] at hKmem
    have hsmem := (GH.piece _).smul_mem (oddMonomialSign d (mb.2 \ t) t : R) hKmem
    rwa [Int.cast_smul_eq_zsmul] at hsmem
  have hfin_a : ∀ (a : gradedNovikovBulkPiece R GH degM wt d w) (n : ℕ),
      {t : M × BulkIndex[d] |
        (∑ e ∈ Finset.antidiagonal t.1, ∑ p ∈ Finset.antidiagonal t.2.1,
          ∑ u ∈ t.2.2.powerset,
            oddMonomialSign d (t.2.2 \ u) u • K e.1 (p.1, u)
              (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, t.2.2 \ u) a.1)) ≠ 0 ∧
          wt t.1 < ((n + 1 : ℕ) : ℝ) ∧ gradedNovikovBulkSurvives d n t.2}.Finite := by
    intro a n
    have hTfin_even : {a' : EvenIdx[d] | a'.1.1 ≤ n + 1}.Finite := by
      apply Set.Finite.preimage (f := fun a' : EvenIdx[d] => a'.1.1) ?_ (Set.finite_Iic (n + 1))
      intro a1 _ a2 _ h
      exact Subtype.ext (Subtype.ext h)
    have hTfin_odd : {a' : OddIdx[d] | a'.1.1 ≤ n + 1}.Finite := by
      apply Set.Finite.preimage (f := fun a' : OddIdx[d] => a'.1.1) ?_ (Set.finite_Iic (n + 1))
      intro a1 _ a2 _ h
      exact Subtype.ext (Subtype.ext h)
    have hP1fin : {p1 : EvenIdx[d] →₀ ℕ | (∀ a, a.1.1 ≤ n + 1 → p1 a < n + 1) ∧
        (∀ a, n + 1 < a.1.1 → p1 a = 0)}.Finite := by
      haveI : Fintype {a' : EvenIdx[d] // a'.1.1 ≤ n + 1} := hTfin_even.fintype
      haveI : Finite {a' : EvenIdx[d] // a'.1.1 ≤ n + 1} := Finite.of_fintype _
      apply Set.Finite.of_finite_image
        (f := fun p1 (a' : {a' : EvenIdx[d] // a'.1.1 ≤ n + 1}) => p1 a'.1) ?_ ?_
      · apply Set.Finite.subset (Set.Finite.pi (fun _ => Set.finite_Iio (n + 1)))
        rintro _ ⟨p1, hp1, rfl⟩
        rw [Set.mem_univ_pi]
        intro a'
        exact Set.mem_Iio.mpr (hp1.1 a'.1 a'.2)
      · intro f1 hf1 f2 hf2 h
        ext a
        by_cases ha : a.1.1 ≤ n + 1
        · exact congrFun h ⟨a, ha⟩
        · have h1 : f1 a = 0 := hf1.2 a (by omega)
          have h2 : f2 a = 0 := hf2.2 a (by omega)
          rw [h1, h2]
    have hOddfin : {t : Finset OddIdx[d] | ∀ a ∈ t, a.1.1 ≤ n + 1}.Finite := by
      haveI : Fintype {a' : OddIdx[d] // a'.1.1 ≤ n + 1} := hTfin_odd.fintype
      apply Set.Finite.subset
        (Finset.finite_toSet ((Set.toFinset {a' : OddIdx[d] | a'.1.1 ≤ n + 1}).powerset))
      intro t ht
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (fun a ha =>
        Set.mem_toFinset.mpr (ht a ha)))
    have hE1fin : {e1 : M | wt e1 < ((n + 1 : ℕ) : ℝ) ∧ ∃ μ, K e1 μ ≠ 0}.Finite := hKfin _
    have hS2fin : {u : M × BulkIndex[d] |
        gradedNovikovBulkCoeff R H GH M degM wt d u.1 u.2 a.1 ≠ 0 ∧
          wt u.1 < ((n + 1 : ℕ) : ℝ) ∧ gradedNovikovBulkSurvives d n u.2}.Finite :=
      gradedNovikovBulkCoeff_support_finite R GH degM wt d a.1 n
    apply Set.Finite.subset (((hE1fin.prod (hS2fin.prod (hP1fin.prod hOddfin))).image
      (fun u : M × (M × BulkIndex[d]) × (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d] =>
        (u.1 + u.2.1.1, (u.2.2.1 + u.2.1.2.1, u.2.2.2 ∪ u.2.1.2.2)))))
    rintro t ht
    obtain ⟨hcne, hwt_t, hsurv_t⟩ := ht
    by_cases hex : ∃ (e : M × M) (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ))
        (u : Finset OddIdx[d]), e ∈ Finset.antidiagonal t.1 ∧ p ∈ Finset.antidiagonal t.2.1 ∧
        u ∈ t.2.2.powerset ∧ oddMonomialSign d (t.2.2 \ u) u • K e.1 (p.1, u)
          (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, t.2.2 \ u) a.1) ≠ 0
    · obtain ⟨e, p, u, he, hp, hu, hne⟩ := hex
      have heq : e.1 + e.2 = t.1 := Finset.mem_antidiagonal.mp he
      have hpq : p.1 + p.2 = t.2.1 := Finset.mem_antidiagonal.mp hp
      have hu_sub : u ⊆ t.2.2 := Finset.mem_powerset.mp hu
      have hKne : K e.1 (p.1, u)
          (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, t.2.2 \ u) a.1) ≠ 0 :=
        fun hh => hne (by rw [hh, smul_zero])
      have hcoeffne : gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, t.2.2 \ u) a.1 ≠ 0 :=
        fun hh => hKne (by rw [hh, map_zero])
      have hKmapne : K e.1 (p.1, u) ≠ 0 := fun hh => hKne (by simp [hh])
      have hwt_sum : wt e.1 + wt e.2 = wt t.1 := by
        have h1 := congrArg wt heq
        rwa [map_add] at h1
      have hsurv_t' := (gradedNovikovBulkSurvives_iff d n t.2).mp hsurv_t
      have hsurv2 : gradedNovikovBulkSurvives d n (p.2, t.2.2 \ u) := by
        refine (gradedNovikovBulkSurvives_iff d n (p.2, t.2.2 \ u)).mpr ⟨?_, ?_⟩
        · intro a'
          have hle : p.2 a' ≤ t.2.1 a' := by
            have h1 : p.1 a' + p.2 a' = t.2.1 a' := by
              simpa using congrFun (congrArg DFunLike.coe hpq) a'
            omega
          constructor
          · intro h1
            have h2 := (hsurv_t'.1 a').1 h1
            dsimp only
            omega
          · intro h1
            have h2 := (hsurv_t'.1 a').2 h1
            dsimp only
            omega
        · intro a' ha'
          exact hsurv_t'.2 a' (Finset.mem_sdiff.mp ha').1
      have hp1mem : p.1 ∈ {p1 : EvenIdx[d] →₀ ℕ | (∀ a, a.1.1 ≤ n + 1 → p1 a < n + 1) ∧
          (∀ a, n + 1 < a.1.1 → p1 a = 0)} := by
        constructor
        · intro a' h1
          have hle : p.1 a' ≤ t.2.1 a' := by
            have h1' : p.1 a' + p.2 a' = t.2.1 a' := by
              simpa using congrFun (congrArg DFunLike.coe hpq) a'
            omega
          have h2 := (hsurv_t'.1 a').1 h1
          omega
        · intro a' h1
          have hle : p.1 a' + p.2 a' = t.2.1 a' := by
            simpa using congrFun (congrArg DFunLike.coe hpq) a'
          have h2 := (hsurv_t'.1 a').2 h1
          omega
      refine ⟨(e.1, (e.2, (p.2, t.2.2 \ u)), p.1, u), ⟨?_, ?_, hp1mem, ?_⟩, ?_⟩
      · refine ⟨?_, (p.1, u), hKmapne⟩
        have h2 := hwt e.2
        linarith
      · refine ⟨hcoeffne, ?_, hsurv2⟩
        have h2 := hwt e.1
        linarith
      · intro a' ha'
        exact (hsurv_t'.2 a' (hu_sub ha')).1
      · exact Prod.ext heq (Prod.ext hpq (Finset.union_sdiff_of_subset hu_sub))
    · exfalso
      apply hcne
      apply Finset.sum_eq_zero
      intro e he
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro u hu
      by_contra hne
      exact hex ⟨e, p, u, he, hp, hu, hne⟩
  refine ⟨{
    toFun := fun a => (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
      (hhom_a a) (hfin_a a)).exists.choose
    map_add' := by
      intro a b
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q mb
      rw [map_add]
      change gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
            (hhom_a (a + b)) (hfin_a (a + b))).exists.choose) =
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
            (hhom_a a) (hfin_a a)).exists.choose) +
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
            (hhom_a b) (hfin_a b)).exists.choose)
      rw [(gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
          (hhom_a (a + b)) (hfin_a (a + b))).exists.choose_spec q mb,
        (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
          (hhom_a a) (hfin_a a)).exists.choose_spec q mb,
        (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
          (hhom_a b) (hfin_a b)).exists.choose_spec q mb]
      simp only [Submodule.coe_add, map_add, ← Int.cast_smul_eq_zsmul, smul_add,
        Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q mb
      rw [map_smul]
      change gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
            (hhom_a (r • a)) (hfin_a (r • a))).exists.choose) =
        (RingHom.id R) r • gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
            (hhom_a a) (hfin_a a)).exists.choose)
      rw [(gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
          (hhom_a (r • a)) (hfin_a (r • a))).exists.choose_spec q mb,
        (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
          (hhom_a a) (hfin_a a)).exists.choose_spec q mb]
      simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, ← Int.cast_smul_eq_zsmul,
        Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro t _
      exact smul_comm _ _ _ }, fun a q mb =>
    (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d (w + s) _
      (hhom_a a) (hfin_a a)).exists.choose_spec q mb⟩

/-- The convolution operator of a homogeneous kernel on the graded Novikov
and bulk completion. -/
theorem gradedNovikovBulkConvolution_exists (hwt : ∀ q, 0 ≤ wt q)
    (K : M → BulkIndex[d] → (H →ₗ[R] H)) (s : ℤ)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + s - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (hKfin : ∀ B : ℝ, {q : M | wt q < B ∧ ∃ μ, K q μ ≠ 0}.Finite) :
    ∃ F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (F f) =
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) f) := by
  classical
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map
      (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hpieceMap : ∀ w : ℤ, ∃ Φ : (gradedNovikovBulkPiece R GH degM wt d w) →ₗ[R]
      gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (a : gradedNovikovBulkPiece R GH degM wt d w) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (Φ a) =
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) a.1) :=
    fun w => gradedNovikovBulkConvolution_pieceMap R GH degM wt d hwt K s hK hKfin w
  choose Φ hΦ using hpieceMap
  have hmem_lof : ∀ (w : ℤ)
      (a : ↥(CategoryTheory.Limits.limit
        (NativeFilteredGradedModuleCompletion.tower GS FS hFS w))),
      (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ w a) ∈
        NativeFilteredGradedModuleCompletion.piece GS FS hFS w := by
    intro w a
    change (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ w a) ∈
      NativeFilteredGradedModuleCompletion.piece GS FS hFS w
    refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS w _).mpr ?_
    intro v n hv
    rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS v n,
      LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne w v _ hv, map_zero]
    rfl
  refine ⟨((DirectSum.toModule R ℤ _ (fun w => (Φ w).comp
    (LinearMap.codRestrict (gradedNovikovBulkPiece R GH degM wt d w)
      ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm.toLinearMap.comp
        (DirectSum.lof R ℤ _ w)) (fun a => hmem_lof w a)))).comp
    (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).toLinearMap :
    gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
      gradedNovikovBulkCompletion R H GH M degM wt d), ?_⟩
  intro f q mb
  have h1 : NativeFilteredGradedModuleCompletion.equiv GS FS hFS f =
      ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v) := by
    apply DFinsupp.ext
    intro v
    rw [DirectSum.sum_apply]
    by_cases hv : v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support
    · rw [Finset.sum_eq_single v]
      · simp [DirectSum.lof_eq_of]
      · intro w' _ hne
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w' v _ (Ne.symm hne)]
      · intro hnot; exact absurd hv hnot
    · rw [DFinsupp.notMem_support_iff.mp hv]
      symm
      refine Finset.sum_eq_zero fun w' hw' => ?_
      simp [DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne w' v _ (fun h => hv (h.symm ▸ hw'))]
  have hxsum : f = ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
      (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v)) := by
    nth_rewrite 1 [← (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm_apply_apply f]
    nth_rewrite 1 [h1]
    rw [map_sum]
  have hcoeff_f : gradedNovikovBulkCoeff R H GH M degM wt d q mb f =
      ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v))) := by
    nth_rewrite 1 [hxsum]
    exact map_sum _ _ _
  have hcoeff_gen : ∀ (qq : M) (mm : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d qq mm f =
        ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
          gradedNovikovBulkCoeff R H GH M degM wt d qq mm
            ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
              (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v))) := by
    intro qq mm
    nth_rewrite 1 [hxsum]
    exact map_sum _ _ _
  have hswap : (∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t)
                    ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                      (DirectSum.lof R ℤ _ v
                        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v))))) =
        ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
          ∑ t ∈ mb.2.powerset,
            ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t)
                    ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                      (DirectSum.lof R ℤ _ v
                        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v)))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact Finset.sum_comm
  show gradedNovikovBulkCoeff R H GH M degM wt d q mb
      ((DirectSum.toModule R ℤ _ (fun w => (Φ w).comp
        (LinearMap.codRestrict (gradedNovikovBulkPiece R GH degM wt d w)
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm.toLinearMap.comp
            (DirectSum.lof R ℤ _ w)) (fun a => hmem_lof w a))))
        (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f)) = _
  have hstep1 : gradedNovikovBulkCoeff R H GH M degM wt d q mb
        ((DirectSum.toModule R ℤ _ (fun w => (Φ w).comp
          (LinearMap.codRestrict (gradedNovikovBulkPiece R GH degM wt d w)
            ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm.toLinearMap.comp
              (DirectSum.lof R ℤ _ w)) (fun a => hmem_lof w a))))
          (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f)) =
      ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          (Φ v (Subtype.mk ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v)))
            (hmem_lof v _))) := by
    nth_rewrite 1 [h1]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [DirectSum.toModule_lof]
    rfl
  have hstep2 : (∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          (Φ v (Subtype.mk ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v)))
            (hmem_lof v _)))) =
      ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
          ∑ t ∈ mb.2.powerset,
            oddMonomialSign d (mb.2 \ t) t •
              K e.1 (p.1, t)
                (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t)
                  ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                    (DirectSum.lof R ℤ _ v
                      ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v)))) :=
    Finset.sum_congr rfl (fun v _ => hΦ v _ q mb)
  have hstep3 : (∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
        ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
          ∑ t ∈ mb.2.powerset,
            oddMonomialSign d (mb.2 \ t) t •
              K e.1 (p.1, t)
                (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t)
                  ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                    (DirectSum.lof R ℤ _ v
                      ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) v))))) =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
        ∑ t ∈ mb.2.powerset,
          oddMonomialSign d (mb.2 \ t) t •
            K e.1 (p.1, t)
              (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) f) := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro t _
    simp only [← Int.cast_smul_eq_zsmul, ← Finset.smul_sum, ← map_sum, ← hcoeff_f, ← hxsum]
    congr 1
    congr 1
    exact (hcoeff_gen e.2 (p.2, mb.2 \ t)).symm
  exact hstep1.trans (hstep2.trans hstep3)

/-- A homogeneous kernel on the graded Novikov and bulk completion defines a
unique completed convolution operator: its coefficient at `(q, mb)` is the
signed sum over antidiagonal decompositions of `q` and `mb`. -/
@[blueprint "graded_novikov_bulk_convolution_exists"]
theorem gradedNovikovBulkConvolution_existsUnique (hwt : ∀ q, 0 ≤ wt q)
    (K : M → BulkIndex[d] → (H →ₗ[R] H)) (s : ℤ)
    (hK : ∀ (q : M) (μ : BulkIndex[d]) (w : ℤ) (v : H), v ∈ GH.piece w →
      K q μ v ∈ GH.piece (w + s - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d μ).1))
    (hKfin : ∀ B : ℝ, {q : M | wt q < B ∧ ∃ μ, K q μ ≠ 0}.Finite) :
    ∃! F : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (F f) =
          ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1,
            ∑ t ∈ mb.2.powerset,
              oddMonomialSign d (mb.2 \ t) t •
                K e.1 (p.1, t)
                  (gradedNovikovBulkCoeff R H GH M degM wt d e.2 (p.2, mb.2 \ t) f) := by
  obtain ⟨F, hF⟩ := gradedNovikovBulkConvolution_exists R GH degM wt d hwt K s hK hKfin
  refine ⟨F, hF, fun F' hF' => ?_⟩
  apply LinearMap.ext
  intro f
  apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
  intro q mb
  rw [hF' f q mb, hF f q mb]

end HodgeAtoms
