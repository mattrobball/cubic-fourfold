module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.bulk_slice_coefficients
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import TauCeti.RingTheory.NovikovSeries.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The slice at a fixed bulk monomial of an element of the graded Novikov and
bulk completion decomposes into homogeneous Novikov series over a transported
exponent monoid: the element is a finite sum of homogeneous components whose
coefficient series at the transported exponents are the slice coefficients and
lie in the expected grading pieces. -/
theorem gradedNovikovBulkSlice_family (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (M' : Type) [AddCommMonoid M'] (degM' : M' →+ ℤ)
    (wt' : M' →+ ℝ) (e : M ≃+ M') (hdeg : ∀ q, degM' (e q) = degM q)
    (hwt : ∀ q, wt' (e q) = wt q)
    (f : gradedNovikovBulkCompletion R H GH M degM wt d) (mb : BulkIndex[d]) :
    ∃ (y : ℤ → gradedNovikovBulkCompletion R H GH M degM wt d)
      (s : ℤ → TauCeti.NovikovSeries H M' wt') (S : Finset ℤ),
      f = ∑ w ∈ S, y w ∧
      (∀ w q, (s w).coeff (e q) = gradedNovikovBulkCoeff R H GH M degM wt d q mb (y w)) ∧
      (∀ w q', (s w).coeff q' ∈
        GH.piece ((w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) - degM' q')) ∧
      (∀ w, w ∉ S → y w = 0) := by
  classical
  let eP₀ : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _)
      ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)
  let GS : ℤ → Submodule R ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP₀.toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hhomog : ∀ (w : ℤ) (y : NativeFilteredGradedModuleCompletion.completion GS FS hFS),
      y ∈ NativeFilteredGradedModuleCompletion.piece GS FS hFS w →
      ∃ s : TauCeti.NovikovSeries H M' wt',
        (∀ q, s.coeff (e q) = gradedNovikovBulkCoeff R H GH M degM wt d q mb y) ∧
        (∀ q', s.coeff q' ∈
          GH.piece ((w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) - degM' q')) := by
    intro w y hy
    obtain ⟨hdeg_mem, hfin⟩ :=
      gradedNovikovBulkCoeff_family R H GH M degM wt d mb w y hy
    have hfin' : ∀ C : ℝ, {q' : M' | gradedNovikovBulkCoeff R H GH M degM wt d
        (e.symm q') mb y ≠ 0 ∧ wt' q' < C}.Finite := by
      intro C
      have hset : {q' : M' | gradedNovikovBulkCoeff R H GH M degM wt d (e.symm q') mb y ≠ 0 ∧
            wt' q' < C} =
          e '' {q : M | gradedNovikovBulkCoeff R H GH M degM wt d q mb y ≠ 0 ∧ wt q < C} := by
        ext q'
        constructor
        · intro hq
          refine ⟨e.symm q', ⟨hq.1, ?_⟩, AddEquiv.apply_symm_apply e q'⟩
          rw [← hwt (e.symm q'), AddEquiv.apply_symm_apply]
          exact hq.2
        · rintro ⟨q, hq, rfl⟩
          exact ⟨by simpa using hq.1, by rw [hwt q]; exact hq.2⟩
      rw [hset]
      exact (hfin C).image e
    let s : TauCeti.NovikovSeries H M' wt' :=
      ⟨fun q' => gradedNovikovBulkCoeff R H GH M degM wt d (e.symm q') mb y, hfin'⟩
    have hscoeff : ∀ q', s.coeff q' =
        gradedNovikovBulkCoeff R H GH M degM wt d (e.symm q') mb y := fun q' => rfl
    refine ⟨s, fun q => ?_, fun q' => ?_⟩
    · rw [hscoeff (e q), AddEquiv.symm_apply_apply]
    · rw [hscoeff]
      have hmem := hdeg_mem (e.symm q')
      have hdegq' : degM' q' = degM (e.symm q') := by
        rw [← hdeg (e.symm q'), AddEquiv.apply_symm_apply]
      have heq : (w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) - degM' q'
          = w - degM (e.symm q') - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
        rw [hdegq']; ring
      rw [heq]
      exact hmem
  have main : ∀ z : ⨁ w : ℤ, ↥(Limits.limit
        (NativeFilteredGradedModuleCompletion.tower GS FS hFS w)),
      ∀ f : NativeFilteredGradedModuleCompletion.completion GS FS hFS,
        NativeFilteredGradedModuleCompletion.equiv GS FS hFS f = z →
      ∃ (y : ℤ → gradedNovikovBulkCompletion R H GH M degM wt d)
        (s : ℤ → TauCeti.NovikovSeries H M' wt') (S : Finset ℤ),
        f = ∑ w ∈ S, y w ∧
        (∀ w q, (s w).coeff (e q) = gradedNovikovBulkCoeff R H GH M degM wt d q mb (y w)) ∧
        (∀ w q', (s w).coeff q' ∈
          GH.piece ((w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) - degM' q')) ∧
        (∀ w, w ∉ S → y w = 0) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero =>
      intro f hf
      have hf0 : f = 0 := by
        apply (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).injective
        rw [hf]
        exact (map_zero _).symm
      refine ⟨fun _ => 0, fun _ => 0, ∅, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_empty]; exact hf0
      · intro w q
        show (0 : TauCeti.NovikovSeries H M' wt').coeff (e q) =
          gradedNovikovBulkCoeff R H GH M degM wt d q mb 0
        rw [TauCeti.NovikovSeries.coeff_zero, map_zero]
      · intro w q'
        show (0 : TauCeti.NovikovSeries H M' wt').coeff q' ∈
          GH.piece ((w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) - degM' q')
        rw [TauCeti.NovikovSeries.coeff_zero]
        exact (GH.piece _).zero_mem
      · intro w _
        rfl
    | of w t =>
      intro f hf
      have hy : f ∈ NativeFilteredGradedModuleCompletion.piece GS FS hFS w := by
        rw [NativeFilteredGradedModuleCompletion.mem_piece_iff]
        intro v n hv
        rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π, hf,
          DirectSum.of_eq_of_ne (β := fun w => ↥(Limits.limit (NativeFilteredGradedModuleCompletion.tower GS FS hFS w))) w v t hv]
        exact map_zero _
      obtain ⟨sw, hswc, hswd⟩ := hhomog w f hy
      refine ⟨fun v => if v = w then f else 0, fun v => if v = w then sw else 0, {w},
        ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_singleton]
        exact (if_pos rfl).symm
      · intro v q
        by_cases hv : v = w
        · subst hv
          dsimp only
          simp only [eq_self_iff_true, ↓reduceIte]
          exact hswc q
        · dsimp only
          simp only [hv, ↓reduceIte, map_zero, TauCeti.NovikovSeries.coeff_zero]
      · intro v q'
        by_cases hv : v = w
        · subst hv
          dsimp only
          simp only [eq_self_iff_true, ↓reduceIte]
          exact hswd q'
        · dsimp only
          simp only [hv, ↓reduceIte, TauCeti.NovikovSeries.coeff_zero]
          exact (GH.piece _).zero_mem
      · intro v hv
        have hv' : v ≠ w := by simpa using hv
        dsimp only
        simp only [hv', ↓reduceIte]
    | add z1 z2 ih1 ih2 =>
      intro f hf
      obtain ⟨y1, s1, S1, hf1, hc1, hd1, hz1⟩ := ih1
        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm z1)
        (LinearEquiv.apply_symm_apply _ _)
      obtain ⟨y2, s2, S2, hf2, hc2, hd2, hz2⟩ := ih2
        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm z2)
        (LinearEquiv.apply_symm_apply _ _)
      have hf12 : f = (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm z1 +
          (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm z2 := by
        apply (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).injective
        simp only [map_add, LinearEquiv.apply_symm_apply]
        exact hf
      refine ⟨fun w => y1 w + y2 w, fun w => s1 w + s2 w, S1 ∪ S2, ?_, ?_, ?_, ?_⟩
      · show f = ∑ w' ∈ S1 ∪ S2, (y1 w' + y2 w')
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left (fun w' _ hw' => hz1 w' hw'),
          ← Finset.sum_subset Finset.subset_union_right (fun w' _ hw' => hz2 w' hw'),
          ← hf1, ← hf2]
        exact hf12
      · intro w q
        dsimp only
        rw [TauCeti.NovikovSeries.coeff_add, hc1 w q, hc2 w q, ← map_add]
      · intro w q'
        dsimp only
        rw [TauCeti.NovikovSeries.coeff_add]
        exact (GH.piece _).add_mem (hd1 w q') (hd2 w q')
      · intro w hw
        have hw1 : w ∉ S1 := fun h => hw (Finset.mem_union_left _ h)
        have hw2 : w ∉ S2 := fun h => hw (Finset.mem_union_right _ h)
        dsimp only
        rw [hz1 w hw1, hz2 w hw2, add_zero]
  exact main (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) f rfl

/-- The slice at a fixed bulk monomial of an element of the graded Novikov and
bulk completion, transported along an additive equivalence of exponent monoids
preserving degrees and weights, is the coefficient family of an element of the
total-degree Novikov completion. -/
theorem gradedNovikovBulkSlice_exists (R : Type) [CommRing R]
    (H : Type) [Ring H] [Algebra R H] [instMod : Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (grading : ℤ → @Submodule R H _ _ (@Algebra.toModule R H _ _ _))
    [SetLike.GradedMonoid grading]
    (hgrading : ∀ i, (grading i : Set H) = (GH.piece i : Set H))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (M' : Type) [AddCommMonoid M'] (degM' : M' →+ ℤ)
    (wt' : M' →+ ℝ) (e : M ≃+ M') (hdeg : ∀ q, degM' (e q) = degM q)
    (hwt : ∀ q, wt' (e q) = wt q)
    (f : gradedNovikovBulkCompletion R H GH M degM wt d) (mb : BulkIndex[d]) :
    ∃ x : totalDegreeNovikovCompletion wt' grading degM',
      ∀ q, (totalDegreeNovikovToSeries wt' grading degM' x).coeff (e q) =
        gradedNovikovBulkCoeff R H GH M degM wt d q mb f := by
  obtain ⟨y, s, S, hfS, hc, hd, -⟩ :=
    @gradedNovikovBulkSlice_family R _ H _ instMod GH M _ degM wt d M' _ degM' wt' e hdeg hwt f mb
  have hmem : ∀ w, s w ∈ totalDegreeNovikovPiece wt' grading degM'
      (w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro w q'
    have h := hd w q'
    show _ ∈ (grading ((w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) -
      degM' q') : Set H)
    rw [hgrading]
    exact SetLike.mem_coe.mpr h
  refine ⟨∑ w ∈ S, DirectSum.of (fun i => ↥(totalDegreeNovikovPiece wt' grading degM' i))
    (w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) ⟨s w, hmem w⟩, fun q => ?_⟩
  have hLHS : (totalDegreeNovikovToSeries wt' grading degM'
        (∑ w ∈ S, DirectSum.of (fun i => ↥(totalDegreeNovikovPiece wt' grading degM' i))
          (w - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) ⟨s w, hmem w⟩)).coeff (e q)
      = ∑ w ∈ S, (s w).coeff (e q) := by
    rw [totalDegreeNovikovCompletion.toSeries_sum_of, TauCeti.NovikovSeries.coeff_sum]
  have hRHS : gradedNovikovBulkCoeff R H GH M degM wt d q mb f
      = ∑ w ∈ S, (s w).coeff (e q) := by
    rw [hfS, map_sum]
    exact Finset.sum_congr rfl fun w _ => (hc w q).symm
  rw [hLHS, hRHS]

end HodgeAtoms
