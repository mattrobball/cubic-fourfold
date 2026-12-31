module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable (R : Type) [CommRing R] {H : Type} [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) {M : Type} [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- Every element of the graded Novikov and bulk completion is a finite sum of
homogeneous elements, one in each graded piece in a finite set of degrees. -/
theorem gradedNovikovBulkCompletion_decomp_piece
    (f : gradedNovikovBulkCompletion R H GH M degM wt d) :
    ∃ (S : Finset ℤ) (y : ℤ → gradedNovikovBulkCompletion R H GH M degM wt d),
      f = ∑ w ∈ S, y w ∧
      (∀ w, y w ∈ gradedNovikovBulkPiece R GH degM wt d w) ∧
      (∀ w ∉ S, y w = 0) := by
  classical
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map
      (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hfy : ∀ w, (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
      (DirectSum.lof R ℤ _ w ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w)) ∈
      gradedNovikovBulkPiece R GH degM wt d w := by
    intro w
    change (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ w ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w)) ∈
      NativeFilteredGradedModuleCompletion.piece GS FS hFS w
    refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS w _).mpr ?_
    intro t n ht
    rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS t n,
      LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne w t _ ht, map_zero]
    rfl
  refine ⟨(NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
    fun w => (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
      (DirectSum.lof R ℤ _ w ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w)),
    ?_, hfy, fun w hw => ?_⟩
  · have h1 : NativeFilteredGradedModuleCompletion.equiv GS FS hFS f =
        ∑ w ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f).support,
          DirectSum.lof R ℤ _ w ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w) := by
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
    nth_rewrite 1 [← (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm_apply_apply f]
    nth_rewrite 1 [h1]
    rw [map_sum]
    rfl
  · have hw0 : (NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w = 0 :=
      DFinsupp.notMem_support_iff.mp hw
    show (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ w ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS f) w)) = 0
    rw [hw0, map_zero, map_zero]

/-- Survival at a stage implies survival at every later stage. -/
theorem gradedNovikovBulkSurvives_mono {n N : ℕ} (hnN : n ≤ N) (mb : BulkIndex[d])
    (h : gradedNovikovBulkSurvives d n mb) : gradedNovikovBulkSurvives d N mb := by
  rw [gradedNovikovBulkSurvives_iff] at h ⊢
  refine ⟨fun a => ⟨fun ha => ?_, fun ha => (h.1 a).2 (by omega)⟩,
    fun a ha => ⟨le_trans (h.2 a ha).1 (by omega), by have h2 := (h.2 a ha).2; omega⟩⟩
  by_cases ha1 : a.1.1 ≤ n + 1
  · have h1 := (h.1 a).1 ha1
    omega
  · have h0 := (h.1 a).2 (by omega)
    omega

/-- A coefficient map given by finitely many homogeneous linear maps applied to
coefficients at shifted Novikov classes (with a constant degree shift and a
weight bound for each component) extends linearly to the graded Novikov and
bulk completion. -/
theorem gradedNovikovBulkCompletion_shift_exists {ι : Type} [Fintype ι]
    (qshift : ι → M → Option M) (L : ι → H →ₗ[R] H) (s e : ι → ℤ) (C : ι → ℝ)
    (hL : ∀ i v u, u ∈ GH.piece v → L i u ∈ GH.piece (v + s i))
    (hdeg : ∀ i q q', qshift i q = some q' → degM q' = degM q + e i)
    (hwt : ∀ i q q', qshift i q = some q' → wt q' ≤ wt q + C i)
    (hinj : ∀ i q q' q'', qshift i q = some q'' → qshift i q' = some q'' → q = q') :
    ∃ Φ : gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (f : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M) (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (Φ f) =
          ∑ i, (match qshift i q with
            | none => 0
            | some q' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q' mb f)) := by
  classical
  have hex : ∀ f : gradedNovikovBulkCompletion R H GH M degM wt d,
      ∃ x : gradedNovikovBulkCompletion R H GH M degM wt d,
        ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x =
          ∑ i, (match qshift i q with
            | none => 0
            | some q' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q' mb f)) := by
    intro f
    obtain ⟨S, y, hf, hypiece, _⟩ := gradedNovikovBulkCompletion_decomp_piece R GH degM wt d f
    have hiw : ∀ (i : ι) (w : ℤ),
        ∃ x : gradedNovikovBulkCompletion R H GH M degM wt d,
          ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x =
            (match qshift i q with
              | none => 0
              | some q' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q' mb (y w))) := by
      intro i w
      refine gradedNovikovBulkCompletion_exists_of_coeff R GH degM wt d (w + s i - e i)
        (fun q mb => match qshift i q with
          | none => 0
          | some q' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q' mb (y w))) ?_ ?_
      · intro q mb
        cases hq : qshift i q with
        | none =>
          exact (GH.piece _).zero_mem
        | some q' =>
          have hmem := gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hypiece w) q' mb
          have hLd := hL i _ _ hmem
          have hdegq' := hdeg i q q' hq
          have hidx : w + s i - e i - degM q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
              (w - degM q' - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) + s i := by
            rw [hdegq']; ring
          rw [hidx]
          exact hLd
      · intro n
        obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) + ∑ i, |C i|)
        have hnN : n ≤ N := by
          have hnn : (0 : ℝ) ≤ ∑ i, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          have h1 : (n : ℝ) < (N : ℝ) := by linarith [hN, hnn]
          exact_mod_cast h1.le
        have hNi : ∀ i, (n : ℝ) + 1 + C i < (N : ℝ) + 1 := by
          intro i
          have hCi2 : |C i| ≤ ∑ j, |C j| :=
            Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
          have hCi : C i ≤ ∑ j, |C j| := le_trans (le_abs_self _) hCi2
          linarith [hN, hCi]
        have hsome : ∀ t : M × BulkIndex[d],
            (match qshift i t.1 with
              | none => 0
              | some q' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q' t.2 (y w))) ≠ 0 →
            ∃ q', qshift i t.1 = some q' := by
          intro t ht
          cases hq : qshift i t.1 with
          | none =>
            rw [hq] at ht
            exact absurd rfl ht
          | some q' => exact ⟨q', rfl⟩
        refine Set.Finite.of_injOn
          (f := fun t : M × BulkIndex[d] => ((qshift i t.1).getD t.1, t.2)) ?_ ?_
          (gradedNovikovBulkCoeff_support_finite R GH degM wt d (y w) N)
        · rintro ⟨q, mb⟩ ⟨hcoeff, hwtq, hsurv⟩
          obtain ⟨q', hq'⟩ := hsome (q, mb) hcoeff
          have hget : (qshift i q).getD q = q' := by rw [hq']; rfl
          refine ⟨?_, ?_, gradedNovikovBulkSurvives_mono d hnN mb hsurv⟩
          · show gradedNovikovBulkCoeff R H GH M degM wt d ((qshift i q).getD q) mb (y w) ≠ 0
            rw [hget]
            intro h0
            apply hcoeff
            show (match qshift i q with
              | none => (0 : H)
              | some q'' => L i (gradedNovikovBulkCoeff R H GH M degM wt d q'' mb (y w))) = 0
            simp [hq', h0]
          · show wt ((qshift i q).getD q) < ((N + 1 : ℕ) : ℝ)
            rw [hget]
            have h1 : wt q + C i < ((N + 1 : ℕ) : ℝ) := by
              push_cast
              push_cast at hwtq
              linarith [hNi i, hwtq]
            exact lt_of_le_of_lt (hwt i q q' hq') h1
        · rintro ⟨q, mb⟩ ⟨hcoeff, -, -⟩ ⟨q₂, mb₂⟩ ⟨hcoeff₂, -, -⟩ hEq
          obtain ⟨q', hq'⟩ := hsome (q, mb) hcoeff
          obtain ⟨q₂', hq₂'⟩ := hsome (q₂, mb₂) hcoeff₂
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨h1, h2⟩ := hEq
          have hqq : q' = q₂' := by simpa [hq', hq₂'] using h1
          exact Prod.ext (hinj i q q₂ q' hq' (hqq ▸ hq₂')) h2
    choose xiw hxiw using hiw
    refine ⟨∑ i, ∑ w ∈ S, xiw i w, fun q mb => ?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    cases hq : qshift i q with
    | none =>
      simp [hq, hxiw]
    | some q' =>
      have hterm : ∀ w, gradedNovikovBulkCoeff R H GH M degM wt d q mb (xiw i w) =
          L i (gradedNovikovBulkCoeff R H GH M degM wt d q' mb (y w)) := by
        intro w
        rw [hxiw i w q mb, hq]
      rw [Finset.sum_congr rfl (fun w _ => hterm w), ← map_sum]
      congr 1
      conv_rhs => rw [hf]
      rw [map_sum]
  choose Φfun hΦfun using hex
  refine ⟨{ toFun := Φfun, map_add' := ?_, map_smul' := ?_ }, fun f q mb => hΦfun f q mb⟩
  · intro a b
    apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
    intro q mb
    rw [hΦfun (a + b) q mb, map_add, hΦfun a q mb, hΦfun b q mb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hq : qshift i q with
    | none => simp [hq]
    | some q' => simp [hq, map_add]
  · intro c a
    apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
    intro q mb
    rw [hΦfun (c • a) q mb, map_smul, hΦfun a q mb]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hq : qshift i q with
    | none => simp [hq]
    | some q' => simp [hq, map_smul]

end HodgeAtoms
