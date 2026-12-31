module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCoeff_stage.api
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

open scoped TensorProduct

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

section
variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- Multiplication by a single Novikov monomial `Q^δ` on a graded Novikov and bulk completion:
an `R`-linear endomorphism shifting the Novikov degree of every coefficient by `δ`. -/
@[blueprint "graded_novikov_bulk_monomial_action_exists_unique.single_shift"]
theorem gradedNovikovBulkMonomialShift_exists [IsCancelAdd M] (hwt : ∀ m, 0 ≤ wt m) (δ : M) :
    ∃ φ : Module.End R (gradedNovikovBulkCompletion R H GH M degM wt d),
      ∀ (x : gradedNovikovBulkCompletion R H GH M degM wt d) (q : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb (φ x) =
          ∑ᶠ p : {p : M // p + δ = q}, gradedNovikovBulkCoeff R H GH M degM wt d p.val mb x := by
  classical
  -- Left multiplication by `Q^δ` on the Novikov monoid algebra.
  let L : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M :=
    LinearMap.mul R (AddMonoidAlgebra R M) (AddMonoidAlgebra.single δ 1)
  have hL : ∀ m : AddMonoidAlgebra R M, L m = AddMonoidAlgebra.single δ 1 * m :=
    fun m => rfl
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _)
      ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)
  let g0 : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) →ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :=
    TensorProduct.map (TensorProduct.map LinearMap.id L) LinearMap.id
  let g : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))
      →ₗ[R] ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.map (TensorProduct.map LinearMap.id L) LinearMap.id
  have hcomm : ∀ y, g (eP y) = eP (g0 y) := by
    intro y
    have := TensorProduct.ext_threefold (g := g ∘ₗ eP.toLinearMap) (h := eP.toLinearMap ∘ₗ g0)
      (fun a b c => by simp [g, g0, eP])
    exact LinearMap.congr_fun this y
  have hG : ∀ (w : ℤ) x, x ∈ (gradedNovikovBulkGrading R H GH M degM d).piece w →
      g x ∈ (gradedNovikovBulkGrading R H GH M degM d).piece (w + degM δ) := by
    intro w x hx
    let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading R
        (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ℤ :=
      coneBulkSuperGrading R d
    have hLhom : LinearMap.IsHomogeneous L GM.piece GM.piece (degM δ) := by
      rw [LinearMap.isHomogeneous_def]
      intro t z hz
      have hz' : z ∈ AddMonoidAlgebra.gradeBy R (⇑degM) t := hz
      rw [hL]
      rw [AddMonoidAlgebra.mem_gradeBy_iff] at hz' ⊢
      intro s hs
      have hs' : s ∈ (AddMonoidAlgebra.single δ (1 : R) * z).coeff.support :=
        Finset.mem_coe.mp hs
      obtain ⟨s0, hs0, rfl⟩ :=
        Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset z (1 : R) δ hs')
      have hdeg : degM s0 = t := hz' (Finset.mem_coe.mpr hs0)
      show degM (δ + s0) ∈ ({t + degM δ} : Set ℤ)
      rw [Set.mem_singleton_iff, map_add, hdeg, add_comm]
    have hg0 : LinearMap.IsHomogeneous g
        ((GH.tensorProduct GM).tensorProduct GB).piece
        ((GH.tensorProduct GM).tensorProduct GB).piece (degM δ) := by
      have hinner := (LinearMap.isHomogeneous_id (R := R) GH.piece).tensorProduct hLhom
      have := hinner.tensorProduct (LinearMap.isHomogeneous_id (R := R) GB.piece)
      simpa only [g, add_zero, zero_add] using this
    have hsrc : (gradedNovikovBulkGrading R H GH M degM d).piece =
        ((GH.tensorProduct GM).tensorProduct GB).piece := by
      unfold gradedNovikovBulkGrading
      rfl
    rw [hsrc] at hx ⊢
    exact hg0.map_mem hx
  have hFF : ∀ (n : ℕ) x, x ∈ (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap →
      g x ∈ (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap := by
    rintro n _ ⟨y, hy, rfl⟩
    refine ⟨g0 y, ?_, (hcomm y).symm⟩
    have hle : gradedNovikovBulkFiltration R H M wt d n ≤
        (gradedNovikovBulkFiltration R H M wt d n).comap g0 := by
      rw [gradedNovikovBulkFiltration, Submodule.span_le]
      rintro _ ⟨h₀, m, b, rfl, hmb | hb⟩
      · refine Submodule.subset_span ⟨h₀, L m, b, by simp [g0], Or.inl ?_⟩
        rw [hL, AddMonoidAlgebra.mem_supported]
        intro s hs
        have hs' : s ∈ (AddMonoidAlgebra.single δ (1 : R) * m).coeff.support :=
          Finset.mem_coe.mp hs
        obtain ⟨s0, hs0, rfl⟩ :=
          Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset m (1 : R) δ hs')
        have hs0w : ((n + 1 : ℕ) : ℝ) ≤ wt s0 :=
          AddMonoidAlgebra.mem_supported.mp hmb (Finset.mem_coe.mpr hs0)
        show ((n + 1 : ℕ) : ℝ) ≤ wt (δ + s0)
        rw [map_add]
        have hδ := hwt δ
        linarith
      · refine Submodule.subset_span ⟨h₀, L m, b, by simp [g0], Or.inr hb⟩
    exact hle hy
  let Φ := NativeFilteredGradedModuleCompletion.map
    (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn))
    (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn))
    g (degM δ) hG hFF
  unfold gradedNovikovBulkCompletion
  refine ⟨Φ, fun x q mb => ?_⟩
  -- Uniqueness of the predecessor `p` with `p + δ = q`.
  have huniq : ∀ (p0 : M) (hp0 : p0 + δ = q) (b : {p : M // p + δ = q}), b = ⟨p0, hp0⟩ := by
    intro p0 hp0 b
    apply Subtype.ext
    have h1 : δ + b.val = δ + p0 := by rw [add_comm δ b.val, add_comm δ p0, b.2, hp0]
    exact add_left_cancel h1
  have hfin : ∀ z : gradedNovikovBulkCompletion R H GH M degM wt d,
      Function.HasFiniteSupport
        (fun p : {p : M // p + δ = q} => gradedNovikovBulkCoeff R H GH M degM wt d p.val mb z) := by
    intro z
    by_cases hp : ∃ p, p + δ = q
    · obtain ⟨p0, hp0⟩ := hp
      refine Set.Finite.subset (Set.finite_singleton (⟨p0, hp0⟩ : {p : M // p + δ = q})) ?_
      intro b _
      rw [Set.mem_singleton_iff]
      exact huniq p0 hp0 b
    · refine Set.Finite.subset Set.finite_empty ?_
      intro b _
      exact absurd ⟨b.1, b.2⟩ hp
  -- The coefficient identity on the uncompleted tensor module.
  have htrans_exists : ∀ (p0 : M), p0 + δ = q → ∀ z,
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (g0 z) =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d p0 mb z := by
    intro p0 hp0 z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y b =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
      | tmul s m =>
        have hg0tmul : g0 ((s ⊗ₜ[R] m) ⊗ₜ[R] b) =
            (s ⊗ₜ[R] (AddMonoidAlgebra.single δ (1 : R) * m)) ⊗ₜ[R] b := by
          simp [g0, hL]
        have hq : q = δ + p0 := by rw [← hp0, add_comm]
        rw [hg0tmul, BlowupCoefficientRings.coneTensorCoefficient_tmul,
          BlowupCoefficientRings.coneTensorCoefficient_tmul, hq,
          AddMonoidAlgebra.coeff_single_mul_add]
        simp
  have htrans_none : (∀ p, p + δ ≠ q) → ∀ z,
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (g0 z) = 0 := by
    intro hnone z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul y b =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz, add_zero]
      | tmul s m =>
        have hg0tmul : g0 ((s ⊗ₜ[R] m) ⊗ₜ[R] b) =
            (s ⊗ₜ[R] (AddMonoidAlgebra.single δ (1 : R) * m)) ⊗ₜ[R] b := by
          simp [g0, hL]
        have hne : ∀ t, δ + t ≠ q := fun t => by
          rw [add_comm]
          exact hnone t
        rw [hg0tmul, BlowupCoefficientRings.coneTensorCoefficient_tmul,
          AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne (1 : R) m hne]
        simp
  have hx : x ∈ ⨆ w, NativeFilteredGradedModuleCompletion.piece
      (gradedNovikovBulkGrading R H GH M degM d).piece
      (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
      (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w := by
    rw [(NativeFilteredGradedModuleCompletion.piece_isInternal
      (gradedNovikovBulkGrading R H GH M degM d).piece
      (fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap)
      (fun _ _ hmn => Submodule.map_mono
        (gradedNovikovBulkFiltration_antitone R H M wt d hmn))).submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => gradedNovikovBulkCoeff R H GH M degM wt d q mb (Φ x) =
      ∑ᶠ p : {p : M // p + δ = q}, gradedNovikovBulkCoeff R H GH M degM wt d p.val mb x) hx ?_ ?_ ?_
  · intro w y hy
    let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
    let FS : ℕ → Submodule R _ :=
      fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
    let hFS : Antitone FS :=
      fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
    let GT := (gradedNovikovBulkGrading R H GH M degM d).piece
    let FT : ℕ → Submodule R _ :=
      fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
    let hFT : Antitone FT :=
      fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
    -- The filtration stage used inside `gradedNovikovBulkCoeff` at each Novikov degree.
    let stage : M → ℕ := fun q0 => max (Nat.floor (max 0 (wt q0)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
    -- A coefficient equals the raw tensor coefficient of any representative at a stage
    -- at least the coefficient's own stage.
    have hcoeff_of_stage : ∀ (q0 : M) (w0 : ℤ)
        (y0 : gradedNovikovBulkCompletion R H GH M degM wt d)
        (hy0 : y0 ∈ NativeFilteredGradedModuleCompletion.piece GS FS hFS w0) (N : ℕ)
        (hN : stage q0 ≤ N) (u : GS w0)
        (hu : Submodule.Quotient.mk u =
          NativeFilteredGradedModuleCompletion.proj GS FS hFS w0 N y0),
        gradedNovikovBulkCoeff R H GH M degM wt d q0 mb y0 =
          BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q0 mb
            (eP.symm u.1) := by
      intro q0 w0 y0 hy0 N hN u hu
      exact gradedNovikovBulkCoeff_of_stage_le R H GH M degM wt d q0 mb w0 y0 hy0 N hN u hu
    have hy' := NativeFilteredGradedModuleCompletion.map_mem_piece
      GS FS hFS GT FT hFT g (degM δ) hG hFF w y hy
    by_cases hp : ∃ p, p + δ = q
    · obtain ⟨p0, hp0⟩ := hp
      have hR : (∑ᶠ p : {p : M // p + δ = q},
            gradedNovikovBulkCoeff R H GH M degM wt d p.val mb y) =
          gradedNovikovBulkCoeff R H GH M degM wt d p0 mb y :=
        finsum_eq_single _ ⟨p0, hp0⟩ (fun b hb => (hb (huniq p0 hp0 b)).elim)
      rw [hR]
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
        (NativeFilteredGradedModuleCompletion.proj GS FS hFS w (max (stage q) (stage p0)) y)
      have hmk : NativeFilteredGradedModuleCompletion.proj GT FT hFT (w + degM δ)
            (max (stage q) (stage p0)) (Φ y) =
          Submodule.Quotient.mk (g.restrict (hG w) u) := by
        rw [NativeFilteredGradedModuleCompletion.proj_map GS FS hFS GT FT hFT g (degM δ) hG hFF
          w y hy _, ← hu]
        rfl
      have hcoeff_src := hcoeff_of_stage p0 w y hy _ (le_max_right _ _) u hu
      have hcoeff_tgt := hcoeff_of_stage q (w + degM δ) (Φ y) hy' _ (le_max_left _ _)
        (g.restrict (hG w) u) hmk.symm
      have hmove : eP.symm (g u.1) = g0 (eP.symm u.1) := by
        have hg : g u.1 = eP (g0 (eP.symm u.1)) := by
          have hc := hcomm (eP.symm u.1)
          rwa [LinearEquiv.apply_symm_apply eP u.1] at hc
        rw [hg]
        exact LinearEquiv.symm_apply_apply eP (g0 (eP.symm u.1))
      have htrans : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M)
            d q mb (eP.symm (g u.1)) =
          BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M)
            d p0 mb (eP.symm u.1) := by
        rw [hmove]
        exact htrans_exists p0 hp0 _
      rw [hcoeff_tgt, hcoeff_src]
      show BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M)
          d q mb (eP.symm (g u.1)) =
        BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M)
          d p0 mb (eP.symm u.1)
      exact htrans
    · haveI : IsEmpty {p : M // p + δ = q} := ⟨fun p => hp ⟨p.1, p.2⟩⟩
      rw [finsum_of_isEmpty]
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
        (NativeFilteredGradedModuleCompletion.proj GS FS hFS w (stage q) y)
      have hmk : NativeFilteredGradedModuleCompletion.proj GT FT hFT (w + degM δ)
            (stage q) (Φ y) =
          Submodule.Quotient.mk (g.restrict (hG w) u) := by
        rw [NativeFilteredGradedModuleCompletion.proj_map GS FS hFS GT FT hFT g (degM δ) hG hFF
          w y hy _, ← hu]
        rfl
      have hcoeff_tgt := hcoeff_of_stage q (w + degM δ) (Φ y) hy' _ le_rfl
        (g.restrict (hG w) u) hmk.symm
      have hmove : eP.symm (g u.1) = g0 (eP.symm u.1) := by
        have hg : g u.1 = eP (g0 (eP.symm u.1)) := by
          have hc := hcomm (eP.symm u.1)
          rwa [LinearEquiv.apply_symm_apply eP u.1] at hc
        rw [hg]
        exact LinearEquiv.symm_apply_apply eP (g0 (eP.symm u.1))
      rw [hcoeff_tgt]
      show BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M)
          d q mb (eP.symm (g u.1)) = 0
      rw [hmove]
      exact htrans_none (fun p hpq => hp ⟨p, hpq⟩) _
  · erw [LinearMap.map_zero Φ, LinearMap.map_zero]
    exact (finsum_eq_zero_of_forall_eq_zero (fun p => LinearMap.map_zero _)).symm
  · intro y z hy hz
    erw [LinearMap.map_add Φ, LinearMap.map_add, hy, hz]
    have hstep : (∑ᶠ p : {p : M // p + δ = q},
          gradedNovikovBulkCoeff R H GH M degM wt d p.val mb (y + z)) =
        ∑ᶠ p : {p : M // p + δ = q},
          (gradedNovikovBulkCoeff R H GH M degM wt d p.val mb y +
            gradedNovikovBulkCoeff R H GH M degM wt d p.val mb z) :=
      finsum_congr (fun p => LinearMap.map_add _ y z)
    rw [hstep, finsum_add_distrib (hfin y) (hfin z)]

end

end HodgeAtoms
