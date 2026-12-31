module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCoeff_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

variable (R : Type) [CommRing R] {H : Type} [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) {M : Type} [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)

/-- The bulk monomials detected at stage `n` of the graded Novikov and bulk
filtration: even exponents below `n + 1` on indices at most `n + 1`, and odd
support inside indices at most `n + 1` (with `0 < n` if it is nonempty). -/
def gradedNovikovBulkSurvives (n : ℕ) (mb : BulkIndex[d]) : Prop :=
  (∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
   (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n)

/-- The stage-`n` survival condition, unfolded. -/
theorem gradedNovikovBulkSurvives_iff (n : ℕ) (mb : BulkIndex[d]) :
    gradedNovikovBulkSurvives d n mb ↔
      (∀ a : EvenIdx[d], (a.1.1 ≤ n + 1 → mb.1 a < n + 1) ∧ (n + 1 < a.1.1 → mb.1 a = 0)) ∧
       (∀ a ∈ mb.2, a.1.1 ≤ n + 1 ∧ 0 < n) :=
  Iff.rfl

/-- The identification of the polynomial bulk tensor factor with the super
polynomial bulk algebra used in the graded Novikov and bulk completion. -/
abbrev gradedNovikovBulkTensorEquiv :
    ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
  TensorProduct.congr (LinearEquiv.refl R _) ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)

/-- The degree-`w` homogeneous submodule of the graded Novikov and bulk
completion. (An abbrev: a transparent renaming of the native piece.) -/
abbrev gradedNovikovBulkPiece (w : ℤ) :
    Submodule R (gradedNovikovBulkCompletion R H GH M degM wt d) :=
  NativeFilteredGradedModuleCompletion.piece
    (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map
      (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)) w

/-- The coefficient of a homogeneous element of the graded Novikov and bulk
completion lies in the expected graded piece of `H`. -/
theorem gradedNovikovBulkCoeff_mem_piece {w : ℤ} {x : gradedNovikovBulkCompletion R H GH M degM wt d}
    (hx : x ∈ gradedNovikovBulkPiece R GH degM wt d w) (q : M)
    (mb : BulkIndex[d]) :
    gradedNovikovBulkCoeff R H GH M degM wt d q mb x ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
  classical
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
    ⟨fun w => ⨆ par : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, par),
     (BlowupCoefficientRings.superPolyBulkFiltration R d).2.1⟩
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let G := gradedNovikovBulkGrading R H GH M degM d
  have hGB_deg : ∀ (w₃ : ℤ) (b : BulkPoly[R, d]) (mb : BulkIndex[d]),
      b ∈ GB.piece w₃ → B.repr b mb ≠ 0 →
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₃ := by
    intro w₃ b mb hb hne
    have hb' : b ∈ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
      have hle : GB.piece w₃ ≤ Submodule.span R (B '' {m | (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 = w₃}) := by
        refine iSup_le fun par => Submodule.span_le.mpr ?_
        rintro _ ⟨m, hm, rfl⟩
        exact Submodule.subset_span ⟨m, congrArg Prod.fst hm, rfl⟩
      exact hle hb
    by_contra hdeg
    apply hne
    refine Submodule.span_induction (p := fun y _ => B.repr y mb = 0) ?_ ?_ ?_ ?_ hb'
    · rintro _ ⟨m, hm, rfl⟩
      rw [B.repr_self, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hdeg hm
    · simp
    · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
    · intro c x _ hx; rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  have hcoeff_tmul : ∀ (q : M) (mb : BulkIndex[d]) (h₀ : H) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • ((m.coeff q) • h₀) := by
    intro q mb h₀ m b
    change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
      ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] (B.repr b mb))) = _
    rw [TensorProduct.rid_tmul, map_smul, TensorProduct.rid_tmul]
  have hcoeff_deg : ∀ (w : ℤ) (q : M) (mb : BulkIndex[d])
      (u : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))),
      u ∈ G.piece w →
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb (eP.symm u) ∈
        GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro w q mb u hu
    have heB : eB = (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv := rfl
    have hGB : GB = natConeBulkSuperGrading R d := by
      apply TauCeti.InternalGrading.ext
      intro k
      exact (natConeBulkSuperGrading_piece R d k).symm
    have hG : G = (GH.tensorProduct GM).tensorProduct (GB.map eB) := by
      dsimp only [G, gradedNovikovBulkGrading]
      rw [hGB, heB]
      rfl
    rw [hG] at hu
    refine (GH.tensorProduct GM).tensorProduct_piece_le_of_add_eq (GB.map eB)
      (C := (GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb).comp
          eP.symm.toLinearMap))
      (fun w₁₂ w₃ hw₁₂₃ sm hsm b' hb' => ?_) hu
    rw [TauCeti.InternalGrading.map_piece] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    refine GH.tensorProduct_piece_le_of_add_eq GM
      (C := ((GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).comap
        ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb).comp
          eP.symm.toLinearMap)).comap
        ((TensorProduct.mk R (H ⊗[R] AddMonoidAlgebra R M)
          (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)))).flip (eB b)))
      (fun w₁ w₂ hw₁₂ h₀ hh₀ m hm => ?_) hsm
    simp only [Submodule.mem_comap, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have heP_tmul : eP.symm ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] eB b) = (h₀ ⊗ₜ[R] m) ⊗ₜ[R] b := by
      simp [eP]
    rw [heP_tmul, hcoeff_tmul]
    by_cases hmq : m.coeff q = 0
    · rw [hmq, zero_smul, smul_zero]; exact (GH.piece _).zero_mem
    · by_cases hbm : B.repr b mb = 0
      · rw [hbm, zero_smul]; exact (GH.piece _).zero_mem
      · have hqdeg : degM q = w₂ := hm q (Finsupp.mem_support_iff.mpr hmq)
        have hbdeg : (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₃ :=
          hGB_deg w₃ b mb hb hbm
        have hw1 : w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w₁ := by
          omega
        rw [hw1]
        exact (GH.piece w₁).smul_mem _ ((GH.piece w₁).smul_mem _ hh₀)
  unfold gradedNovikovBulkPiece at hx
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hx' : x ∈ NativeFilteredGradedModuleCompletion.piece GS FS hFS w := hx
  let N : ℕ := max (Nat.floor (max 0 (wt q)))
    (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
    (NativeFilteredGradedModuleCompletion.proj GS FS hFS w N x)
  have hcoeff := gradedNovikovBulkCoeff_of_stage_le R H GH M degM wt d q mb w x hx' N le_rfl u hu
  rw [hcoeff]
  exact hcoeff_deg w q mb u.1 u.2

/-- An element of the completion whose coefficients are all homogeneous of
degree `w` is homogeneous of degree `w`. -/
theorem gradedNovikovBulkCompletion_mem_piece_of_coeff {w : ℤ}
    {x : gradedNovikovBulkCompletion R H GH M degM wt d}
    (hx : ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) :
    x ∈ gradedNovikovBulkPiece R GH degM wt d w := by
  classical
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hxpiece : ∀ v : ℤ, (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
      (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) ∈
      gradedNovikovBulkPiece R GH degM wt d v := by
    intro v
    change (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) ∈
      NativeFilteredGradedModuleCompletion.piece GS FS hFS v
    refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS v _).mpr ?_
    intro t n ht
    rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS t n,
      LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne v t _ ht, map_zero]
    rfl
  have hxsum : x = ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
      (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) := by
    have h1 : NativeFilteredGradedModuleCompletion.equiv GS FS hFS x =
        ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
          DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v) := by
      apply DFinsupp.ext
      intro v
      rw [DirectSum.sum_apply]
      by_cases hv : v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support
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
    nth_rewrite 1 [← (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm_apply_apply x]
    nth_rewrite 1 [h1]
    rw [map_sum]
  have hdecomp_sum : ∀ (s : Finset ℤ) (y : ℤ → H),
      DirectSum.decompose GH.piece (∑ v ∈ s, y v) =
        ∑ v ∈ s, DirectSum.decompose GH.piece (y v) := by
    intro s y
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add, ih]
  have hcomp0 : ∀ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support, v ≠ w →
      (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v = 0 := by
    intro v hv hvne
    have hx0 : (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) = 0 := by
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q mb
      suffices hz : gradedNovikovBulkCoeff R H GH M degM wt d q mb
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))) = 0 from
        hz.trans (map_zero _).symm
      have hsum : gradedNovikovBulkCoeff R H GH M degM wt d q mb x =
          ∑ v' ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
            gradedNovikovBulkCoeff R H GH M degM wt d q mb
              ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                (DirectSum.lof R ℤ _ v' ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v'))) := by
        nth_rewrite 1 [hxsum]
        exact map_sum _ _ _
      have hdecomp := congrArg (fun y : H =>
        ((DirectSum.decompose GH.piece y)
          (v - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) : H)) hsum
      rw [hdecomp_sum] at hdecomp
      simp only [DirectSum.sum_apply, Submodule.coe_sum] at hdecomp
      have hleft : ((DirectSum.decompose GH.piece
          (gradedNovikovBulkCoeff R H GH M degM wt d q mb x))
          (v - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) : H) = 0 := by
        have h1 : DirectSum.decompose GH.piece
            (gradedNovikovBulkCoeff R H GH M degM wt d q mb x) =
            DirectSum.of (fun k => ↥(GH.piece k))
              (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
              ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb x, hx q mb⟩ :=
          DirectSum.decompose_coe GH.piece ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb x, hx q mb⟩
        rw [h1, DirectSum.of_eq_of_ne _ _ _ (by omega)]
        rfl
      rw [hleft, Finset.sum_eq_single v] at hdecomp
      · have h1 : DirectSum.decompose GH.piece
            (gradedNovikovBulkCoeff R H GH M degM wt d q mb
              ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)))) =
            DirectSum.of (fun k => ↥(GH.piece k))
              (v - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
              ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb
                ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                  (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))),
                gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hxpiece v) q mb⟩ :=
          DirectSum.decompose_coe GH.piece ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb
            ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
              (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))),
            gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hxpiece v) q mb⟩
        rw [h1, DirectSum.of_eq_same] at hdecomp
        exact hdecomp.symm
      · intro v' _ hne
        have h1 : DirectSum.decompose GH.piece
            (gradedNovikovBulkCoeff R H GH M degM wt d q mb
              ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                (DirectSum.lof R ℤ _ v' ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v')))) =
            DirectSum.of (fun k => ↥(GH.piece k))
              (v' - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
              ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb
                ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
                  (DirectSum.lof R ℤ _ v' ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v'))),
                gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hxpiece v') q mb⟩ :=
          DirectSum.decompose_coe GH.piece ⟨gradedNovikovBulkCoeff R H GH M degM wt d q mb
            ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
              (DirectSum.lof R ℤ _ v' ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v'))),
            gradedNovikovBulkCoeff_mem_piece R GH degM wt d (hxpiece v') q mb⟩
        rw [h1, DirectSum.of_eq_of_ne _ _ _ (by omega)]
        rfl
      · intro hnot
        exact absurd hv hnot
    have h2 : DirectSum.lof R ℤ (fun w => ↥(CategoryTheory.Limits.limit (NativeFilteredGradedModuleCompletion.tower GS FS hFS w))) v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v) = 0 := by
      have hce := congrArg (NativeFilteredGradedModuleCompletion.equiv GS FS hFS) hx0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at hce
    have h3 := congrFun (congrArg DFunLike.coe h2) v
    rwa [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h3
  change x ∈ NativeFilteredGradedModuleCompletion.piece GS FS hFS w
  refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS w x).mpr ?_
  intro v n hv
  rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS v n x]
  by_cases hvsupp : v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support
  · rw [hcomp0 v hvsupp hv, map_zero]
    rfl
  · rw [DFinsupp.notMem_support_iff.mp hvsupp, map_zero]
    rfl

/-- The raw tensor coefficient of a single-term tensor at `(q, mb)`. -/
theorem gradedNovikovBulkConeTensor_single [DecidableEq M] (c : M → BulkIndex[d] → H)
    (t : M × BulkIndex[d]) (q : M) (mb : BulkIndex[d]) :
    BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
        (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R]
          ((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
            (Finsupp.basisSingleOne (R := R) :
              Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra) t.2) =
      if t = (q, mb) then c q mb else 0 := by
  classical
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  have hcoeff_tmul : ∀ (q : M) (mb : BulkIndex[d]) (h₀ : H) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • ((m.coeff q) • h₀) := by
    intro q mb h₀ m b
    change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
      ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] (B.repr b mb))) = _
    rw [TensorProduct.rid_tmul, map_smul, TensorProduct.rid_tmul]
  rw [hcoeff_tmul, B.repr_self, Finsupp.single_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  obtain ⟨tq, tmb⟩ := t
  by_cases h1 : tq = q <;> by_cases h2 : tmb = mb <;> simp [h1, h2, Prod.mk.injEq]

/-- The raw tensor coefficient at a stage-`n`-visible index vanishes on the
`n`th filtration step of the graded Novikov and bulk filtration. -/
theorem gradedNovikovBulkFiltration_coneTensor_eq_zero (n : ℕ) (q : M) (mb : BulkIndex[d])
    (hwtq : wt q < ((n + 1 : ℕ) : ℝ)) (hsurv : gradedNovikovBulkSurvives d n mb)
    (p : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])
    (hp : p ∈ gradedNovikovBulkFiltration R H M wt d n) :
    BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p = 0 := by
  classical
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  have hle : gradedNovikovBulkFiltration R H M wt d n ≤
      LinearMap.ker (BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb) := by
    rw [gradedNovikovBulkFiltration, Submodule.span_le]
    rintro _ ⟨h₀, m, b, rfl, hm | hb⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hmq : m.coeff q = 0 := by
        by_contra hne
        have hge : ((n + 1 : ℕ) : ℝ) ≤ wt q :=
          AddMonoidAlgebra.mem_supported.mp hm (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
        linarith
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] _)) = 0
      rw [hmq, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hJB_iff := (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.2.2.2.2
      have hb0 := (hJB_iff n b).mp hb mb hsurv
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h₀ ⊗ₜ[R] _) ⊗ₜ[R] (B.repr b mb))) = 0
      rw [hb0, TensorProduct.tmul_zero, map_zero, map_zero]
  exact hle hp

/-- A homogeneous coefficient family with only finitely many nonzero terms
visible at each filtration stage is the coefficient family of a unique element
of the graded Novikov and bulk completion. -/
theorem gradedNovikovBulkCompletion_exists_of_coeff (w : ℤ)
    (c : M → BulkIndex[d] → H)
    (hhom : ∀ q mb, c q mb ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1))
    (hfin : ∀ n, {t : M × BulkIndex[d] | c t.1 t.2 ≠ 0 ∧ wt t.1 < ((n + 1 : ℕ) : ℝ) ∧
      gradedNovikovBulkSurvives d n t.2}.Finite) :
    ∃ x : gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x = c q mb := by
  classical
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB0 : TauCeti.InternalGrading R BulkPoly[R, d] ℤ := natConeBulkSuperGrading R d
  let GB : TauCeti.InternalGrading R
      (BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ℤ := coneBulkSuperGrading R d
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map eP.toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  have hGpiece : GS = ((GH.tensorProduct GM).tensorProduct GB).piece := by
    show (gradedNovikovBulkGrading R H GH M degM d).piece =
      ((GH.tensorProduct GM).tensorProduct GB).piece
    unfold gradedNovikovBulkGrading
    rfl
  have hBmem : ∀ mb : BulkIndex[d], eB (B mb) ∈
      GB.piece (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
    intro mb
    have hBmem0 : B mb ∈ GB0.piece (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
      change B mb ∈ (natConeBulkSuperGrading R d).piece
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1
      rw [natConeBulkSuperGrading_piece R d (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1]
      have hcomponent : B mb ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d
          ((CountableSuperPolynomialAlgebra.monomialBidegree d mb).1,
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).2) := by
        exact Submodule.subset_span ⟨mb, rfl, rfl⟩
      exact (le_iSup (fun par : ZMod 2 =>
        CountableSuperPolynomialAlgebra.homogeneousComponent R d
          ((CountableSuperPolynomialAlgebra.monomialBidegree d mb).1, par))
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).2) hcomponent
    have heB : eB = (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv := rfl
    rw [heB, show GB.piece (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = _ from
      coneBulkSuperGrading_piece R d (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1]
    exact ⟨B mb, hBmem0, rfl⟩

  have hmem : ∀ t : M × BulkIndex[d],
      eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) ∈ GS w := by
    intro t
    have hinner : (c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R) ∈
        (GH.tensorProduct GM).piece
          ((w - degM t.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d t.2).1) +
            degM t.1) :=
      TauCeti.InternalGrading.tmul_mem_tensorProduct GH GM (hhom t.1 t.2)
        (AddMonoidAlgebra.single_mem_gradeBy degM t.1 (1 : R))
    have htmul : (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] eB (B t.2)) ∈
        ((GH.tensorProduct GM).tensorProduct GB).piece
          (((w - degM t.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d t.2).1) +
            degM t.1) + (CountableSuperPolynomialAlgebra.monomialBidegree d t.2).1) :=
      TauCeti.InternalGrading.tmul_mem_tensorProduct _ _ hinner (hBmem t.2)
    have hePtmul : eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) =
        (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] eB (B t.2)) := by
      simp [eP]
    rw [hGpiece, hePtmul]
    have hidx : ((w - degM t.1 - (CountableSuperPolynomialAlgebra.monomialBidegree d t.2).1) +
        degM t.1) + (CountableSuperPolynomialAlgebra.monomialBidegree d t.2).1 = w := by ring
    rwa [hidx] at htmul
  have hfin' : ∀ n, {t : M × BulkIndex[d] |
      ((Subtype.mk (eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2))
        (hmem t) : GS w) : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ∉ FS n}.Finite := by
    intro n
    apply Set.Finite.subset (hfin n)
    rintro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      apply ht
      change eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) ∈ FS n
      rw [hc, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero]
      exact (FS n).zero_mem
    · by_contra hwtge
      apply ht
      have hge : ((n + 1 : ℕ) : ℝ) ≤ wt t.1 := not_lt.mp hwtge
      have hfilt : (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) ∈
          gradedNovikovBulkFiltration R H M wt d n := by
        refine Submodule.subset_span ⟨c t.1 t.2, AddMonoidAlgebra.single t.1 (1 : R), B t.2, rfl,
          Or.inl ?_⟩
        rw [AddMonoidAlgebra.mem_supported]
        intro q' hq'
        have hqq : q' = t.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hq')
        simpa [hqq] using hge
      exact Submodule.mem_map.mpr ⟨_, hfilt, rfl⟩
    · by_contra hnsurv
      apply ht
      have hBJ : B t.2 ∈ (BlowupCoefficientRings.superPolyBulkFiltration R d).1 n := by
        rw [(BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 n (B t.2)]
        intro mb' hsurv'
        by_cases hm : mb' = t.2
        · subst hm
          exact (hnsurv hsurv').elim
        · rw [B.repr_self, Finsupp.single_apply, if_neg (Ne.symm hm)]
      have hfilt : (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) ∈
          gradedNovikovBulkFiltration R H M wt d n :=
        Submodule.subset_span ⟨c t.1 t.2, AddMonoidAlgebra.single t.1 (1 : R), B t.2, rfl,
          Or.inr hBJ⟩
      exact Submodule.mem_map.mpr ⟨_, hfilt, rfl⟩
  let x := NativeFilteredGradedModuleCompletion.completedSum GS FS hFS w
    (fun t : M × BulkIndex[d] => Subtype.mk (eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2)) (hmem t)) hfin'
  have hxcoeff : ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x = c q mb := by
    intro q mb
    let N : ℕ := max (Nat.floor (max 0 (wt q)))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
    have hu : Submodule.Quotient.mk
        (∑ t ∈ (hfin' N).toFinset,
          Subtype.mk (eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2)) (hmem t)) =
        NativeFilteredGradedModuleCompletion.proj GS FS hFS w N x :=
      (NativeFilteredGradedModuleCompletion.proj_completedSum GS FS hFS w _ hfin' N).symm
    have hcoeff := gradedNovikovBulkCoeff_of_stage_le R H GH M degM wt d q mb w x
      (NativeFilteredGradedModuleCompletion.completedSum_mem_piece GS FS hFS w _ hfin')
      N le_rfl _ hu
    rw [hcoeff, Submodule.coe_sum, map_sum]
    have hsymm : (∑ t ∈ (hfin' N).toFinset,
        eP.symm (eP (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2))) =
        ∑ t ∈ (hfin' N).toFinset,
          (((c t.1 t.2) ⊗ₜ[R] AddMonoidAlgebra.single t.1 (1 : R)) ⊗ₜ[R] B t.2) := by
      apply Finset.sum_congr rfl
      intro t _
      exact LinearEquiv.symm_apply_apply eP _
    rw [hsymm, map_sum]
    by_cases hc : c q mb = 0
    · rw [hc]
      apply Finset.sum_eq_zero
      intro t _
      rw [gradedNovikovBulkConeTensor_single R d c]
      by_cases h : (q, mb) = t
      · obtain rfl : t = (q, mb) := h.symm
        rw [if_pos rfl]
        exact hc
      · rw [if_neg (fun hh => h hh.symm)]
    · have hmemfin : (q, mb) ∈ (hfin' N).toFinset := by
        rw [Set.Finite.mem_toFinset]
        intro hFSmem
        rw [Submodule.mem_map] at hFSmem
        obtain ⟨y, hy, hyy⟩ := hFSmem
        have hyterm : y = ((c q mb) ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb := by
          apply eP.injective
          exact hyy
        subst hyterm
        have hwtN : wt q < ((N + 1 : ℕ) : ℝ) := by
          have h2 := Nat.lt_floor_add_one (max 0 (wt q))
          have h3 : (Nat.floor (max 0 (wt q)) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_max_left _ _
          push_cast at h2 ⊢
          linarith [le_max_right 0 (wt q)]
        have hsurvN : gradedNovikovBulkSurvives d N mb := by
          constructor
          · intro a
            constructor
            · intro _
              by_cases h0 : mb.1 a = 0
              · omega
              · have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
                have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
                  Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
                have hleN : mb.1 a ≤ N := le_trans (le_trans (le_max_right _ _) hle)
                  (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
                omega
            · intro hgt
              by_contra h0
              have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
              have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
                Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
              have hleN : a.1.1 ≤ N := le_trans (le_trans (le_max_left _ _) hle)
                (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
              omega
          · intro a ha
            have hle : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
            have hleN : a.1.1 ≤ N := le_trans hle
              (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right _ _))
            have hpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
            exact ⟨by omega, hpos⟩
        have h0 := gradedNovikovBulkFiltration_coneTensor_eq_zero R wt d N q mb hwtN hsurvN _ hy
        have h0' : BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb
            (((c q mb) ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R]
              ((MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
                (Finsupp.basisSingleOne (R := R) :
                  Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra) mb) = 0 := h0
        have h1 := gradedNovikovBulkConeTensor_single R d c (q, mb) q mb
        rw [if_pos rfl] at h1
        have hcz : c q mb = 0 := by
          rw [← h1]
          exact h0'
        exact hc hcz
      rw [Finset.sum_eq_single (q, mb)]
      · rw [gradedNovikovBulkConeTensor_single R d c, if_pos rfl]
      · intro t _ hne
        rw [gradedNovikovBulkConeTensor_single R d c, if_neg hne]
      · intro hnot
        exact absurd hmemfin hnot
  exact ⟨x, hxcoeff⟩
/-- A homogeneous coefficient family with only finitely many nonzero terms
visible at each filtration stage is the coefficient family of a unique element
of the graded Novikov and bulk completion. -/
theorem gradedNovikovBulkCompletion_existsUnique_of_coeff (w : ℤ)
    (c : M → BulkIndex[d] → H)
    (hhom : ∀ q mb, c q mb ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1))
    (hfin : ∀ n, {t : M × BulkIndex[d] | c t.1 t.2 ≠ 0 ∧ wt t.1 < ((n + 1 : ℕ) : ℝ) ∧
      gradedNovikovBulkSurvives d n t.2}.Finite) :
    ∃! x : gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ q mb, gradedNovikovBulkCoeff R H GH M degM wt d q mb x = c q mb := by
  obtain ⟨x, hx⟩ := gradedNovikovBulkCompletion_exists_of_coeff R GH degM wt d w c hhom hfin
  refine ⟨x, hx, fun y hy => ?_⟩
  apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
  intro q mb
  rw [hy q mb, hx q mb]

/-- The coefficient family of an element of the completion has only finitely
many nonzero terms visible at each filtration stage. -/
theorem gradedNovikovBulkCoeff_support_finite
    (x : gradedNovikovBulkCompletion R H GH M degM wt d) (n : ℕ) :
    {t : M × BulkIndex[d] |
      gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2 x ≠ 0 ∧
        wt t.1 < ((n + 1 : ℕ) : ℝ) ∧ gradedNovikovBulkSurvives d n t.2}.Finite := by
  classical
  let GS := (gradedNovikovBulkGrading R H GH M degM d).piece
  let FS : ℕ → Submodule R _ :=
    fun n => (gradedNovikovBulkFiltration R H M wt d n).map (gradedNovikovBulkTensorEquiv R (H := H) (M := M) d).toLinearMap
  let hFS : Antitone FS :=
    fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn)
  let eB : BulkPoly[R, d] ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ)) :=
    (BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) eB
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
  have hcoeff_tmul : ∀ (q : M) (mb : BulkIndex[d]) (h₀ : H) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]),
      BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb ((h₀ ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (B.repr b mb) • ((m.coeff q) • h₀) := by
    intro q mb h₀ m b
    change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
      ((h₀ ⊗ₜ[R] m.coeff q) ⊗ₜ[R] (B.repr b mb))) = _
    rw [TensorProduct.rid_tmul, map_smul, TensorProduct.rid_tmul]
  have hexpand : ∀ p : (H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d],
      ∃ (SM : Finset M) (SB : Finset BulkIndex[d]),
        ∀ q mb, (q ∉ SM ∨ mb ∉ SB) →
          BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb p = 0 := by
    intro p
    induction p using TensorProduct.inductionOn with
    | add x y ihx ihy =>
      obtain ⟨SM₁, SB₁, h1⟩ := ihx
      obtain ⟨SM₂, SB₂, h2⟩ := ihy
      refine ⟨SM₁ ∪ SM₂, SB₁ ∪ SB₂, fun q mb h => ?_⟩
      rw [map_add,
        h1 q mb (h.imp (fun hh hh1 => hh (Finset.mem_union_left _ hh1))
          (fun hh hh1 => hh (Finset.mem_union_left _ hh1))),
        h2 q mb (h.imp (fun hh hh1 => hh (Finset.mem_union_right _ hh1))
          (fun hh hh1 => hh (Finset.mem_union_right _ hh1))),
        add_zero]
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | add x y ihx ihy =>
        obtain ⟨SM₁, SB₁, h1⟩ := ihx
        obtain ⟨SM₂, SB₂, h2⟩ := ihy
        rw [TensorProduct.add_tmul]
        refine ⟨SM₁ ∪ SM₂, SB₁ ∪ SB₂, fun q mb h => ?_⟩
        rw [map_add,
          h1 q mb (h.imp (fun hh hh1 => hh (Finset.mem_union_left _ hh1))
            (fun hh hh1 => hh (Finset.mem_union_left _ hh1))),
          h2 q mb (h.imp (fun hh hh1 => hh (Finset.mem_union_right _ hh1))
            (fun hh hh1 => hh (Finset.mem_union_right _ hh1))),
          add_zero]
      | tmul h₀ m =>
        refine ⟨(AddMonoidAlgebra.coeffLinearEquiv R m).support, (B.repr b).support,
          fun q mb h => ?_⟩
        rw [hcoeff_tmul]
        rcases h with hq | hmb
        · have hmq : m.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
          rw [hmq, zero_smul, smul_zero]
        · rw [Finsupp.notMem_support_iff.mp hmb, zero_smul]
  have hxpiece : ∀ v : ℤ, (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
      (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) ∈
      gradedNovikovBulkPiece R GH degM wt d v := by
    intro v
    change (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) ∈
      NativeFilteredGradedModuleCompletion.piece GS FS hFS v
    refine (NativeFilteredGradedModuleCompletion.mem_piece_iff GS FS hFS v _).mpr ?_
    intro t n ht
    rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π GS FS hFS t n,
      LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne v t _ ht, map_zero]
    rfl
  have hxsum : x = ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
      (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)) := by
    have h1 : NativeFilteredGradedModuleCompletion.equiv GS FS hFS x =
        ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
          DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v) := by
      apply DFinsupp.ext
      intro v
      rw [DirectSum.sum_apply]
      by_cases hv : v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support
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
    nth_rewrite 1 [← (NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm_apply_apply x]
    nth_rewrite 1 [h1]
    rw [map_sum]
  have hhom_fin : ∀ v : ℤ, {t : M × BulkIndex[d] |
      gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))) ≠ 0 ∧
        wt t.1 < ((n + 1 : ℕ) : ℝ) ∧ gradedNovikovBulkSurvives d n t.2}.Finite := by
    intro v
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
      (NativeFilteredGradedModuleCompletion.proj GS FS hFS v (n + 2)
        ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
          (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))))
    obtain ⟨SM, SB, hSS⟩ := hexpand (eP.symm u.1)
    apply Set.Finite.subset (Finset.finite_toSet (SM ×ˢ SB))
    rintro t ⟨ht, hwt_t, hsurv_t⟩
    have hfloor : Nat.floor (max 0 (wt t.1)) ≤ n := by
      rw [← Nat.lt_succ_iff, Nat.floor_lt (le_max_left 0 (wt t.1))]
      push_cast at hwt_t ⊢
      exact max_lt (by positivity) hwt_t
    have hsup1 : t.2.1.support.sup (fun a => max a.1.1 (t.2.1 a)) ≤ n + 1 := by
      apply Finset.sup_le
      intro a ha
      have ha1 : a.1.1 ≤ n + 1 := by
        by_contra hc
        exact (Finsupp.mem_support_iff.mp ha) ((hsurv_t.1 a).2 (by omega))
      have ha2 : t.2.1 a < n + 1 := (hsurv_t.1 a).1 ha1
      omega
    have hsup2 : t.2.2.sup (fun a => a.1.1) ≤ n + 1 := by
      apply Finset.sup_le
      intro a ha
      exact (hsurv_t.2 a ha).1
    have hNle : max (Nat.floor (max 0 (wt t.1)))
        (max (t.2.1.support.sup fun a => max a.1.1 (t.2.1 a)) (t.2.2.sup fun a => a.1.1) + 1) ≤ n + 2 := by
      have hmax : max (t.2.1.support.sup fun a => max a.1.1 (t.2.1 a)) (t.2.2.sup fun a => a.1.1) ≤ n + 1 :=
        max_le hsup1 hsup2
      omega
    have hcoeff := gradedNovikovBulkCoeff_of_stage_le R H GH M degM wt d t.1 t.2 v
      ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
        (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v)))
      (hxpiece v) (n + 2) hNle u hu
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
    · by_contra h1
      exact ht (by rw [hcoeff]; exact hSS t.1 t.2 (Or.inl h1))
    · by_contra h2
      exact ht (by rw [hcoeff]; exact hSS t.1 t.2 (Or.inr h2))
  apply Set.Finite.subset
    ((Finset.finite_toSet (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support).biUnion
      (fun v _ => hhom_fin v))
  rintro t ⟨ht, h1, h2⟩
  have hsumt : gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2 x =
      ∑ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
        gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))) := by
    nth_rewrite 1 [hxsum]
    exact map_sum _ _ _
  by_cases hall : ∃ v ∈ (NativeFilteredGradedModuleCompletion.equiv GS FS hFS x).support,
      gradedNovikovBulkCoeff R H GH M degM wt d t.1 t.2
          ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS).symm
            (DirectSum.lof R ℤ _ v ((NativeFilteredGradedModuleCompletion.equiv GS FS hFS x) v))) ≠ 0
  · obtain ⟨v, hv, hc⟩ := hall
    exact Set.mem_biUnion hv ⟨hc, h1, h2⟩
  · exfalso
    apply ht
    rw [hsumt]
    apply Finset.sum_eq_zero
    intro v hv
    by_contra hc
    exact hall ⟨v, hv, hc⟩

/-- The homogeneous coefficient families of degree `w` with finitely many
nonzero terms visible at each filtration stage. -/
def gradedNovikovBulkFamily (w : ℤ) : Submodule R (M → BulkIndex[d] → H) where
  carrier := {c | (∀ q mb, c q mb ∈
      GH.piece (w - degM q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) ∧
    (∀ n, {t : M × BulkIndex[d] | c t.1 t.2 ≠ 0 ∧ wt t.1 < ((n + 1 : ℕ) : ℝ) ∧
      gradedNovikovBulkSurvives d n t.2}.Finite)}
  add_mem' := by
    rintro c₁ c₂ ⟨hc₁, hf₁⟩ ⟨hc₂, hf₂⟩
    refine ⟨fun q mb => (GH.piece _).add_mem (hc₁ q mb) (hc₂ q mb), fun n => ?_⟩
    apply Set.Finite.subset ((hf₁ n).union (hf₂ n))
    rintro t ⟨ht, h1, h2⟩
    by_cases hc1 : c₁ t.1 t.2 = 0
    · right
      refine ⟨?_, h1, h2⟩
      simpa [Pi.add_apply, hc1] using ht
    · left
      exact ⟨hc1, h1, h2⟩
  zero_mem' := by
    refine ⟨fun q mb => by simp, fun n => ?_⟩
    convert Set.finite_empty using 1
    ext t
    simp
  smul_mem' := by
    rintro r c ⟨hc, hf⟩
    refine ⟨fun q mb => (GH.piece _).smul_mem r (hc q mb), fun n => ?_⟩
    apply Set.Finite.subset (hf n)
    rintro t ⟨ht, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    intro h0
    apply ht
    simp [Pi.smul_apply, h0]

/-- The linear map from the direct sum of the homogeneous finite-outside-stage
coefficient families into the graded Novikov and bulk completion. -/
theorem gradedNovikovBulkCompletion_ofFamily_exists :
    ∃ Φ : (⨁ w : ℤ, gradedNovikovBulkFamily R GH degM wt d w) →ₗ[R]
        gradedNovikovBulkCompletion R H GH M degM wt d,
      ∀ (w : ℤ) (c : gradedNovikovBulkFamily R GH degM wt d w) (q : M)
        (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff R H GH M degM wt d q mb
          (Φ (DirectSum.lof R ℤ _ w c)) = c.1 q mb := by
  classical
  have hspec : ∀ (w : ℤ) (c : gradedNovikovBulkFamily R GH degM wt d w) (q : M)
      (mb : BulkIndex[d]),
      gradedNovikovBulkCoeff R H GH M degM wt d q mb
        ((gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d w c.1 c.2.1
          c.2.2).exists.choose) = c.1 q mb :=
    fun w c =>
      (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d w c.1 c.2.1
        c.2.2).exists.choose_spec
  refine ⟨DirectSum.toModule R ℤ _ (fun w => {
    toFun := fun c => (gradedNovikovBulkCompletion_existsUnique_of_coeff R GH degM wt d w c.1
      c.2.1 c.2.2).exists.choose
    map_add' := by
      intro c₁ c₂
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q mb
      rw [hspec w (c₁ + c₂) q mb, map_add, hspec w c₁ q mb, hspec w c₂ q mb]
      simp only [Submodule.coe_add, Pi.add_apply]
    map_smul' := by
      intro r c
      apply gradedNovikovBulkCoeff_ext R H GH M degM wt d
      intro q mb
      rw [hspec w (r • c) q mb, map_smul, hspec w c q mb]
      simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply] }), fun w c q mb => ?_⟩
  rw [DirectSum.toModule_lof]
  exact hspec w c q mb
end HodgeAtoms
