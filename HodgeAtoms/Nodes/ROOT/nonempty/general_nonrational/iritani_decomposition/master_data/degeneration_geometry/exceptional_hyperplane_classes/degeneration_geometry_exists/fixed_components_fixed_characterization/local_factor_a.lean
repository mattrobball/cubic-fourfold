module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_poly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a_poly
import Hironaka.Scheme.BlowUpSequence.Remark33Iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- Chart case `gam = a ⊗ 1` (invariant generator): a ring map out of the chart ring
invariant under the `t = -1` twist kills the fraction `s / (a ⊗ 1)` and kills the chart
ideal of the strict transform of the zero slice. -/
theorem chartPsiKillsOfTmulOne (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A)
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) →+* B)
    (hpsi : psi.comp (chartNuLift X Z A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      (chartTmulOne_mem_J X Z A ha) (Or.inl (chartNuU_tmul_one X A a))) = psi) :
    psi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
      (a := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) (chartSU_mem_J X Z A)) = 0 ∧
    (⨆ i : ℕ,
      (((Ideal.span {chartSU X A}).map
        (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))))).colon
        {(algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))))
          (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) ^ i})) ≤ RingHom.ker psi := by
  have hpsi_frac : psi (affineBlowUpAlgebra.frac (I := chartJ X Z A)
      (a := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) (chartSU_mem_J X Z A)) = 0 :=
    chartFactorInvariant X Z A ha h2 psi hpsi
  refine ⟨hpsi_frac, ?_⟩
  let L : Type := Γ(X.left, A.1)
  let R : Type := L ⊗[ℂ] Γ((PL).left, D0)
  let K : Ideal L := chartZA X Z A
  let J : Ideal R := chartJ X Z A
  let gam : R := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))
  let Jpoly : Ideal (Polynomial L) :=
    K.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
  let At := affineBlowUpAlgebra J gam
  let ft : At := affineBlowUpAlgebra.frac (I := J) (a := gam) (chartSU_mem_J X Z A)
  let I_t : Ideal At := (Ideal.span {chartSU X A}).map (algebraMap R At)
  let g_t : At := algebraMap R At gam
  let eS : Polynomial ℂ ≃ₐ[ℂ] Γ((PL).left, D0) :=
    AlgEquiv.ofBijective (Polynomial.aeval plChartS0) plChartS0_aeval_bijective_prod
  let eT : R ≃+* (L ⊗[ℂ] Polynomial ℂ) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm.toRingEquiv
  let eR : R ≃+* Polynomial L := eT.trans (tensorPolynomialEquiv L)
  let gpoly : Polynomial L := eR gam
  let Ap := affineBlowUpAlgebra Jpoly gpoly
  let I_p : Ideal Ap := (Ideal.span {(Polynomial.X : Polynomial L)}).map
    (algebraMap (Polynomial L) Ap)
  let g_p : Ap := algebraMap (Polynomial L) Ap gpoly
  let fpoly : Ap := affineBlowUpAlgebra.frac (I := Jpoly) (a := gpoly)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have heSX : eS Polynomial.X = plChartS0 := by
    change Polynomial.aeval plChartS0 Polynomial.X = plChartS0
    simp
  have heS_s0 : eS.symm plChartS0 = Polynomial.X :=
    (eS.symm_apply_eq).mpr heSX.symm
  have heR_tmul_one : ∀ b : L, eR (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
      Polynomial.C b := by
    intro b
    change (tensorPolynomialEquiv L) (eT (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
      Polynomial.C b
    have h1 : eT (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
        b ⊗ₜ[ℂ] (1 : Polynomial ℂ) := by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm
        (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) = b ⊗ₜ[ℂ] (1 : Polynomial ℂ)
      rw [Algebra.TensorProduct.congr_symm_apply]
      simp [Algebra.TensorProduct.map_tmul]
    rw [h1, tensorPolynomialEquiv_tmul_one L b]
  have heR_gam : eR gam = Polynomial.C a := heR_tmul_one a
  have heR_one_s0 : eR ((1 : L) ⊗ₜ[ℂ] plChartS0) = Polynomial.X := by
    change (tensorPolynomialEquiv L) (eT ((1 : L) ⊗ₜ[ℂ] plChartS0)) = Polynomial.X
    have h1 : eT ((1 : L) ⊗ₜ[ℂ] plChartS0) =
        (1 : L) ⊗ₜ[ℂ] Polynomial.X := by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℂ] L) eS).symm
        ((1 : L) ⊗ₜ[ℂ] plChartS0) = (1 : L) ⊗ₜ[ℂ] Polynomial.X
      rw [Algebra.TensorProduct.congr_symm_apply]
      simp [Algebra.TensorProduct.map_tmul, heS_s0]
    rw [h1, tensorPolynomialEquiv_one_X L]
  have heR_s : eR (chartSU X A) = Polynomial.X := by
    rw [chartSU_def]
    exact heR_one_s0
  have hspanC : Ideal.span ((fun b : L => Polynomial.C b) '' ↑(Z.ideal A)) =
      (Z.ideal A).map Polynomial.C := by
    rw [← Ideal.map_span]
    congr 2
    ext b
    simp
  have hJpoly : J.map eR.toRingHom = Jpoly := by
    change (chartJ X Z A).map eR.toRingHom =
      (chartZA X Z A).map Polynomial.C ⊔ Ideal.span {Polynomial.X}
    rw [chartJ_def, chartZA_def]
    rw [Ideal.map_span]
    have himg : eR.toRingHom '' (insert ((1 : L) ⊗ₜ[ℂ] plChartS0)
        ((fun b : L => b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(Z.ideal A))) =
        insert (Polynomial.X : Polynomial L)
          ((fun b : L => Polynomial.C b) '' ↑(Z.ideal A)) := by
      rw [Set.image_insert_eq, Set.image_image]
      have hs : eR.toRingHom ((1 : L) ⊗ₜ[ℂ] plChartS0) = Polynomial.X := heR_one_s0
      have hf : (fun b : L => eR.toRingHom (b ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))) =
          (fun b : L => Polynomial.C b) := by
        funext b
        exact heR_tmul_one b
      rw [hs, hf]
    rw [himg]
    rw [Ideal.span_insert, hspanC, sup_comm]
  obtain ⟨eChart0, heChart0⟩ :=
    affineBlowUpAlgebra_ringEquivOfRingEquiv (J := J) (J' := Jpoly) eR hJpoly
      (chartTmulOne_mem_J X Z A ha)
  let eChart : At ≃+* Ap := eChart0
  have heChart_alg : ∀ x : R,
      eChart (algebraMap R At x) = algebraMap (Polynomial L) Ap (eR x) := heChart0
  have heChart_g : eChart (algebraMap R At gam) = g_p := by
    have h := heChart_alg gam
    simpa [g_p] using h
  have heChart_s : eChart (algebraMap R At (chartSU X A)) = algebraMap (Polynomial L) Ap Polynomial.X := by
    have h := heChart_alg (chartSU X A)
    simpa [heR_s] using h
  have hI_t_map : Ideal.map eChart.toRingHom I_t = I_p := by
    change Ideal.map eChart.toRingHom
      (Ideal.map (algebraMap R At) (Ideal.span {chartSU X A})) =
      Ideal.map (algebraMap (Polynomial L) Ap) (Ideal.span {Polynomial.X})
    rw [Ideal.map_map]
    rw [Ideal.map_span, Ideal.map_span]
    simp only [Set.image_singleton]
    have hcomp : (eChart.toRingHom.comp (algebraMap R At)) (chartSU X A) =
        algebraMap (Polynomial L) Ap Polynomial.X := by
      change eChart (algebraMap R At (chartSU X A)) = _
      exact heChart_s
    rw [hcomp]
  have hspan_map : Ideal.map eChart.toRingHom (Ideal.span {g_t}) = Ideal.span {g_p} := by
    rw [Ideal.map_span]
    simp only [Set.image_singleton]
    have hcomp : eChart.toRingHom g_t = g_p := by
      change eChart (algebraMap R At gam) = _
      exact heChart_g
    rw [hcomp]
  have hcolon : ∀ i : ℕ,
      Ideal.map eChart.toRingHom (I_t.colon {g_t ^ i}) =
        I_p.colon {g_p ^ i} := by
    intro i
    rw [← Ideal.colon_span]
    rw [← Ideal.span_singleton_pow]
    have hmapc := Ideal.map_colon_of_bijective eChart.toRingHom eChart.bijective I_t
      (Ideal.span {g_t} ^ i)
    rw [hmapc]
    have hJmap : Ideal.map eChart.toRingHom (Ideal.span {g_t} ^ i) =
        Ideal.span {g_p} ^ i := by
      rw [Ideal.map_pow, hspan_map]
    rw [hI_t_map, hJmap, Ideal.span_singleton_pow, Ideal.colon_span]
  have hS_map_eq : Ideal.map eChart.toRingHom (⨆ i : ℕ, (I_t.colon {g_t ^ i})) =
      ⨆ i : ℕ, (I_p.colon {g_p ^ i}) := by
    rw [Ideal.map_iSup]
    apply congrArg iSup
    funext i
    exact hcolon i
  have hmap_le : Ideal.map eChart.toRingHom (⨆ i : ℕ, (I_t.colon {g_t ^ i})) ≤
      Ideal.span {fpoly} := by
    rw [hS_map_eq]
    exact affineBlowUpAlgebra_saturate_span_poly_le K ha gpoly heR_gam
  have he_f_tensor : eChart ft = fpoly := by
    have hft : algebraMap R At gam * ft = algebraMap R At (chartSU X A) :=
      affineBlowUpGenMulFrac (J := J) (g := gam) (chartSU_mem_J X Z A)
    have hfp : g_p * fpoly = algebraMap (Polynomial L) Ap Polynomial.X :=
      affineBlowUpGenMulFrac (J := Jpoly) (g := gpoly)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h1 := congrArg eChart hft
    rw [map_mul, heChart_g, heChart_s] at h1
    have hnzd : g_p ∈ nonZeroDivisors Ap :=
      affineBlowUpGenMemNonZeroDivisors Jpoly gpoly
    have h0 : g_p * (eChart ft - fpoly) = 0 := by
      calc g_p * (eChart ft - fpoly)
          = g_p * eChart ft - g_p * fpoly := by ring
        _ = 0 := by rw [h1, hfp, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).1 _ h0)
  have hsat_span : (⨆ i : ℕ, (I_t.colon {g_t ^ i})) ≤ Ideal.span {ft} := by
    intro r hr
    have hmem : eChart r ∈ Ideal.span {fpoly} := by
      exact hmap_le (Ideal.mem_map_of_mem eChart.toRingHom hr)
    rw [← he_f_tensor] at hmem
    rw [Ideal.mem_span_singleton] at hmem ⊢
    obtain ⟨q, hq⟩ := hmem
    refine ⟨eChart.symm q, ?_⟩
    apply eChart.injective
    rw [map_mul, eChart.apply_symm_apply]
    exact hq
  have hspan_le_ker : Ideal.span {ft} ≤ RingHom.ker psi := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hpsi_frac
  intro r hr
  exact hspan_le_ker (hsat_span hr)

end HodgeAtoms
