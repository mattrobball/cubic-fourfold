module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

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
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The ideal of `Z` on an affine open `A` of `X`, as an ideal of sections on `A`. -/
noncomputable def chartZA (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) : Ideal Γ(X.left, A.1) :=
  Z.ideal A

/-- The chart coordinate `s` in the tensor chart ring. -/
noncomputable def chartSU (X : Over S) (A : X.left.affineOpens) :
    Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0) :=
  1 ⊗ₜ[ℂ] plChartS0

/-- The centre ideal in the tensor chart ring. -/
noncomputable def chartJ (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) : Ideal (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :=
  Ideal.span (insert (1 ⊗ₜ[ℂ] plChartS0)
    ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(chartZA X Z A)))

/-- The `t = -1` specialization on sections of the standard chart, for the
structure `ℂ`-algebra structure. -/
noncomputable def chartNuD0 : Γ((PL).left, D0) →ₐ[ℂ] Γ((PL).left, D0) :=
  AlgHom.mk'
    (@AlgHom.toRingHom ℂ Γ((PL).left, D0) Γ((PL).left, D0) _ _ _ plChartAlgebra plChartAlgebra
      plChartNu)
    (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, ← prodChartAlgebraMapEq c, map_mul,
        show @AlgHom.toRingHom ℂ Γ((PL).left, D0) Γ((PL).left, D0) _ _ _ plChartAlgebra
            plChartAlgebra plChartNu
          (@algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c) =
          @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c from
          @AlgHom.commutes ℂ Γ((PL).left, D0) Γ((PL).left, D0) _ _ _ plChartAlgebra
            plChartAlgebra plChartNu c])

theorem chartNuD0_s0 : chartNuD0 plChartS0 = -plChartS0 := plChartNu_s0

/-- The `t = -1` specialization on the tensor chart ring. -/
noncomputable def chartNuU (X : Over S) (A : X.left.affineOpens) :
    (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) →ₐ[ℂ]
      (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ Γ(X.left, A.1)) chartNuD0

theorem chartNuU_tmul (X : Over S) (A : X.left.affineOpens)
    (a : Γ(X.left, A.1)) (d : Γ((PL).left, D0)) :
    chartNuU X A (a ⊗ₜ[ℂ] d) = a ⊗ₜ[ℂ] chartNuD0 d := by
  simp [chartNuU, Algebra.TensorProduct.map_tmul]

theorem chartNuU_sU (X : Over S) (A : X.left.affineOpens) :
    chartNuU X A (chartSU X A) = -chartSU X A := by
  show chartNuU X A ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) =
    -((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0)
  rw [chartNuU_tmul, chartNuD0_s0]
  simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul]

theorem chartNuU_tmul_one (X : Over S) (A : X.left.affineOpens) (a : Γ(X.left, A.1)) :
    chartNuU X A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) = a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) := by
  rw [chartNuU_tmul, map_one]

theorem chartJ_map_nu (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens) :
    (chartJ X Z A).map (chartNuU X A).toRingHom = chartJ X Z A := by
  have hJ : chartJ X Z A = Ideal.span (insert (1 ⊗ₜ[ℂ] plChartS0)
      ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(chartZA X Z A))) := rfl
  have hf1 : (chartNuU X A) ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) =
      -((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) := by
    rw [chartNuU_tmul, chartNuD0_s0]
    simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  rw [hJ, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show (chartNuU X A) y ∈ _
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · rw [hf1]
      exact neg_mem (Ideal.subset_span (Set.mem_insert _ _))
    · obtain ⟨a, ha, rfl⟩ := hy
      show (chartNuU X A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) ∈ _
      rw [chartNuU_tmul_one]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
  · rw [Ideal.span_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · have hmem : (chartNuU X A) ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) ∈
          ↑(Ideal.span (⇑(chartNuU X A).toRingHom ''
            insert ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0)
              ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) ''
                ↑(chartZA X Z A)))) :=
        Ideal.subset_span ⟨(1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0, Set.mem_insert _ _, rfl⟩
      have hneg : ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) =
          -(chartNuU X A) ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0) := by rw [hf1, neg_neg]
      have hmem2 := neg_mem hmem
      rw [← hneg] at hmem2
      exact hmem2
    · obtain ⟨a, ha, rfl⟩ := hy
      show a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) ∈ _
      exact Ideal.subset_span ⟨a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)),
        Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩, chartNuU_tmul_one X A a⟩

theorem chartSU_mem_J (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens) :
    chartSU X A ∈ chartJ X Z A :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem chartTmulOne_mem_J (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A) :
    a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) ∈ chartJ X Z A :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)

/-- The twist ring map to a chart ring sends the generator to a nonzerodivisor. -/
theorem chartNuLiftCond_g (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam) :
    ((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
      (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom) gam ∈
    nonZeroDivisors (affineBlowUpAlgebra (chartJ X Z A) gam) := by
  have hg := affineBlowUpGenMemNonZeroDivisors (chartJ X Z A) gam
  rw [RingHom.comp_apply,
    show (chartNuU X A).toRingHom gam = (chartNuU X A) gam from rfl]
  rcases hgam with h | h
  · rw [h]
    exact hg
  · rw [h, map_neg]
    rw [mem_nonZeroDivisors_iff] at hg ⊢
    refine ⟨fun x hx => hg.1 x (neg_eq_zero.mp ((neg_mul _ x).symm.trans hx)),
      fun x hx => hg.2 x (neg_eq_zero.mp ((mul_neg x _).symm.trans hx))⟩

/-- The twist ring map to a chart ring maps the centre ideal onto the principal ideal. -/
theorem chartNuLiftCond_J (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam) :
    (chartJ X Z A).map
      ((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom) =
    Ideal.span {((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom) gam} := by
  have step1 : (chartJ X Z A).map
        ((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom) =
      ((chartJ X Z A).map (chartNuU X A).toRingHom).map
        (algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
          (affineBlowUpAlgebra (chartJ X Z A) gam)) := (Ideal.map_map _ _).symm
  rw [step1, chartJ_map_nu, affineBlowUpAlgebra.map_algebraMap_eq_span_singleton hgamJ]
  rcases hgam with h | h
  · rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom gam = (chartNuU X A) gam from rfl, h]
  · rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom gam = (chartNuU X A) gam from rfl, h, map_neg,
      Ideal.span_singleton_neg]

/-- The lift of the `t = -1` twist to a blowup chart ring. -/
noncomputable def chartNuLift (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam) :
    affineBlowUpAlgebra (chartJ X Z A) gam →+* affineBlowUpAlgebra (chartJ X Z A) gam :=
  affineBlowUpAlgebra.lift
    ((algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
      (affineBlowUpAlgebra (chartJ X Z A) gam)).comp (chartNuU X A).toRingHom)
    hgamJ (chartNuLiftCond_g X Z A gam hgamJ hgam) (chartNuLiftCond_J X Z A gam hgamJ hgam)

theorem chartNuLift_frac_sU (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A) (hgam : chartNuU X A gam = gam) :
    chartNuLift X Z A gam hgamJ (Or.inl hgam)
        (affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := gam) (chartSU_mem_J X Z A)) =
      -affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := gam) (chartSU_mem_J X Z A) :=
  affineBlowUpFracLiftNegOfPos _ hgamJ (chartNuLiftCond_g X Z A gam hgamJ (Or.inl hgam))
    (chartNuLiftCond_J X Z A gam hgamJ (Or.inl hgam))
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom gam = (chartNuU X A) gam from rfl, hgam])
    (chartSU_mem_J X Z A)
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom (chartSU X A) = (chartNuU X A) (chartSU X A) from rfl,
      chartNuU_sU X A, map_neg])

theorem chartNuLift_frac_tmul (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A) (hgam : chartNuU X A gam = gam)
    {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A) :
    chartNuLift X Z A gam hgamJ (Or.inl hgam)
        (affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := gam) (chartTmulOne_mem_J X Z A ha)) =
      affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := gam) (chartTmulOne_mem_J X Z A ha) :=
  affineBlowUpFracLiftPos _ hgamJ (chartNuLiftCond_g X Z A gam hgamJ (Or.inl hgam))
    (chartNuLiftCond_J X Z A gam hgamJ (Or.inl hgam))
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom gam = (chartNuU X A) gam from rfl, hgam])
    (chartTmulOne_mem_J X Z A ha)
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
        a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) from chartNuU_tmul_one X A a])

theorem chartNuLiftS_frac_tmul (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) {a : Γ(X.left, A.1)} (ha : a ∈ chartZA X Z A) :
    chartNuLift X Z A (chartSU X A) (chartSU_mem_J X Z A) (Or.inr (chartNuU_sU X A))
        (affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := chartSU X A)
          (chartTmulOne_mem_J X Z A ha)) =
      -affineBlowUpAlgebra.frac (I := chartJ X Z A) (a := chartSU X A)
          (chartTmulOne_mem_J X Z A ha) :=
  affineBlowUpFracLiftNeg _ (chartSU_mem_J X Z A)
    (chartNuLiftCond_g X Z A (chartSU X A) (chartSU_mem_J X Z A) (Or.inr (chartNuU_sU X A)))
    (chartNuLiftCond_J X Z A (chartSU X A) (chartSU_mem_J X Z A) (Or.inr (chartNuU_sU X A)))
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom (chartSU X A) = (chartNuU X A) (chartSU X A) from rfl,
      chartNuU_sU, map_neg])
    (chartTmulOne_mem_J X Z A ha)
    (by rw [RingHom.comp_apply,
      show (chartNuU X A).toRingHom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
        a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) from chartNuU_tmul_one X A a])

theorem chartEval0D0_s0 (X : Over S) (A : X.left.affineOpens) :
    prodChartEval0D0 X A plChartS0 = 0 :=
  prodChartEval0D0_s0 X A

theorem chartEval0D0_nu (X : Over S) (A : X.left.affineOpens) :
    (prodChartEval0D0 X A).comp chartNuD0 = prodChartEval0D0 X A := by
  apply AlgHom.ext
  intro d
  obtain ⟨p, rfl⟩ := plChartS0_aeval_surjective d
  rw [AlgHom.comp_apply]
  induction p using Polynomial.induction_on with
  | C c =>
      simp only [Polynomial.aeval_C, prodChartAlgebraMapEq, AlgHom.commutes]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq]
  | monomial n a =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.aeval_monomial, prodChartAlgebraMapEq, AlgHom.commutes,
        chartNuD0_s0, map_neg, chartEval0D0_s0, neg_zero]

theorem chartEval0_sU (X : Over S) (A : X.left.affineOpens) :
    prodChartEval0 X A (chartSU X A) = 0 := by
  rw [show chartSU X A = (1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0 from rfl]
  exact prodChartEval0_sU X A

end HodgeAtoms
