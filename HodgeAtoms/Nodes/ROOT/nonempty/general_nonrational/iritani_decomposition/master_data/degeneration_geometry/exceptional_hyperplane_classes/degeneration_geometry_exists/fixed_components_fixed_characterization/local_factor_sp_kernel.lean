module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
public import Hironaka.Scheme.BlowUpSequence.Remark33Iso
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_poly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_strict_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.slice_ker_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.tensor_polynomial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a_poly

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
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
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

/-- In the `a ⊗ 1`-chart, the chart ideal of the strict transform piece `sp` is killed by any
twist-invariant ring map to a ring where `2` is invertible. -/
theorem chartPsiKillsOfTmulOneChartIdeal
    (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
    (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (hγiso : prodChartRingIso X A gamUA = a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))))
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))))
        (prodChartRingIso X A x))
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) →+* B)
    (hpsi : psi.comp (chartNuLift X Z A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      (chartTmulOne_mem_J X Z A ha) (Or.inl (chartNuU_tmul_one X A a))) = psi) :
    Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) sp.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi := by
  let L : Type := Γ(X.left, A.1)
  let R : Type := L ⊗[ℂ] Γ((PL).left, D0)
  let U : (X ⊗ PL).left.affineOpens := ⟨UA[X,A], prodChartUIsAffineOpen X A⟩
  let gamR : R := a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))
  let AU := affineBlowUpAlgebra ((Cn[X,Z]).ideal U) gamUA
  let At := affineBlowUpAlgebra (chartJ X Z A) gamR
  let xAU : AU := algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU gamUA
  let galg : At := algebraMap R At gamR
  have hD0 : IsAffineOpen D0 := by
    haveI : IsAffineHom π₂ := Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂
  have hkill := (chartPsiKillsOfTmulOne X Z A ha h2 psi hpsi).2
  have hspker : sp.left.ker =
      ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker).strictTransform
        (Cn[X,Z]) := sp_ker_eq X Z sp hspφ
  rw [hspker]
  have hstrict := chartIdeal_strictTransform (I := Cn[X,Z])
    (J := (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker) U ⟨gamUA, hγ⟩
  rw [hstrict]
  rw [Ideal.map_iSup]
  apply iSup_le
  intro i
  have hxU : e xAU = galg := by
    change e (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU gamUA) = galg
    rw [he gamUA, hγiso]
  have hIe_sl : Ideal.map e.toRingHom
      (Ideal.map (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU)
        ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.ideal U)) =
      Ideal.map (algebraMap R At) (Ideal.span {chartSU X A}) := by
    rw [Ideal.map_map]
    have hcomp : e.toRingHom.comp (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU) =
        (algebraMap R At).comp (prodChartRingIso X A).toRingHom := by
      apply RingHom.ext
      intro x
      exact he x
    rw [hcomp, ← Ideal.map_map]
    congr 1
    rw [sliceKer_ideal_map X A hD0, chartSU_def]
  have hcL : ((((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.ideal U).map
        (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU)).colon {xAU ^ i}) =
      ((((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.ideal U).map
        (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU)).colon
        ↑(Ideal.span {xAU} ^ i)) := by
    rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
  have hcR : (((Ideal.span {chartSU X A}).map (algebraMap R At))).colon
        {(algebraMap R At gamR) ^ i} =
      (((Ideal.span {chartSU X A}).map (algebraMap R At))).colon
        ↑(Ideal.span {algebraMap R At gamR} ^ i) := by
    rw [← Ideal.colon_span, ← Ideal.span_singleton_pow]
  change Ideal.map e.toRingHom
      ((((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.ideal U).map
        (algebraMap Γ((X ⊗ PL).left, UA[X,A]) AU)).colon {xAU ^ i}) ≤ RingHom.ker psi
  rw [hcL]
  rw [Ideal.map_colon_of_bijective e.toRingHom e.bijective _
    (Ideal.span {xAU} ^ i)]
  have hJmap : Ideal.map e.toRingHom (Ideal.span {xAU}) = Ideal.span {galg} := by
    rw [Ideal.map_span]
    simp only [Set.image_singleton]
    exact congrArg Ideal.span (congrArg singleton hxU)
  rw [Ideal.map_pow, hIe_sl, hJmap]
  rw [← hcR]
  refine (le_iSup (fun j : ℕ =>
    (((Ideal.span {chartSU X A}).map (algebraMap R At))).colon
      {(algebraMap R At gamR) ^ j}) i).trans hkill

end HodgeAtoms
