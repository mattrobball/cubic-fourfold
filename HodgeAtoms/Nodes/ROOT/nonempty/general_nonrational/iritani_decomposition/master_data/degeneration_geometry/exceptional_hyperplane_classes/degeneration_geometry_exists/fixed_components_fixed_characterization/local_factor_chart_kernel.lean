module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_sp_kernel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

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

/-- In the `s`-chart, the chart ideal of `cc` is killed, with the hypotheses stated for an
arbitrary chart generator `gamR` known to equal `chartSU`. -/
theorem chartPsiKillsOfCCChartIdealSU
    (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (gamR : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamR : gamR = chartSU X A)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (hγiso : prodChartRingIso X A gamUA = gamR)
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gamR)
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gamR) (prodChartRingIso X A x))
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) gamR →+* B)
    (hgamJ : gamR ∈ chartJ X Z A)
    (hgam : chartNuU X A gamR = gamR ∨ chartNuU X A gamR = -gamR)
    (hpsi : psi.comp (chartNuLift X Z A gamR hgamJ hgam) = psi) :
    Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) cc.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi := by
  subst gamR
  exact chartPsiKillsOfSUChartIdeal X Z A cc hccker gamUA hγ hγiso e he h2 psi hpsi

/-- In the `a ⊗ 1`-chart, the chart ideal of `sp` is killed, with the hypotheses stated for an
arbitrary chart generator `gamR` known to equal `a ⊗ 1`. -/
theorem chartPsiKillsOfSPChartIdealTmulOne
    (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
    (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A)
    (gamR : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (haeq : a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) = gamR)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (hγiso : prodChartRingIso X A gamUA = gamR)
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gamR)
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gamR) (prodChartRingIso X A x))
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) gamR →+* B)
    (hgamJ : gamR ∈ chartJ X Z A)
    (hgam : chartNuU X A gamR = gamR ∨ chartNuU X A gamR = -gamR)
    (hpsi : psi.comp (chartNuLift X Z A gamR hgamJ hgam) = psi) :
    Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) sp.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi := by
  subst gamR
  exact chartPsiKillsOfTmulOneChartIdeal X Z A sp hspφ a ha gamUA hγ hγiso e he h2 psi hpsi

end HodgeAtoms
