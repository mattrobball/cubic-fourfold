module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_infty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_sp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.endpoint_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_chart_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_strict_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.mono_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_easy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.act_minus_one_chart
public import Hironaka.Scheme.BlowUp.Glue.Charts
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Chart
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_generator_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_sp_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_chart_kernel
public import StacksFrontier.AlgebraicGeometry.Flatness.IsomorphismFunctorRepresentability
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The ring map from a blowup chart to the sections of an affine piece is invariant under
the `t = -1` twist of the chart ring. -/
theorem chartPsiInvariant
    (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (A : X.left.affineOpens)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hγiso : prodChartRingIso X A gamUA = gam)
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam)
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam)
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam) (prodChartRingIso X A x))
    (P : Over S) (P' : P.left.affineOpens) (hP'aff : IsAffineOpen P'.1)
    (fP : P ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hfP : letI := act
      MonoidalCategory.whiskerLeft T fP ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T P ≫ fP)
    (psi : affineBlowUpAlgebra (chartJ X Z A) gam →+* Γ(P.left, P'.1))
    (hfactor : P'.1.ι ≫ fP.left =
      hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom psi) ≫
        chartW X Z A gamUA hγ gam e) :
    psi.comp (chartNuLift X Z A gam hgamJ hgam) = psi := by
  let Spsi : Spec (CommRingCat.of (Γ(P.left, P'.1))) ⟶
      Spec (CommRingCat.of (affineBlowUpAlgebra (chartJ X Z A) gam)) :=
    Spec.map (CommRingCat.ofHom psi)
  let Snu : Spec (CommRingCat.of (affineBlowUpAlgebra (chartJ X Z A) gam)) ⟶
      Spec (CommRingCat.of (affineBlowUpAlgebra (chartJ X Z A) gam)) :=
    Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam))
  let CW : Spec (CommRingCat.of (affineBlowUpAlgebra (chartJ X Z A) gam)) ⟶
      (Bl[X ⊗ PL, Cn[X,Z]]).left :=
    chartW X Z A gamUA hγ gam e
  let isoP : P'.1.toScheme ≅ Spec (CommRingCat.of (Γ(P.left, P'.1))) := hP'aff.isoSpec
  have hfix : fP.left ≫ (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left = fP.left := by
    have h := congrArg CommaMorphism.left (fixedMinusOne X Z act P fP hfP)
    simpa using h
  have hreach : (isoP.hom ≫ Spsi ≫ CW) ≫
      (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left = isoP.hom ≫ Spsi ≫ CW := by
    calc (isoP.hom ≫ Spsi ≫ CW) ≫
          (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left
        = (P'.1.ι ≫ fP.left) ≫
            (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left := by rw [hfactor]
      _ = P'.1.ι ≫ (fP.left ≫
            (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) := Category.assoc _ _ _
      _ = P'.1.ι ≫ fP.left := by rw [hfix]
      _ = isoP.hom ≫ Spsi ≫ CW := hfactor
  have hact := actMinusOneChart X Z act hequiv A gam hgamJ hgam gamUA hγ hγiso e he
  have hreach2 : isoP.hom ≫ Spsi ≫ Snu ≫ CW = isoP.hom ≫ Spsi ≫ CW := by
    calc isoP.hom ≫ Spsi ≫ Snu ≫ CW
        = isoP.hom ≫ Spsi ≫ (Snu ≫ CW) := by simp only [Category.assoc]
      _ = isoP.hom ≫ Spsi ≫ (CW ≫
            (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) := by rw [hact]
      _ = (isoP.hom ≫ Spsi ≫ CW) ≫
            (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left := by simp only [Category.assoc]
      _ = isoP.hom ≫ Spsi ≫ CW := hreach
  have hEq2 : Spsi ≫ Snu ≫ CW = Spsi ≫ CW := by
    have h := congrArg (fun m => isoP.inv ≫ m) hreach2
    have h' : isoP.inv ≫ isoP.hom ≫ Spsi ≫ Snu ≫ CW =
        isoP.inv ≫ isoP.hom ≫ Spsi ≫ CW := by
      simpa only [Category.assoc] using h
    simp only [← Category.assoc, isoP.inv_hom_id, Category.id_comp] at h'
    exact h'
  haveI : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
    change IsIso (Scheme.Spec.map e.toCommRingCatIso.op.hom)
    infer_instance
  have hEq2' : Spsi ≫ Snu ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      Spsi ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
    have h := hEq2
    dsimp [CW] at h
    rw [chartW_def] at h
    exact (cancel_mono (blowUpOf.chart (Cn[X,Z])
      (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩)).mp h
  haveI : Mono (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    IsIso.mono_of_iso _
  have hEq3 : Spsi ≫ Snu = Spsi := by
    exact (cancel_mono (Spec.map (CommRingCat.ofHom e.toRingHom))).mp hEq2'
  have hmapEq : Spec.map (CommRingCat.ofHom (psi.comp
      (chartNuLift X Z A gam hgamJ hgam))) =
      Spec.map (CommRingCat.ofHom psi) := by
    have hEq3' : Spec.map (CommRingCat.ofHom psi) ≫
        Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam)) =
        Spec.map (CommRingCat.ofHom psi) := hEq3
    calc Spec.map (CommRingCat.ofHom (psi.comp
            (chartNuLift X Z A gam hgamJ hgam)))
        = Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam) ≫
            CommRingCat.ofHom psi) := rfl
      _ = Spec.map (CommRingCat.ofHom psi) ≫
            Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam)) :=
          Spec.map_comp _ _
      _ = Spec.map (CommRingCat.ofHom psi) := hEq3'
  have hringEq : CommRingCat.ofHom (psi.comp
      (chartNuLift X Z A gam hgamJ hgam)) = CommRingCat.ofHom psi :=
    Spec.map_injective hmapEq
  exact congrArg CommRingCat.Hom.hom hringEq

/-- In the global sections of any open subset of a scheme over `Spec ℂ`, `2` is a unit. -/
theorem isUnit_two_sections (P : Over S) (U : P.left.Opens) :
    IsUnit (2 : Γ(P.left, U)) := by
  let c : ℂ →+* Γ(P.left, U) :=
    (P.hom.appLE ⊤ U le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hc2 : c 2 = (2 : Γ(P.left, U)) := by
    exact map_natCast c 2
  have h2C : IsUnit (2 : ℂ) := by norm_num
  have hmap : IsUnit (c 2) := IsUnit.map c h2C
  rwa [hc2] at hmap

/-- The chart ideal of either relevant piece dies under any twist-invariant ring map to a
ring where `2` is invertible: on the `s`-chart for `cc`, and on every `a ⊗ 1`-chart for `sp`. -/
theorem chartPsiKillsOfCCOrSP
    (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens)
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (hγiso : prodChartRingIso X A gamUA = gam)
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam)
    (he : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
      algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
        (affineBlowUpAlgebra (chartJ X Z A) gam) (prodChartRingIso X A x))
    {B : Type*} [CommRing B] (h2 : IsUnit (2 : B))
    (psi : affineBlowUpAlgebra (chartJ X Z A) gam →+* B)
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam)
    (hpsi_inv : psi.comp (chartNuLift X Z A gam hgamJ hgam) = psi) :
    (gam = chartSU X A →
      Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) cc.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi) ∧
    (∀ (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A),
      a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) = gam →
      Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) sp.left.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi) := by
  constructor
  · intro hs
    exact chartPsiKillsOfCCChartIdealSU X Z A cc hccker gam hs gamUA hγ hγiso e he
      h2 psi hgamJ hgam hpsi_inv
  · intro a ha haeq
    exact chartPsiKillsOfSPChartIdealTmulOne X Z A sp hspφ a ha gam haeq gamUA hγ hγiso
      e he h2 psi hgamJ hgam hpsi_inv

/-- If a closed immersion `Cmap` has kernel contained in the kernels of `cc` and `sp`, then
any chart map whose pullback kills the chart ideal of `Cmap` lifts through `Cmap`. -/
theorem exists_lift_of_chartKill
    (X : Over S) (Z : X.left.IdealSheafData)
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (Cmap : ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left ⟶ (Bl[X ⊗ PL, Cn[X,Z]]).left)
    (hCI : IsClosedImmersion Cmap)
    (hker_cc : Cmap.ker ≤ cc.left.ker)
    (hker_sp : Cmap.ker ≤ sp.left.ker)
    (A : X.left.affineOpens)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam)
    {C : Type} [CommRing C]
    (psi : affineBlowUpAlgebra (chartJ X Z A) gam →+* C)
    (hchartKill :
      (gam = chartSU X A →
        Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) cc.left.ker
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi) ∧
      (∀ (a : Γ(X.left, A.1)) (ha : a ∈ chartZA X Z A),
        a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) = gam →
        Ideal.map e (AlgebraicGeometry.chartIdeal (Cn[X,Z]) sp.left.ker
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤ RingHom.ker psi))
    (hgamS : gam = chartSU X A ∨
      ∃ a ∈ chartZA X Z A, a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) = gam)
    (ψ' : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA →+* C)
    (hpsi_psi' : ∀ x, psi (e.toRingHom x) = ψ' x) :
    ∃ l0 : Spec (CommRingCat.of C) ⟶ ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left,
      l0 ≫ Cmap =
        Spec.map (CommRingCat.ofHom ψ') ≫
          blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
            ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ := by
  let chart := blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
    ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩
  have hchartIdeal_mono : ∀ {J1 J2 : (Cn[X,Z]).blowUp.IdealSheafData},
      J1 ≤ J2 →
      AlgebraicGeometry.chartIdeal (Cn[X,Z]) J1
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ ≤
      AlgebraicGeometry.chartIdeal (Cn[X,Z]) J2
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ := by
    intro J1 J2 hJ
    unfold AlgebraicGeometry.chartIdeal
    apply Ideal.comap_mono
    exact (Scheme.IdealSheafData.le_def.mp
      (Scheme.IdealSheafData.comap_mono (f := Scheme.IdealSheafData.blowUp.chart
        (Cn[X,Z]) ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) hJ))
      ⟨⊤, isAffineOpen_top _⟩
  have hchartIdeal_le_ker_psi' :
      AlgebraicGeometry.chartIdeal (Cn[X,Z]) Cmap.ker
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ ≤ RingHom.ker ψ' := by
    intro x hx
    rw [RingHom.mem_ker] at ⊢
    rcases hgamS with hs | ⟨a, ha, haeq⟩
    · have hI := hchartIdeal_mono hker_cc hx
      have hK := hchartKill.1 hs
      have hmem := hK (Ideal.mem_map_of_mem e.toRingHom hI)
      rw [RingHom.mem_ker] at hmem
      have hval : psi (e.toRingHom x) = ψ' x := hpsi_psi' x
      rwa [hval] at hmem
    · have hI := hchartIdeal_mono hker_sp hx
      have hK := hchartKill.2 a ha haeq
      have hmem := hK (Ideal.mem_map_of_mem e.toRingHom hI)
      rw [RingHom.mem_ker] at hmem
      have hval : psi (e.toRingHom x) = ψ' x := hpsi_psi' x
      rwa [hval] at hmem
  have hcomap_chart_le :
      Cmap.ker.comap chart ≤ (Spec.map (CommRingCat.ofHom ψ')).ker := by
    have hspec : AlgebraicGeometry.specIdealSheaf
        (AlgebraicGeometry.chartIdeal (Cn[X,Z]) Cmap.ker
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≤
        AlgebraicGeometry.specIdealSheaf (RingHom.ker ψ') :=
      (AlgebraicGeometry.specIdealSheaf_le_iff _ _).mpr hchartIdeal_le_ker_psi'
    have hcomap_eq : Cmap.ker.comap chart =
        AlgebraicGeometry.specIdealSheaf
          (AlgebraicGeometry.chartIdeal (Cn[X,Z]) Cmap.ker
            ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) :=
      AlgebraicGeometry.comap_chart_eq_specIdealSheaf
        (I := Cn[X,Z]) (J' := Cmap.ker)
        (U := ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) (a := ⟨gamUA, hγ⟩)
    have hker_spec : (Spec.map (CommRingCat.ofHom ψ')).ker =
        AlgebraicGeometry.specIdealSheaf (RingHom.ker ψ') := by
      rw [Scheme.Hom.ker_Spec_map]
      rfl
    rw [hcomap_eq, hker_spec]
    exact hspec
  have hglobal_ker_le :
      Cmap.ker ≤ ((Spec.map (CommRingCat.ofHom ψ')).ker).map chart :=
    ((Scheme.IdealSheafData.map_gc (f := chart)).le_iff_le).mp hcomap_chart_le
  have hker_g : Cmap.ker ≤
      (Spec.map (CommRingCat.ofHom ψ') ≫ chart).ker := by
    rw [Scheme.Hom.ker_comp]
    exact hglobal_ker_le
  haveI : IsClosedImmersion Cmap := hCI
  obtain ⟨l0, hl0⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iff_ker_le Cmap
      (Spec.map (CommRingCat.ofHom ψ') ≫ chart)).mpr hker_g
  exact ⟨l0, hl0⟩

end HodgeAtoms
