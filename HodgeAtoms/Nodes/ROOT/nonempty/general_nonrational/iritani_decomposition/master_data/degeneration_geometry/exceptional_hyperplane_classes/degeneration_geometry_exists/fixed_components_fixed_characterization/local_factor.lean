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
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_infty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_sp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.endpoint_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_chart_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_strict_transform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.mono_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_easy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.act_minus_one_chart
import Hironaka.Scheme.BlowUp.Glue.Charts
import Hironaka.Scheme.BlowUp.AffineBlowUp.Chart
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_generator_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_cc_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_a
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_sp_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_chart_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor_tail
import StacksFrontier.AlgebraicGeometry.Flatness.IsomorphismFunctorRepresentability
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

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

/-- The coproduct map of the three components is a closed immersion: the
strict transform piece `sp` is unique with its blowdown equation, so it is
the one from `degenerationFixedComponents_strictTransform`. -/
theorem mcIsClosedImmersion (X : Over S) (Z : X.left.IdealSheafData)
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccφ : cc.left ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)])
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) :
    IsClosedImmersion (coprod.desc (coprod.desc inf sp) cc).left := by
  obtain ⟨st, sp0, hsp0left, hexc0, hsp0φ⟩ :=
    degenerationFixedComponents_strictTransform X Z
  have hfI : (Cn[X,Z].comap
      ((φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)).IsInvertible := by
    have e1 : Cn[X,Z].comap
          ((φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
        Z.exceptionalDivisor := by
      show Cn[X,Z].comap (Z.blowUpπ ≫
        (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) = _
      exact masterCentreComapBlowUpSliceZero X Z
    rw [e1]
    exact Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z
  have e1 : sp.left ≫ (Cn[X,Z]).blowUpπ =
      (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have h : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
        φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := hspφ
    have h2 := congrArg CommaMorphism.left h
    simpa using h2
  have e2 : sp0.left ≫ (Cn[X,Z]).blowUpπ =
      (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have h : sp0 ≫ φ[X ⊗ PL, Cn[X,Z]] =
        φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := hsp0φ
    have h2 := congrArg CommaMorphism.left h
    simpa using h2
  have hsp_eq : sp = sp0 := by
    apply Over.OverMorphism.ext
    show sp.left = sp0.left
    exact Scheme.IdealSheafData.blowUp.hom_ext Cn[X,Z] _ hfI _ _ e1 e2
  subst hsp_eq
  exact degenerationFixedComponents_closedImmersion X Z st sp hsp0left hexc0 hsp0φ
    inf hinfφ cc hccφ hccker

/-- Local factorization over the zero slice: at every point of a piece lying
over the zero slice, a fixed morphism factors through the coproduct map on
a neighbourhood (in a generator blowup chart, by the `t = -1` computation). -/
theorem localFactorZeroSlice (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccφ : cc.left ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)])
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])
    (P : Over S) (fP : P ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hfP : letI := act
      MonoidalCategory.whiskerLeft T fP ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T P ≫ fP)
    (gP : P ⟶ X)
    (hgP : fP ≫ φ[X ⊗ PL, Cn[X,Z]] =
      gP ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) :
    ∀ x : P.left, ∃ (U : Scheme.{0}) (u : U ⟶ P.left), IsOpenImmersion u ∧
      x ∈ Set.range u ∧ ∃ g : U ⟶ ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left,
        u ≫ fP.left = g ≫ (coprod.desc (coprod.desc inf sp) cc).left := by
  intro p
  -- Step 1: the `Over S` identity `fP ≫ φ = gP ≫ slice` gives the point equation
  -- `H (fP.left p) = zeroEndpoint (gP.left p)` where `H := pullback.snd X.hom (PL).hom`.
  have hOver : fP ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ CartesianMonoidalCategory.snd X PL =
      gP ≫ (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
    calc fP ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ CartesianMonoidalCategory.snd X PL
        = (fP ≫ φ[X ⊗ PL, Cn[X,Z]]) ≫ CartesianMonoidalCategory.snd X PL :=
            (Category.assoc _ _ _).symm
      _ = (gP ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) ≫
            CartesianMonoidalCategory.snd X PL := by rw [hgP]
      _ = gP ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫
            CartesianMonoidalCategory.snd X PL) := Category.assoc _ _ _
      _ = gP ≫ (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
            have := CartesianMonoidalCategory.lift_snd (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
            exact congrArg (gP ≫ ·) this
  have hpt : (pullback.snd X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left ((toUnit X : X ⟶ 𝟙_ (Over S)).left (gP.left p)) := by
    have h := congrArg (fun m : P.left ⟶ (PL).left => m p) (congrArg CommaMorphism.left hOver)
    simp only [Over.comp_left, Over.homMk_left] at h
    exact h
  -- hence `q` lies over `D0`, and since `q` lies in the preimage of `A` under the first
  -- projection (as `gP.left p ∈ A`), `q` lies in the product chart `UA[X,A]` for
  -- `A ∋ gP.left p`.
  have hqD0 : (pullback.snd X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) ∈ D0 := by
    show (pullback.snd X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) ∈
      (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    change (pullback.snd X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) ∈ D0
    rw [hpt]
    -- `plChartEndpointZeroPreimage` is `⊤ ≤ (endpoint 0).left ⁻¹ᵁ D0`; membership in `⊤` is
    -- automatic, and `⊤ ≤ U` gives membership in `U`
    exact plChartEndpointZeroPreimage (x := (toUnit X : X ⟶ 𝟙_ (Over S)).left (gP.left p))
      (TopologicalSpace.Opens.mem_top _)
  obtain ⟨A, hA⟩ := Scheme.IdealSheafData.exists_affineOpens_mem (gP.left p)
  -- the point `q` of `X ⊗ PL` lies in `UA[X,A]`
  have hUA : (fP.left ≫ (Cn[X,Z]).blowUpπ) p ∈ UA[X,A] := by
    refine ⟨?_, hqD0⟩
    -- first coordinate `X`: `(fst) (q) = gP.left p` from `hgP` and `slice ≫ fst = 𝟙 X`
    have hfst : (fP.left ≫ (Cn[X,Z]).blowUpπ) ≫ (pullback.fst X.hom (PL).hom) = gP.left := by
      have hOver' : fP ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ CartesianMonoidalCategory.fst X PL = gP ≫ 𝟙 X := by
        calc fP ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ CartesianMonoidalCategory.fst X PL
            = (fP ≫ φ[X ⊗ PL, Cn[X,Z]]) ≫ CartesianMonoidalCategory.fst X PL :=
                (Category.assoc _ _ _).symm
          _ = (gP ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) ≫
                CartesianMonoidalCategory.fst X PL := by rw [hgP]
          _ = gP ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫
                CartesianMonoidalCategory.fst X PL) := Category.assoc _ _ _
          _ = gP ≫ 𝟙 X := by
                have hf := CartesianMonoidalCategory.lift_fst (𝟙 X)
                  (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
                exact congrArg (gP ≫ ·) hf
      have h := congrArg (fun m : P ⟶ X => m.left) hOver'
      have hfstleft : (CartesianMonoidalCategory.fst X PL).left = pullback.fst X.hom (PL).hom :=
        Over.fst_left
      simpa [Over.comp_left, Over.homMk_left, hfstleft] using h
    have hpt' : (fP.left ≫ (Cn[X,Z]).blowUpπ) ≫ (pullback.fst X.hom (PL).hom) |> fun m =>
        m p = gP.left p := congrArg (fun m : P.left ⟶ X.left => m p) hfst
    show (pullback.fst X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) ∈ A.1
    rw [show (pullback.fst X.hom (PL).hom) ((fP.left ≫ (Cn[X,Z]).blowUpπ) p) = gP.left p from hpt']
    exact hA
  -- Step 2: `q` lies in the image of the global chart of a generator of the centre
  -- ideal on `UA[X,A]` among the eigenvectors of the `t = -1` twist: `1 ⊗ s0` (negated)
  -- or `a ⊗ 1` with `a` in the centre ideal on `A` (fixed).
  let S0 : Set (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :=
    insert (chartSU X A)
      ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(chartZA X Z A))
  let G : Set Γ((X ⊗ PL).left, UA[X,A]) :=
    { x | prodChartRingIso X A x ∈ S0 }
  have hG : Ideal.span G = (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ := by
    have hf : Function.Bijective (prodChartRingIso X A).toRingHom :=
      (prodChartRingIso X A).bijective
    have himg : (prodChartRingIso X A).toRingHom '' G = S0 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := (prodChartRingIso X A).surjective y
        exact ⟨x, hy, rfl⟩
    have hmap : Ideal.map (prodChartRingIso X A).toRingHom (Ideal.span G) = chartJ X Z A := by
      rw [Ideal.map_span, himg]
      change Ideal.span (insert (chartSU X A)
        ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) '' ↑(chartZA X Z A))) =
        chartJ X Z A
      rw [chartJ_def, chartSU_def, chartZA_def]
    calc Ideal.span G
        = (Ideal.map (prodChartRingIso X A).toRingHom (Ideal.span G)).comap
            (prodChartRingIso X A).toRingHom :=
          (Ideal.comap_map_of_bijective (prodChartRingIso X A).toRingHom hf).symm
      _ = (chartJ X Z A).comap (prodChartRingIso X A).toRingHom := by rw [hmap]
      _ = (Ideal.map (prodChartRingIso X A).toRingHom
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)).comap
            (prodChartRingIso X A).toRingHom := by rw [masterCentre_ideal_map X Z A]
      _ = (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ :=
          Ideal.comap_map_of_bijective (prodChartRingIso X A).toRingHom hf
  have hchart : ∃ gam : G,
      fP.left p ∈
        (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩
          ⟨gam.1, hG ▸ Ideal.subset_span gam.2⟩).opensRange := by
    refine blowUpOf_exists_mem_opensRange_chart_of_span_eq (Cn[X,Z])
      (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ G hG ?_
    change blowUpOf.π (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      (fP.left p) ∈ UA[X,A]
    show (fP.left ≫ (Cn[X,Z]).blowUpπ) p ∈ UA[X,A]
    exact hUA
  obtain ⟨gamG, hgamUA⟩ := hchart
  let gamUA : Γ((X ⊗ PL).left, UA[X,A]) := gamG.1
  have hgamUA_memG : gamUA ∈ G := gamG.2
  have hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ :=
    hG ▸ Ideal.subset_span hgamUA_memG
  let gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0) := prodChartRingIso X A gamUA
  have hgam_mem : gam ∈ chartJ X Z A := by
    change prodChartRingIso X A gamUA ∈ chartJ X Z A
    rw [← masterCentre_ideal_map X Z A]
    exact Ideal.mem_map_of_mem _ hγ
  have hgamS : gam ∈ S0 := hgamUA_memG
  have hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam := by
    rcases hgamS with hs | ⟨a, ha, haeq⟩
    · rw [hs]
      exact Or.inr (chartNuU_sU X A)
    · rw [← haeq, chartNuU_tmul_one X A a]
      exact Or.inl rfl
  obtain ⟨e, he⟩ :=
    affineBlowUpAlgebra_ringEquivOfRingEquiv (prodChartRingIso X A)
      (masterCentre_ideal_map X Z A) hγ
  have hγ' : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ := hγ
  -- The chart `blowUpOf.chart ... gamUA` is an open immersion; lift `fP.left` on an affine
  -- neighbourhood of `p`.
  -- `P'` is an affine open of `P` inside `fP.left ⁻¹ᵁ chart.opensRange` containing `p`.
  have hrange : fP.left p ∈ (blowUpOf.chart (Cn[X,Z])
      (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩).opensRange := hgamUA
  -- the preimage `V` is an open of `P.left` containing `p`
  set V : P.left.Opens :=
    fP.left ⁻¹ᵁ (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩).opensRange with hVdef
  have hpV : p ∈ V := hrange
  obtain ⟨P'op, hP'b, hP'mem, hP'V⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens P.left)) hpV
  -- `P'op ∈ P.left.affineOpens`; convert to an affine open
  set P' : P.left.affineOpens := ⟨P'op, hP'b⟩ with hP'def
  have hP'aff : IsAffineOpen P'.1 := P'.2
  -- lift `fP.left` restricted to `P'` through the open immersion `chart`
  set chart := blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
    ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ with hchartdef
  have hP'range : Set.range (P'.1.ι ≫ fP.left) ⊆ Set.range chart := by
    rintro _ ⟨y, hy⟩
    -- `P'.1.ι y ∈ V`, so `fP (P'.1.ι y)` lies in `chart.opensRange`
    have hymem : P'.1.ι y ∈ V := hP'V y.property
    rw [← hy]
    -- `hymem : fP.left (P'.1.ι y) ∈ chart.opensRange`
    exact Scheme.Hom.mem_opensRange.mp hymem
  set l : P'.1.toScheme ⟶ Spec (CommRingCat.of (affineBlowUpAlgebra
      ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA)) :=
    IsOpenImmersion.lift chart (P'.1.ι ≫ fP.left) hP'range with hldef
  have hlfac : l ≫ chart = P'.1.ι ≫ fP.left := IsOpenImmersion.lift_fac _ _ _
  -- the ring hom `ψ' : R_UA →+* Γ(P, P')` with `P'.2.isoSpec.hom ≫ Spec.map ψ' = l`
  set ψ' : affineBlowUpAlgebra ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA →+*
      Γ(P.left, P'.1) :=
    (Spec.preimage (hP'aff.isoSpec.inv ≫ l)).hom with hψ'def
  have hψ'spec : Spec.map (CommRingCat.ofHom ψ') = hP'aff.isoSpec.inv ≫ l :=
    Spec.map_preimage (hP'aff.isoSpec.inv ≫ l)
  have hψ'fac : hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') = l := by
    rw [hψ'spec, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  -- `psi := ψ' ∘ e.symm : affineBlowUpAlgebra (chartJ X Z A) gam →+* Γ(P, P')`
  set psi : affineBlowUpAlgebra (chartJ X Z A) (prodChartRingIso X A gamUA) →+* Γ(P.left, P'.1) :=
    RingHom.comp ψ' e.symm.toRingHom with hpsidef
  have hspec_psi : Spec.map (CommRingCat.ofHom psi) =
      Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) := by
    rw [← Spec.map_comp]
    rfl
  have hfactor : P'.1.ι ≫ fP.left =
      hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom psi) ≫
        chartW X Z A gamUA hγ' (prodChartRingIso X A gamUA) e := by
    have hcancel : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) =
          𝟙 (Spec (CommRingCat.of (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) := by
      rw [← Spec.map_comp]
      have hid : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom =
          𝟙 (CommRingCat.of (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA)) := by
        apply CommRingCat.hom_ext
        ext x
        simp
      rw [hid]
      exact Spec.map_id _
    have hpsi_split : Spec.map (CommRingCat.ofHom psi) =
        Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) := by
      rw [← Spec.map_comp]
      rfl
    have hchart : chartW X Z A gamUA hγ' (prodChartRingIso X A gamUA) e =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chart := by
      rw [chartW_def]
    rw [hchart, hpsi_split]
    -- current goal: `P'.1.ι ≫ fP.left = hP'aff.isoSpec.hom ≫ (Spec.map ψ' ≫ Spec.map e.symm) ≫ Spec.map e ≫ chart`
    have h1 : hP'aff.isoSpec.hom ≫ (Spec.map (CommRingCat.ofHom ψ') ≫
          Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chart
        = hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') ≫ chart := by
      rw [show hP'aff.isoSpec.hom ≫ (Spec.map (CommRingCat.ofHom ψ') ≫
          Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ chart
          = hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') ≫
            (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
              Spec.map (CommRingCat.ofHom e.toRingHom)) ≫ chart from by simp only [Category.assoc]]
      rw [hcancel]
      simp only [Category.id_comp]
    have hgoal : P'.1.ι ≫ fP.left =
        hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') ≫ chart :=
      ((congrArg (fun m => m ≫ chart) hψ'fac).trans hlfac).symm
    exact hgoal.trans h1.symm
  -- `psi` is invariant under the `t = -1` twist of the chart ring
  have hpsi_inv : psi.comp (chartNuLift X Z A gam hgam_mem hgam) = psi :=
    chartPsiInvariant X Z act hequiv A gamUA hγ' gam rfl hgam_mem hgam e he
      P P' hP'aff fP hfP psi hfactor
  -- the chart ideal of the relevant component dies under `psi`
  have h2 : IsUnit (2 : Γ(P.left, P'.1)) := isUnit_two_sections P P'.1
  have hchartKill :=
    chartPsiKillsOfCCOrSP X Z A cc hccker sp hspφ gam gamUA hγ rfl e he h2 psi
      hgam_mem hgam hpsi_inv
  -- closed immersion of the three fixed components into the blowup
  let COver : Over S := (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]
  let Cmap : COver ⟶ Bl[X ⊗ PL, Cn[X,Z]] := coprod.desc (coprod.desc inf sp) cc
  have hCI : IsClosedImmersion Cmap.left :=
    mcIsClosedImmersion X Z cc hccφ hccker inf hinfφ sp hspφ
  have hker_cc : Cmap.left.ker ≤ cc.left.ker := by
    have hcomp : (coprod.inr : Zov[X,Z] ⟶ COver) ≫ Cmap = cc := by
      dsimp [Cmap]
      rw [coprod.inr_desc]
    have h := Scheme.Hom.le_ker_comp (coprod.inr : Zov[X,Z] ⟶ COver).left Cmap.left
    simpa [← Over.comp_left, hcomp] using h
  have hker_sp : Cmap.left.ker ≤ sp.left.ker := by
    let inB : Bl[X,Z] ⟶ COver :=
      (coprod.inr : Bl[X,Z] ⟶ X ⨿ Bl[X,Z]) ≫
        (coprod.inl : X ⨿ Bl[X,Z] ⟶ COver)
    have hcomp : inB ≫ Cmap = sp := by
      dsimp [inB, Cmap]
      rw [Category.assoc, coprod.inl_desc, coprod.inr_desc]
    have h := Scheme.Hom.le_ker_comp inB.left Cmap.left
    simpa [← Over.comp_left, hcomp] using h
  have hfactor' : P'.1.ι ≫ fP.left =
      hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') ≫ chart := by
    rw [← hlfac,
      show l = hP'aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ') from hψ'fac.symm,
      Category.assoc]
  obtain ⟨l0, hl0⟩ :=
    exists_lift_of_chartKill X Z cc sp Cmap.left hCI hker_cc hker_sp A gamUA hγ gam
      e psi hchartKill hgamS ψ' (fun x => by
        change ψ' (e.symm (e.toRingHom x)) = ψ' x
        have hxapply : e.symm (e.toRingHom x) = x := by
          simpa using e.symm_apply_apply x
        rw [hxapply])
  -- assemble the answer: `U = P'.1.toScheme`, `u = P'.1.ι`, `g` from the closed immersion
  refine ⟨P'.1.toScheme, P'.1.ι, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨⟨p, hP'mem⟩, rfl⟩
  · exact hP'aff.isoSpec.hom ≫ l0
  · -- the factorization equation for `g`
    change P'.1.ι ≫ fP.left = (hP'aff.isoSpec.hom ≫ l0) ≫ Cmap.left
    exact hfactor'.trans (by
      simp only [Category.assoc, hl0]
      rfl)

end HodgeAtoms
