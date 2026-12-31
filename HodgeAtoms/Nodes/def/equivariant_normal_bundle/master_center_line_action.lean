module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Hironaka.Scheme.Smooth.StandardChart
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleTwoIsoAffineChart
import Mathlib.AlgebraicGeometry.Pullbacks
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexRestrictDiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.action_minus_one_line_chart

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
set_option hygiene false in
local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{0} ℤ)) (fun i => isHomogeneous_X _ i)
  (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{0} ℤ))).openCover
local notation "q" => (pullback.snd (T).hom (PL).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
local notation "𝒱" => (𝒰).pullback₁ q

/-- The global torus-character section pulled back to the product of the torus with the
projective line, restricted to an open subset. -/
local notation "u_PL" => (fun (O : (T ⊗ PL).left.Opens) (k : ℤ) =>
  ((T ⊗ PL).left).presheaf.map O.leTop.op
    ((fst T PL).left.appTop.hom
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
          (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) k)) 1))))

/-- On the standard chart `D0` of `ℙ¹`, the full scaling morphism restricts to multiplication
of the chart coordinate `s` by the weight-`1` torus character. -/
theorem projectiveLineScalingMorphism_appLE_plChartS0
    (hpreD0 : (snd T PL).left ⁻¹ᵁ D0 ≤
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ⁻¹ᵁ D0) :
    ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left.appLE
        D0 ((snd T PL).left ⁻¹ᵁ D0) hpreD0).hom plChartS0 =
      u_PL ((snd T PL).left ⁻¹ᵁ D0) 1 *
        ((snd T PL).left.appLE D0 ((snd T PL).left ⁻¹ᵁ D0) le_rfl).hom plChartS0 := by
  let O : (T ⊗ PL).left.Opens := (snd T PL).left ⁻¹ᵁ D0
  let e0 : (𝒱).X (0 : Fin 2) ⟶ (T ⊗ PL).left := (𝒱).f (0 : Fin 2)
  have h0range : ((𝒰).f (0 : Fin 2)).opensRange =
      Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
    change (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one).opensRange = _
    exact Proj.opensRange_awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one
  have hrange : Set.range e0 =
      ((q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) :
        (T ⊗ PL).left.Opens) : Set (T ⊗ PL).left) := by
    calc
      Set.range e0 = Set.range (pullback.fst q ((𝒰).f (0 : Fin 2))) := rfl
      _ = ((q ⁻¹ᵁ ((𝒰).f (0 : Fin 2)).opensRange :
            (T ⊗ PL).left.Opens) : Set (T ⊗ PL).left) :=
          IsOpenImmersion.range_pullbackFst (f := ((𝒰).f (0 : Fin 2))) q
      _ = ((q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) :
            (T ⊗ PL).left.Opens) : Set (T ⊗ PL).left) := by rw [h0range]
  have hO : e0.opensRange = O := by
    apply TopologicalSpace.Opens.ext
    ext y
    change y ∈ Set.range e0 ↔ (snd T PL).left y ∈ D0
    rw [hrange]
    rfl
  have hpreO : e0 ⁻¹ᵁ O = ⊤ := by
    rw [← hO]
    exact Scheme.Hom.preimage_opensRange e0
  have htop : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ e0 ⁻¹ᵁ O := hpreO.ge
  let ψ : Γ((T ⊗ PL).left, O) ⟶ Γ((𝒱).X (0 : Fin 2), ⊤) :=
    e0.appLE O ⊤ htop
  have hInj : Function.Injective ψ.hom := by
    have hIso : IsIso ψ :=
      Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq e0
        (by rw [Scheme.Hom.image_top_eq_opensRange, hO]) htop
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso ψ).1
  have happly_top : ∀ y : Γ((T ⊗ PL).left, ⊤),
      ψ.hom (((T ⊗ PL).left).presheaf.map O.leTop.op y) = e0.appTop.hom y := by
    intro y
    have hmap_eq : (((T ⊗ PL).left).presheaf.map O.leTop.op ≫ ψ) = e0.appTop := by
      dsimp only [ψ]
      rw [Scheme.Hom.map_appLE (f := e0) (e := htop) (i := O.leTop.op)]
      exact Stacks.Smooth.appLE_top_top e0
    calc
      ψ.hom (((T ⊗ PL).left).presheaf.map O.leTop.op y)
          = (((T ⊗ PL).left).presheaf.map O.leTop.op ≫ ψ).hom y := rfl
      _ = e0.appTop.hom y := by rw [hmap_eq]
  have hchart0_subset :
      Set.range (e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ⊆
          Set.range (D0).ι := by
    intro z hz
    obtain ⟨y, rfl⟩ := hz
    rw [Scheme.Opens.range_ι]
    have hchart_mem : scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) y ∈
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
      let z1 : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
          (MvPolynomial.X (0 : Fin 2)))) :=
        (Spec.map (CommRingCat.ofHom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2))))
          (((𝒱).X (0 : Fin 2)).toSpecΓ y)
      have hz1 : z1 ∈ (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
          (MvPolynomial.X (0 : Fin 2))))).Opens) := trivial
      have hmem := Proj.top_le_awayι_preimage_basicOpen
        (plChartX0_mem : MvPolynomial.X (0 : Fin 2) ∈ 𝒜 1) Nat.zero_lt_one hz1
      change (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one) z1 ∈
          Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) at hmem
      exact hmem
    have hchart := congrArg (fun f : (𝒱).X (0 : Fin 2) ⟶ Proj 𝒜 => f y)
      (projectiveLineScaling_on_chart (k := ℂ) (index := Fin 1) (0 : Fin 2))
    have hπ : π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
        (e0 y)) =
        scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) y := by
      have hcomp :
          π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
              (e0 y)) =
            (e0 ≫
              ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂)) y := by
        exact ((Scheme.Hom.comp_apply
          (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left π₂
          (e0 y)).symm).trans
          (Scheme.Hom.comp_apply e0
            ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂) y).symm
      rw [hcomp]
      exact hchart
    change π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
      (e0 y)) ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    rw [hπ]
    exact hchart_mem
  let k : (𝒱).X (0 : Fin 2) ⟶ (D0).toScheme :=
    IsOpenImmersion.lift (D0).ι
      (e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left)
      hchart0_subset
  have hk : k ≫ (D0).ι =
      e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left :=
    IsOpenImmersion.lift_fac _ _ _
  let eD : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ (D0 : (PL).left.Opens) := by
    have h1 := (Scheme.Hom.preimage_image_eq (D0).ι ⊤).ge
    rwa [plChartImageTop] at h1
  let yA : Γ(Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2)))), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2))))).inv.hom plChartTA
  have hnat_include :
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
        (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom yA =
      (Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA) := by
    dsimp only [yA]
    rw [specMap_appTop_ΓSpecIso_inv_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))) plChartTA) = _
    rw [Algebra.TensorProduct.includeRight_apply]
  have hUf : ((𝒰).f (0 : Fin 2)) = Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one := rfl
  have hkiso : k ≫ plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
        (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom) =
      ((𝒱).X (0 : Fin 2)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2))) := by
    rw [plChartD0Iso_comp_includeRight]
    apply (cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one)).mp
    calc
      (k ≫ ((π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).hom)) ≫
          Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one
          = k ≫ ((π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
              ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
                plChartX0_mem Nat.zero_lt_one).hom ≫
                Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
                  plChartX0_mem Nat.zero_lt_one)) := by
              simp only [Category.assoc]
      _ = k ≫ ((π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
              (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι) := by
              rw [basicOpenIsoSpec_hom_away]
      _ = k ≫ ((D0).ι ≫ π₂) := by
              rw [morphismRestrict_ι π₂ (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)))]
      _ = (k ≫ (D0).ι) ≫ π₂ := by rw [Category.assoc]
      _ = ((e0 ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ≫ π₂) := by
              rw [hk]
      _ = e0 ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂ := by
              rw [Category.assoc]
      _ = scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) :=
              projectiveLineScaling_on_chart (k := ℂ) (index := Fin 1) (0 : Fin 2)
      _ = (((𝒱).X (0 : Fin 2)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2)))) ≫
            Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
              plChartX0_mem Nat.zero_lt_one := by
              rw [(scalingActionChartData (k := ℂ) (index := Fin 1) (0 : Fin 2)).1,
                hUf, Category.assoc]
  have hright_simp :
      ((((𝒱).X (0 : Fin 2)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2)))).appTop.hom yA) =
      scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA := by
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hnat :
        (Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2)))).appTop.hom yA =
        (Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤))).inv.hom
          (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA) := by
      dsimp only [yA]
      rw [specMap_appTop_ΓSpecIso_inv_apply]
      simp only [CommRingCat.hom_ofHom]
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤)))))
      (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA)
    calc
      ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom
          ((Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2)))).appTop.hom yA)
          = ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤))).inv.hom
                (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA)) :=
            congrArg (fun z => ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop.hom z) hnat
      _ = (Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤))).hom.hom
              ((Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤))).inv.hom
                (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA)) := by
            rw [show ((𝒱).X (0 : Fin 2)).toSpecΓ.appTop =
              (Scheme.ΓSpecIso (CommRingCat.of Γ(((𝒱).X (0 : Fin 2)), ⊤))).hom from
                Scheme.toSpecΓ_appTop ((𝒱).X (0 : Fin 2))]
            rfl
      _ = scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA := by
            simp
  have hleft_simp :
      ((k ≫ plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom yA) =
      k.appTop.hom (plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA))) := by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact congrArg (fun z => k.appTop.hom (plChartD0Iso.hom.appTop.hom z)) hnat_include
  have hk_coord :
      k.appTop.hom (prodChartRestrictD0.hom.hom plChartS0) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA := by
    rw [prodChartRestrictD0_plChartS0]
    have hEval := congrArg (fun f => f.appTop.hom yA) hkiso
    rw [hleft_simp, hright_simp] at hEval
    exact hEval
  let aTerm : Γ((𝒱).X (0 : Fin 2), ⊤) :=
    (((𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) 1)) 1)))
  let tTerm : Γ((𝒱).X (0 : Fin 2), ⊤) :=
    (((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        plChartTA))
  have hψu : ψ.hom (u_PL O 1) = aTerm := by
    have heqtop : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
        (eqToHom h).appTop.hom x = h.symm ▸ x := by
      intro A B h x
      subst h
      rfl
    have h0 : ψ.hom (u_PL O 1) =
        e0.appTop.hom ((fst T PL).left.appTop.hom
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
              (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1))) := by
      exact happly_top _
    have hcast : ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
          (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) 1)) 1)) =
        (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
            (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) :=
      (heqtop _ _).symm
    have h1 : e0.appTop.hom ((fst T PL).left.appTop.hom
        ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
            (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)))) =
        ((e0 ≫ (fst T PL).left) ≫ eqToHom
          (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
            (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      rfl
    have h2 : e0 ≫ (fst T PL).left =
        e0 ≫ pullback.fst (T : Over S).hom (PL : Over S).hom := by
      rw [Over.fst_left]
    calc
      ψ.hom (u_PL O 1) = e0.appTop.hom ((fst T PL).left.appTop.hom
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
              (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1))) := h0
      _ = aTerm := by
            rw [hcast, h1, h2]
            simp only [aTerm, e0]
            rw [Category.assoc]
  have hψs : ψ.hom
      ((((snd T PL).left).appLE D0 O le_rfl).hom plChartS0) = tTerm := by
    have hcomp1 :
        ((snd T PL).left.appLE D0 O le_rfl ≫ e0.appLE O ⊤ htop) =
        (e0 ≫ (snd T PL).left).appLE D0 ⊤ _ :=
      Scheme.Hom.appLE_comp_appLE e0 (snd T PL).left D0 O ⊤ le_rfl htop
    have h1 := congrArg (fun φ : Γ((PL).left, D0) ⟶ Γ((𝒱).X (0 : Fin 2), ⊤) =>
      φ.hom plChartS0) hcomp1
    have hrange_l : Set.range (e0 ≫ (snd T PL).left) ⊆ Set.range (D0).ι := by
      intro y hy
      obtain ⟨x, rfl⟩ := hy
      have hxmem : e0 x ∈ O := by
        rw [← hO]
        exact Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hxmem
    let l : (𝒱).X (0 : Fin 2) ⟶ (D0).toScheme :=
      IsOpenImmersion.lift (D0).ι (e0 ≫ (snd T PL).left) hrange_l
    have hl : l ≫ (D0).ι = e0 ≫ (snd T PL).left :=
      IsOpenImmersion.lift_fac _ _ _
    have e_e0 : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ (e0 ≫ (snd T PL).left) ⁻¹ᵁ D0 := by
      intro x _
      change (snd T PL).left (e0 x) ∈ D0
      have hxmem : e0 x ∈ O := by
        rw [← hO]
        exact Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩
      exact hxmem
    have e_l : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ (l ≫ (D0).ι) ⁻¹ᵁ D0 := by
      intro x _
      change (D0).ι (l x) ∈ D0
      have hmem : (D0).ι (l x) ∈ Set.range (D0).ι := ⟨l x, rfl⟩
      rwa [Scheme.Opens.range_ι] at hmem
    have hnat_include2 :
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
          (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom yA =
        (Scheme.ΓSpecIso (CommRingCat.of
          (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
          (1 ⊗ₜ[ℤ] plChartTA) := hnat_include
    have hl_include :
        (l ≫ plChartD0Iso.hom) ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
            (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom) =
        (𝒰).pullbackHom q (0 : Fin 2) := by
      apply (cancel_mono ((𝒰).f (0 : Fin 2))).mp
      calc
        ((l ≫ plChartD0Iso.hom) ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)) ≫
            (𝒰).f (0 : Fin 2)
            = l ≫ ((plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)) ≫
                (𝒰).f (0 : Fin 2)) := by simp only [Category.assoc]
        _ = l ≫ ((plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)) ≫
                Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
                  plChartX0_mem Nat.zero_lt_one) := by rw [hUf]
        _ = l ≫ ((π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
              ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
                plChartX0_mem Nat.zero_lt_one).hom ≫
                Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
                  plChartX0_mem Nat.zero_lt_one)) := by
              rw [plChartD0Iso_comp_includeRight]
              simp only [Category.assoc]
        _ = l ≫ ((π₂ ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))) ≫
              (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι) := by
              rw [basicOpenIsoSpec_hom_away]
        _ = l ≫ ((D0).ι ≫ π₂) := by
              rw [morphismRestrict_ι π₂ (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)))]
        _ = (l ≫ (D0).ι) ≫ π₂ := by simp only [Category.assoc]
        _ = (e0 ≫ (snd T PL).left) ≫ π₂ := by rw [hl]
        _ = e0 ≫ q := by simp only [Category.assoc]; rfl
        _ = (𝒰).pullbackHom q (0 : Fin 2) ≫ (𝒰).f (0 : Fin 2) :=
              (Scheme.Cover.pullbackHom_map (𝒰) q (0 : Fin 2)).symm
    have hstep :
        (l ≫ plChartD0Iso.hom).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              (1 ⊗ₜ[ℤ] plChartTA)) =
          ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              plChartTA) := by
      calc
        (l ≫ plChartD0Iso.hom).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              (1 ⊗ₜ[ℤ] plChartTA))
            = (l ≫ plChartD0Iso.hom).appTop.hom
                ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom yA) := by
                rw [hnat_include2]
        _ = ((l ≫ plChartD0Iso.hom) ≫ Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom yA := by
                rw [Scheme.Hom.comp_appTop]
                rfl
        _ = ((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom yA := by
                rw [hl_include]
                rfl
    calc
      ψ.hom ((((snd T PL).left).appLE D0 O le_rfl).hom plChartS0)
          = ((((snd T PL).left).appLE D0 O le_rfl ≫ ψ).hom plChartS0) := by
              simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply]
      _ = ((e0 ≫ (snd T PL).left).appLE D0 ⊤ _).hom plChartS0 := by
              simpa only [ψ] using h1
      _ = ((l ≫ (D0).ι).appLE D0 ⊤ e_l).hom plChartS0 := by
            rw [appLE_congr_mor hl.symm D0 ⊤ e_e0 e_l]
            rfl
      _ = l.appTop.hom (((D0).ι).appLE D0 ⊤ eD plChartS0) := by
            rw [← Scheme.Hom.appLE_comp_appLE l (D0).ι D0 ⊤ ⊤ eD le_top]
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, Stacks.Smooth.appLE_top_top l]
      _ = l.appTop.hom (prodChartRestrictD0.hom.hom plChartS0) := by
            rw [appLE_D0_eq_prodChartRestrictD0 eD]
            rfl
      _ = (l ≫ plChartD0Iso.hom).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              (1 ⊗ₜ[ℤ] plChartTA)) := by
            rw [prodChartRestrictD0_plChartS0]
            simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      _ = tTerm := by
            simpa only [tTerm] using hstep
  have hψA :
      ψ.hom (((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left.appLE
        D0 O hpreD0).hom plChartS0) = aTerm * tTerm := by
    have hcompA :
        ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left.appLE D0 O hpreD0 ≫
          e0.appLE O ⊤ htop) =
        (e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left).appLE D0 ⊤ _ :=
      Scheme.Hom.appLE_comp_appLE e0
        (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left D0 O ⊤ hpreD0 htop
    have h1 := congrArg (fun φ : Γ((PL).left, D0) ⟶ Γ((𝒱).X (0 : Fin 2), ⊤) =>
      φ.hom plChartS0) hcompA
    have e_scale : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤
        (e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ⁻¹ᵁ D0 := by
      intro x _
      change (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left (e0 x) ∈ D0
      exact hpreD0 (by
        change e0 x ∈ O
        rw [← hO]
        exact Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩)
    have e_k : (⊤ : ((𝒱).X (0 : Fin 2)).Opens) ≤ (k ≫ (D0).ι) ⁻¹ᵁ D0 := by
      intro x _
      change (D0).ι (k x) ∈ D0
      have hmem : (D0).ι (k x) ∈ Set.range (D0).ι := ⟨k x, rfl⟩
      rwa [Scheme.Opens.range_ι] at hmem
    calc
      ψ.hom (((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left.appLE
          D0 O hpreD0).hom plChartS0)
          = ((((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left.appLE
              D0 O hpreD0) ≫ ψ).hom plChartS0) := by
              simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply]
      _ = ((e0 ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left).appLE
              D0 ⊤ e_scale).hom plChartS0 := by
              simpa only [ψ] using h1
      _ = ((k ≫ (D0).ι).appLE D0 ⊤ e_k).hom plChartS0 := by
            rw [appLE_congr_mor hk.symm D0 ⊤ e_scale e_k]
            rfl
      _ = k.appTop.hom (((D0).ι).appLE D0 ⊤ eD plChartS0) := by
            rw [← Scheme.Hom.appLE_comp_appLE k (D0).ι D0 ⊤ ⊤ eD le_top]
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, Stacks.Smooth.appLE_top_top k]
      _ = k.appTop.hom (prodChartRestrictD0.hom.hom plChartS0) := by
            rw [appLE_D0_eq_prodChartRestrictD0 eD]
            rfl
      _ = scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA :=
            hk_coord
      _ = aTerm * tTerm := by
            simpa only [aTerm, tTerm] using scalingActionChartRingMap_zero_TA
  apply hInj
  rw [hψA, map_mul, hψu, hψs]

end HodgeAtoms
