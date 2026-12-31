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
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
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

/-- The specialized action at `-1` is the translation by the point `-1`. -/
theorem actMinusOne_eq_translation_left (act : ModObj T PL) :
    (actMinusOne PL act).left =
      (letI : ModObj T PL := act
       (TauCeti.translation PL torusPointNegOne).hom.left) := by
  exact congrArg (fun f : PL ⟶ PL => f.left)
    (actMinusOne_eq_translation PL act)

/-- On global sections, `Spec.map` of a ring hom acts on the inverse
`ΓSpecIso` as the ring hom itself. -/
theorem specMap_appTop_ΓSpecIso_inv_apply {R B : CommRingCat} (φ : R ⟶ B) (x : R) :
    (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x) =
      (Scheme.ΓSpecIso B).inv.hom (φ.hom x) := by
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Iso.inv_hom_id (Scheme.ΓSpecIso R))) x
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] at h
  rw [AlgebraicGeometry.Spec.map_appTop]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [h]

/-- Equal morphisms of schemes induce the same map on sections over an open. -/
theorem appLE_congr_mor {X Y : Scheme} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V e' := by
  subst hfg
  rfl

/-- The transition from the standard chart to the projective line, followed
by the chart inclusion, is the standard chart open. -/
theorem basicOpenIsoSpec_hom_away :
    (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one).hom ≫
      Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one =
    (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι := by
  calc
    (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one).hom ≫
        Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
          plChartX0_mem Nat.zero_lt_one
        = (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).hom ≫
            ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
              plChartX0_mem Nat.zero_lt_one).inv ≫
              (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι) := by
              rw [Proj.basicOpenIsoSpec_inv_ι]
    _ = ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).hom ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (0 : Fin 2))
            plChartX0_mem Nat.zero_lt_one).inv) ≫
            (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι :=
              Category.assoc _ _ _
    _ = (Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))).ι := by
              rw [Iso.hom_inv_id, Category.id_comp]

/-- The action at `-1` sends the standard chart `D0` into itself. -/
theorem prodActionMinusOneD0_range :
    Set.range ((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left) ⊆
      Set.range (D0).ι := by
  letI : ModObj T PL := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  intro y hy
  obtain ⟨y, rfl⟩ := hy
  let m : PL ⟶ T := toUnit PL ≫ torusPointNegOne
  let pair : PL ⟶ T ⊗ PL := CartesianMonoidalCategory.lift m (𝟙 PL)
  have htr :
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        pair.left ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left := by
    have htr_act : (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        (TauCeti.translation PL torusPointNegOne).hom.left := by
      simpa using congrArg (fun f : PL ⟶ PL => f.left)
        (actMinusOne_eq_translation PL
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))
    have hsmul : (TauCeti.translation PL torusPointNegOne).hom =
        pair ≫ projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
      have htrcomp := TauCeti.comp_translation_hom (X := PL) (𝟙 PL) torusPointNegOne
      rw [Category.id_comp] at htrcomp
      rw [htrcomp, CategoryTheory.Hom.smul_def]
      change CartesianMonoidalCategory.lift (toUnit PL ≫ torusPointNegOne) (𝟙 PL) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul = _
      rw [projectiveLineChartAction_smul]
    rw [htr_act]
    exact congrArg (fun f : PL ⟶ PL => f.left) hsmul
  have hpair_snd : pair.left ≫ pullback.snd (T : Over S).hom (PL : Over S).hom =
      𝟙 (PL).left := by
    have h := congrArg (fun f : PL ⟶ PL => f.left)
      (CartesianMonoidalCategory.lift_snd m (𝟙 PL))
    simpa [pair, CategoryTheory.Over.snd_left] using h
  have hpair_fst : pair.left ≫ pullback.fst (T : Over S).hom (PL : Over S).hom =
      m.left := by
    have h := congrArg (fun f : PL ⟶ T => f.left)
      (CartesianMonoidalCategory.lift_fst m (𝟙 PL))
    simpa [pair, CategoryTheory.Over.fst_left] using h
  set x : (PL).left := (D0).ι y with hxdef
  have hxD0 : x ∈ (D0 : (PL).left.Opens) := by
    have hmem : x ∈ Set.range (D0).ι := ⟨y, rfl⟩
    rwa [Scheme.Opens.range_ι] at hmem
  have hxbasic : π₂ x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := hxD0
  set u : (T ⊗ PL : Over S).left := pair.left x with hudef
  have hu_snd : (pullback.snd (T : Over S).hom (PL : Over S).hom) u = x := by
    have h := congrArg (fun f : (PL).left ⟶ (PL).left => f x) hpair_snd
    simpa [u] using h
  have hq_u : q u = π₂ x := by
    change π₂ ((pullback.snd (T : Over S).hom (PL : Over S).hom) u) = π₂ x
    rw [hu_snd]
  have hu_range : u ∈ Set.range ((𝒱).f (0 : Fin 2)) := by
    have h0range : ((𝒰).f (0 : Fin 2)).opensRange =
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
      change (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one).opensRange = _
      exact Proj.opensRange_awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one
    have hrange : Set.range ((𝒱).f (0 : Fin 2)) =
        q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
      calc
        Set.range ((𝒱).f (0 : Fin 2)) =
            Set.range (pullback.fst q ((𝒰).f (0 : Fin 2))) := rfl
        _ = q ⁻¹ᵁ ((𝒰).f (0 : Fin 2)).opensRange :=
            IsOpenImmersion.range_pullbackFst (f := ((𝒰).f (0 : Fin 2))) q
        _ = q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by rw [h0range]
    rw [hrange]
    show q u ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    rw [hq_u]
    exact hxbasic
  obtain ⟨y0, hy0⟩ := hu_range
  have hchart0_mem : scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) y0 ∈
      Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
    let z : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
        (MvPolynomial.X (0 : Fin 2)))) :=
      (Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2))))
        (((𝒱).X (0 : Fin 2)).toSpecΓ y0)
    have hz : z ∈ (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜
        (MvPolynomial.X (0 : Fin 2))))).Opens) := trivial
    have hmem := Proj.top_le_awayι_preimage_basicOpen
      (plChartX0_mem : MvPolynomial.X (0 : Fin 2) ∈ 𝒜 1) Nat.zero_lt_one hz
    change (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one) z ∈
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) at hmem
    exact hmem
  have hπ : π₂ ((actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left x) =
      scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) y0 := by
    rw [htr]
    change π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
      (pair.left x)) = _
    rw [show pair.left x = u from rfl, show u = (𝒱).f (0 : Fin 2) y0 from hy0.symm]
    have hchart := congrArg (fun f : (𝒱).X (0 : Fin 2) ⟶ Proj 𝒜 => f y0)
      (projectiveLineScaling_on_chart (k := ℂ) (index := Fin 1) (0 : Fin 2))
    have hcomp :
        π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
            ((𝒱).f (0 : Fin 2) y0)) =
          ((𝒱).f (0 : Fin 2) ≫
            ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂)) y0 := by
      exact ((Scheme.Hom.comp_apply
        (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left π₂
        ((𝒱).f (0 : Fin 2) y0)).symm).trans
        (Scheme.Hom.comp_apply ((𝒱).f (0 : Fin 2))
          ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂) y0).symm
    rw [hcomp]
    simpa only [Category.assoc] using hchart
  have hmemD0 : (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left x ∈
      (D0 : (PL).left.Opens) := by
    change π₂ ((actMinusOne PL
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left x) ∈
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    rw [hπ]
    exact hchart0_mem
  rw [Scheme.Opens.range_ι]
  change (actMinusOne PL
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ((D0).ι y) ∈
      (D0 : (PL).left.Opens)
  exact hmemD0

/-- Restricting the standard coordinate `s` from `D0` to the chart scheme is
the chart-ring element `1 ⊗ s`. -/
theorem prodChartRestrictD0_plChartS0 :
    prodChartRestrictD0.hom.hom plChartS0 =
      plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA)) := by
  rw [plChartS0_eq_plChartPsi, prodChartRestrictD0_hom_eq]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact plChartRestrictPsi_apply (1 ⊗ₜ[ℤ] plChartTA)

/-- The coordinate ring map on the standard chart sends the chart coordinate
to the torus character times the chart coordinate. -/
theorem scalingActionChartRingMap_zero_TA :
    scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA =
      (((𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (Finsupp.single (default : Fin 1) 1)) 1))) *
      (((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
          plChartTA)) := by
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
  change scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA =
    aTerm * tTerm
  have hdata := (scalingActionChartData (k := ℂ) (index := Fin 1) (0 : Fin 2)).2
  have hTA := hdata 1 (MvPolynomial.X (1 : Fin 2))
    (by simpa using plChartX1_mem)
  rw [plChartTA_def, hTA]
  rw [MvPolynomial.eval₂Hom_X']
  have h00 : (0 : Fin 2) = 0 := rfl
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have hsub : (1 : Fin 2) - (0 : Fin 2) = 1 := by decide
  simp only [if_pos h00, if_neg h10, if_true, hsub]
  rw [← plChartTA_def]

/-- The action at `-1` negates the chart coordinate `s` on sections over `D0`. -/
theorem actMinusOne_left_appLE_plChartS0
    (hpre : (D0 : (PL).left.Opens) ≤
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ⁻¹ᵁ D0) :
    (((actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre).hom
        plChartS0 = -plChartS0 := by
  letI : ModObj T PL := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let m : PL ⟶ T := toUnit PL ≫ torusPointNegOne
  let pair : PL ⟶ T ⊗ PL := CartesianMonoidalCategory.lift m (𝟙 PL)
  have htr :
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        pair.left ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left := by
    have htr_act : (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        (TauCeti.translation PL torusPointNegOne).hom.left := by
      simpa using congrArg (fun f : PL ⟶ PL => f.left)
        (actMinusOne_eq_translation PL
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))
    have hsmul : (TauCeti.translation PL torusPointNegOne).hom =
        pair ≫ projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
      have htrcomp := TauCeti.comp_translation_hom (X := PL) (𝟙 PL) torusPointNegOne
      rw [Category.id_comp] at htrcomp
      rw [htrcomp, CategoryTheory.Hom.smul_def]
      change CartesianMonoidalCategory.lift (toUnit PL ≫ torusPointNegOne) (𝟙 PL) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul = _
      rw [projectiveLineChartAction_smul]
    rw [htr_act]
    exact congrArg (fun f : PL ⟶ PL => f.left) hsmul
  have hpair_snd : pair.left ≫ pullback.snd (T : Over S).hom (PL : Over S).hom =
      𝟙 (PL).left := by
    have h := congrArg (fun f : PL ⟶ PL => f.left)
      (CartesianMonoidalCategory.lift_snd m (𝟙 PL))
    simpa [pair, CategoryTheory.Over.snd_left] using h
  have hpair_fst : pair.left ≫ pullback.fst (T : Over S).hom (PL : Over S).hom =
      m.left := by
    have h := congrArg (fun f : PL ⟶ T => f.left)
      (CartesianMonoidalCategory.lift_fst m (𝟙 PL))
    simpa [pair, CategoryTheory.Over.fst_left] using h
  have hpair_q : pair.left ≫ q = π₂ := by
    change pair.left ≫ (pullback.snd (T : Over S).hom (PL : Over S).hom ≫ π₂) = π₂
    rw [← Category.assoc, hpair_snd, Category.id_comp]
  have hUf : ((𝒰).f (0 : Fin 2)) = Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
      plChartX0_mem Nat.zero_lt_one := rfl
  -- the lift of the source chart to the pulled-back chart `0`
  have hrange_j : Set.range ((D0).ι ≫ pair.left) ⊆ Set.range ((𝒱).f (0 : Fin 2)) := by
    intro z hz
    obtain ⟨y, rfl⟩ := hz
    have hxD0 : (D0).ι y ∈ (D0 : (PL).left.Opens) := by
      have hmem : (D0).ι y ∈ Set.range (D0).ι := ⟨y, rfl⟩
      rwa [Scheme.Opens.range_ι] at hmem
    have hxbasic : π₂ ((D0).ι y) ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := hxD0
    have h0range : ((𝒰).f (0 : Fin 2)).opensRange =
        Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
      change (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one).opensRange = _
      exact Proj.opensRange_awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
        plChartX0_mem Nat.zero_lt_one
    have hrange : Set.range ((𝒱).f (0 : Fin 2)) =
        q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by
      calc
        Set.range ((𝒱).f (0 : Fin 2)) =
            Set.range (pullback.fst q ((𝒰).f (0 : Fin 2))) := rfl
        _ = q ⁻¹ᵁ ((𝒰).f (0 : Fin 2)).opensRange :=
            IsOpenImmersion.range_pullbackFst (f := ((𝒰).f (0 : Fin 2))) q
        _ = q ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) := by rw [h0range]
    rw [hrange]
    show q (pair.left ((D0).ι y)) ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    change π₂ ((pullback.snd (T : Over S).hom (PL : Over S).hom)
      (pair.left ((D0).ι y))) ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    have hs := congrArg (fun f : (PL).left ⟶ (PL).left => f ((D0).ι y)) hpair_snd
    have hs' : (pullback.snd (T : Over S).hom (PL : Over S).hom)
        (pair.left ((D0).ι y)) = (D0).ι y := by
      simpa using hs
    rw [hs']
    exact hxbasic
  let j : (D0).toScheme ⟶ (𝒱).X (0 : Fin 2) :=
    IsOpenImmersion.lift ((𝒱).f (0 : Fin 2)) ((D0).ι ≫ pair.left) hrange_j
  have hj : j ≫ (𝒱).f (0 : Fin 2) = (D0).ι ≫ pair.left :=
    IsOpenImmersion.lift_fac _ _ _
  -- the image of the pulled-back chart `0` under scaling lies in `D0`
  have hchart0_subset :
      Set.range ((𝒱).f (0 : Fin 2) ≫
        (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ⊆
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
        ((𝒱).f (0 : Fin 2) y)) =
        scalingActionChartMap (k := ℂ) (index := Fin 1) (0 : Fin 2) y := by
      have hcomp :
          π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
              ((𝒱).f (0 : Fin 2) y)) =
            ((𝒱).f (0 : Fin 2) ≫
              ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂)) y := by
        exact ((Scheme.Hom.comp_apply
          (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left π₂
          ((𝒱).f (0 : Fin 2) y)).symm).trans
          (Scheme.Hom.comp_apply ((𝒱).f (0 : Fin 2))
            ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂) y).symm
      rw [hcomp]
      simpa only [Category.assoc] using hchart
    change π₂ ((projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left
      ((𝒱).f (0 : Fin 2) y)) ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
    rw [hπ]
    exact hchart_mem
  let k : (𝒱).X (0 : Fin 2) ⟶ (D0).toScheme :=
    IsOpenImmersion.lift (D0).ι ((𝒱).f (0 : Fin 2) ≫
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) hchart0_subset
  have hk : k ≫ (D0).ι = (𝒱).f (0 : Fin 2) ≫
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left :=
    IsOpenImmersion.lift_fac _ _ _
  have hcomp_eq :
      (D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        j ≫ k ≫ (D0).ι := by
    rw [htr]
    calc
      (D0).ι ≫ (pair.left ≫
          (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left)
          = ((D0).ι ≫ pair.left) ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left :=
            (Category.assoc _ _ _).symm
      _ = (j ≫ (𝒱).f (0 : Fin 2)) ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left := by rw [hj]
      _ = j ≫ ((𝒱).f (0 : Fin 2) ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) :=
            Category.assoc _ _ _
      _ = j ≫ (k ≫ (D0).ι) := by rw [hk]
      _ = j ≫ k ≫ (D0).ι := (Category.assoc _ _ _).symm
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
      _ = ((𝒱).f (0 : Fin 2) ≫
              (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ≫ π₂ := by
              rw [hk]
      _ = (𝒱).f (0 : Fin 2) ≫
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
            simpa [CommRingCat.hom_comp, RingHom.comp_apply] using h2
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
      k.appTop.hom (((D0).ι).appLE D0 ⊤ eD plChartS0) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA := by
    have hRs : ((D0).ι).appLE D0 ⊤ eD plChartS0 =
        prodChartRestrictD0.hom.hom plChartS0 :=
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (appLE_D0_eq_prodChartRestrictD0 eD)) plChartS0
    rw [hRs, prodChartRestrictD0_plChartS0]
    have hEval := congrArg (fun f => f.appTop.hom yA) hkiso
    rw [hleft_simp, hright_simp] at hEval
    exact hEval
  -- apply `j` to the result of `k`
  have ht_coord :
      j.appTop.hom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA) =
        -(((prodChartRestrictD0.hom).hom) plChartS0) := by
    rw [scalingActionChartRingMap_zero_TA]
    rw [map_mul]
    -- pull back the torus character term
    have hTcoord :
        j.appTop.hom
          ((((𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom)
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) 1)) 1))) = -1 := by
      -- rewrite the pulled-back map into the torus point
      have hmor :
          j ≫ (𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1))) =
          (D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1))) := by
        calc
          j ≫ (𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))
              = (j ≫ (𝒱).f (0 : Fin 2)) ≫
                  (pullback.fst (T : Over S).hom (PL : Over S).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by
                simp only [Category.assoc]
          _ = ((D0).ι ≫ pair.left) ≫
                  (pullback.fst (T : Over S).hom (PL : Over S).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by rw [hj]
          _ = (D0).ι ≫ ((pair.left ≫ pullback.fst (T : Over S).hom (PL : Over S).hom) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by
                simp only [Category.assoc]
          _ = (D0).ι ≫ (m.left ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by rw [hpair_fst]
          _ = (D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1))) := rfl
      change ((j ≫ (𝒱).f (0 : Fin 2) ≫ pullback.fst (T : Over S).hom (PL : Over S).hom ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom)
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (Finsupp.single (default : Fin 1) 1)) 1)) = -1
      rw [hmor]
      -- factor off the base `ℂ` and use the coordinate of the torus point `-1`
      let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ T :=
        ClosedPointAction.baseIso (R := ℂ).hom ≫ torusPointNegOne
      have hbase : ClosedPointAction.baseIso (R := ℂ).hom.left = 𝟙 S := by
        have hw := ClosedPointAction.baseIso (R := ℂ).hom.w
        have h1 : ClosedPointAction.baseIso (R := ℂ).hom.left =
            ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ))).hom := by
          simpa [CategoryTheory.Over.tensorUnit_hom] using hw
        change ClosedPointAction.baseIso (R := ℂ).hom.left =
          (Spec (CommRingCat.of ℂ) ↘ Spec (CommRingCat.of ℂ)) at h1
        have hself : (Spec (CommRingCat.of ℂ) ↘ Spec (CommRingCat.of ℂ)) = 𝟙 S := by
          rw [AlgebraicGeometry.specOverSpec_over]
          simp
        rwa [hself] at h1
      have hp : p.left = torusPointNegOne.left := by
        change ClosedPointAction.baseIso (R := ℂ).hom.left ≫ torusPointNegOne.left = _
        rw [hbase]
        exact Category.id_comp _
      have hcoord : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
          p 0 = -1 := by
        simpa [p] using torusPointNegOne_coord
      have hpoint :
          p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))) =
            Spec.map (CommRingCat.ofHom
              (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
                (TauCeti.SplitTorus.characterGroup (Fin 1)) p).ofConv.toRingHom) := by
        have h := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
          (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (Fin 1)) p
        rw [TauCeti.CommHopfAlgCat.mapMulEquiv_left] at h
        exact h
      have hmap_sec :
          (p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) 1)) 1)) = -1 := by
        rw [hpoint]
        have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
            (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
              (TauCeti.SplitTorus.characterGroup (Fin 1)) p).ofConv.toRingHom)).symm)
          (MonoidAlgebra.single (Multiplicative.ofAdd
            (Finsupp.single (default : Fin 1) 1)) 1)
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at h
        refine h.trans ?_
        have hval : ((TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
              p 0 : ℂˣ) : ℂ) = -1 := by
          have := congrArg (fun u : ℂˣ => (u : ℂ)) hcoord
          simpa using this
        have hsingle := TauCeti.SplitTorus.schemePointsMulEquiv_apply_coe
          (R := ℂ) (A := ℂ) (sigma := Fin 1) p (0 : Fin 1)
        have hdef : (0 : Fin 1) = default := rfl
        rw [hdef] at hsingle
        have hval' : ((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
            (TauCeti.SplitTorus.characterGroup (Fin 1)) p).ofConv
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) = -1 := by
          exact hsingle.symm.trans hval
        exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom hval').trans (by
          simp [map_neg, map_one])
      -- transport from `p` to `torusPointNegOne` and pull back along `D0 → S`
      have hcomp_sec :
          ((D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left ≫
            eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) 1)) 1)) = -1 := by
        have hmor2 :
            (D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left =
              ((D0).ι ≫ (PL).hom) ≫ p.left := by
          rw [hp]
          change (D0).ι ≫ ((PL).hom ≫ torusPointNegOne.left) = _
          rw [Category.assoc]
        -- rewrite the morphism and use naturality
        change ((((D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left) ≫
          eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom)
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
            (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1)) = -1
        have hmor3 :
            ((D0).ι ≫ (toUnit PL ≫ torusPointNegOne).left) ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1))) =
            ((D0).ι ≫ (PL).hom) ≫
              (p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))) := by
          rw [hmor2, Category.assoc]
        rw [hmor3]
        -- pull back the constant section along `(D0).ι ≫ (PL).hom`
        change (((D0).ι ≫ (PL).hom).appTop.hom)
          ((p.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) 1)) 1))) = -1
        rw [hmap_sec]
        simp [map_neg, map_one]
      exact hcomp_sec
    rw [hTcoord]
    -- second factor: the chart coordinate `t` restricted along `j` is `s`
    have hTtcoord :
        j.appTop.hom
          (((𝒰).pullbackHom q (0 : Fin 2)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              plChartTA)) = (prodChartRestrictD0.hom).hom plChartS0 := by
      change ((j ≫ (𝒰).pullbackHom q (0 : Fin 2)).appTop.hom)
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
          plChartTA) = _
      have hj2 : j ≫ (𝒰).pullbackHom q (0 : Fin 2) =
          plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜
                (MvPolynomial.X (0 : Fin 2)))).toRingHom) := by
        apply (cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
          plChartX0_mem Nat.zero_lt_one)).mp
        have hpull : (𝒰).pullbackHom q (0 : Fin 2) ≫ (𝒰).f (0 : Fin 2) =
            (𝒱).f (0 : Fin 2) ≫ q := by
          exact Scheme.Cover.pullbackHom_map (𝒰) q (0 : Fin 2)
        calc
          (j ≫ (𝒰).pullbackHom q (0 : Fin 2)) ≫
              Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
                plChartX0_mem Nat.zero_lt_one
              = j ≫ (𝒱).f (0 : Fin 2) ≫ q := by
                rw [Category.assoc]
                have h := hpull
                rw [hUf] at h
                -- h : pullbackHom ≫ awayι = (𝒱).f 0 ≫ q
                rw [h]
          _ = (D0).ι ≫ pair.left ≫ q := by
                rw [← Category.assoc, hj, Category.assoc]
          _ = (D0).ι ≫ π₂ := by rw [hpair_q]
          _ = (plChartD0Iso.hom ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
                  (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)) ≫
                Proj.awayι 𝒜 (MvPolynomial.X (0 : Fin 2))
                  plChartX0_mem Nat.zero_lt_one := by
              -- use the same identity as `hχ` followed by `awayι`
              have hχ := plChartD0Iso_comp_includeRight
              rw [hχ, Category.assoc, basicOpenIsoSpec_hom_away]
              exact (morphismRestrict_ι π₂ (Proj.basicOpen 𝒜
                (MvPolynomial.X (0 : Fin 2)))).symm
      rw [hj2]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      -- rewrite the `Spec.map includeRight` action on the chart coordinate
      have hnat_include :
          (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
            (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))).toRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              plChartTA) =
            (Scheme.ΓSpecIso (CommRingCat.of
              (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
              (1 ⊗ₜ[ℤ] plChartTA) := by
        rw [specMap_appTop_ΓSpecIso_inv_apply]
        change (Scheme.ΓSpecIso (CommRingCat.of
            (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
            ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
              (B := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))) plChartTA) = _
        rw [Algebra.TensorProduct.includeRight_apply]
      exact (congrArg (fun z => plChartD0Iso.hom.appTop.hom z) hnat_include).trans
        prodChartRestrictD0_plChartS0.symm
    rw [hTtcoord]
    ring
  -- finish the section calculation via injectivity of restriction
  let R : Γ((PL).left, D0) →+* Γ((D0).toScheme, ⊤) := (prodChartRestrictD0.hom).hom
  have hR_appLE : ∀ d, (((D0).ι).appLE D0 ⊤ eD).hom d = R d := by
    intro d
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (appLE_D0_eq_prodChartRestrictD0 eD)) d
  let Tapp : Γ((PL).left, D0) →+* Γ((PL).left, D0) :=
    (((actMinusOne PL
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre).hom
  have hcomp_pre : (⊤ : (D0).toScheme.Opens) ≤ ((D0).ι ≫
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left) ⁻¹ᵁ
        (D0 : (PL).left.Opens) := by
    rw [Scheme.Hom.comp_preimage]
    exact fun x hx => hpre (eD hx)
  have hcomp_app1 : R.comp Tapp =
      ((((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)).appLE D0 ⊤
          hcomp_pre).hom := by
    have h := Scheme.Hom.appLE_comp_appLE ((D0).ι) (actMinusOne PL
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left D0 D0 ⊤ hpre eD
    rw [appLE_D0_eq_prodChartRestrictD0 eD] at h
    simpa [Tapp, R, CommRingCat.hom_comp, RingHom.comp_apply] using
      congrArg CommRingCat.Hom.hom h
  have hcomp_app2 : ((((j ≫ k).appLE ⊤ ⊤ le_top).hom).comp R) =
      ((((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)).appLE D0 ⊤
          hcomp_pre).hom := by
    have h := Scheme.Hom.appLE_comp_appLE (j ≫ k) ((D0).ι) D0 ⊤ ⊤ eD le_top
    have hchain : (j ≫ k) ≫ (D0).ι = (D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left := by
      rw [hcomp_eq]
      simp only [Category.assoc]
    have h2 : Scheme.Hom.appLE ((j ≫ k) ≫ (D0).ι) D0 ⊤
        (le_top.trans ((TopologicalSpace.Opens.map (j ≫ k).base).map (homOfLE eD)).le) =
        Scheme.Hom.appLE ((D0).ι ≫ (actMinusOne PL
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left) D0 ⊤
            hcomp_pre :=
      appLE_congr_mor hchain D0 ⊤ _ hcomp_pre
    rw [appLE_D0_eq_prodChartRestrictD0 eD] at h
    have hfin := h.trans h2
    simpa [R, CommRingCat.hom_comp, RingHom.comp_apply] using
      congrArg CommRingCat.Hom.hom hfin
  have hcomp_app2' : ((((j ≫ k).appLE ⊤ ⊤ le_top).hom).comp R) =
      ((((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)).appLE D0 ⊤
          hcomp_pre).hom := hcomp_app2
  have hjk_eval : (((j ≫ k).appLE ⊤ ⊤ le_top).hom) (R plChartS0) = - R plChartS0 := by
    rw [show (j ≫ k).appLE ⊤ ⊤ le_top = (j ≫ k).appTop from
      Stacks.Smooth.appLE_top_top (j ≫ k)]
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hkR : k.appTop.hom (R plChartS0) =
        scalingActionChartRingMap (k := ℂ) (index := Fin 1) (0 : Fin 2) plChartTA := by
      have h := hk_coord
      rw [show R plChartS0 = ((D0).ι).appLE D0 ⊤ eD plChartS0 from
        (hR_appLE plChartS0).symm]
      exact h
    rw [hkR, ht_coord]
  have hR_eq : R (Tapp plChartS0) = R (-plChartS0) := by
    rw [map_neg]
    calc
      R (Tapp plChartS0) = (R.comp Tapp) plChartS0 := rfl
      _ = ((((D0).ι ≫ (actMinusOne PL
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)).appLE D0 ⊤
              hcomp_pre).hom plChartS0 := by rw [hcomp_app1]
      _ = (((((j ≫ k).appLE ⊤ ⊤ le_top).hom).comp R)) plChartS0 := by
            rw [hcomp_app2']
      _ = (((j ≫ k).appLE ⊤ ⊤ le_top).hom) (R plChartS0) := rfl
      _ = - R plChartS0 := hjk_eval
  have hinj : Function.Injective R := by
    change Function.Injective (prodChartRestrictD0.hom.hom)
    have hinv_left : Function.LeftInverse (prodChartRestrictD0.inv.hom)
        (prodChartRestrictD0.hom.hom) := by
      intro x
      have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Iso.hom_inv_id prodChartRestrictD0)) x
      simpa [CommRingCat.hom_comp, RingHom.comp_apply] using h
    exact Function.LeftInverse.injective hinv_left
  exact hinj hR_eq

/-- The chart-ring map of the action at `-1` on sections over `D0` equals
`chartNuD0`. -/
theorem actMinusOne_left_appLE_eq_chartNuD0
    (hpre : (D0 : (PL).left.Opens) ≤
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ⁻¹ᵁ D0) :
    (((actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre).hom =
      chartNuD0.toRingHom := by
  let act : ModObj T PL := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let A : Γ((PL).left, D0) →+* Γ((PL).left, D0) :=
    (((actMinusOne PL act).left).appLE D0 D0 hpre).hom
  have hconstA : ∀ c : ℂ,
      A (@algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c) =
        @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c := by
    intro c
    have hP : ((PL).hom.appLE ⊤ D0 le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) =
        @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c :=
      (plChartPsi_algebraMap_struct c).symm.trans (plChartAlgebraMapPsi c).symm
    have hact_w : (actMinusOne PL act).left ≫ (PL).hom = (PL).hom :=
      (actMinusOne PL act).w
    have hcomp : ((PL).hom.appLE ⊤ D0 le_top) ≫
        (((actMinusOne PL act).left).appLE D0 D0 hpre) =
        ((PL).hom.appLE ⊤ D0 le_top) := by
      have h := Scheme.Hom.appLE_comp_appLE (actMinusOne PL act).left (PL).hom
        ⊤ D0 D0 le_top hpre
      have h2 : Scheme.Hom.appLE ((actMinusOne PL act).left ≫ (PL).hom) ⊤ D0
          (by simp) = Scheme.Hom.appLE (PL).hom ⊤ D0 le_top :=
        appLE_congr_mor hact_w ⊤ D0 (by simp) le_top
      exact h.trans h2
    have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hcomp)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hc
    rw [hP] at hc
    exact hc
  have hconstNu : ∀ c : ℂ,
      chartNuD0.toRingHom (@algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c) =
        @algebraMap ℂ Γ((PL).left, D0) _ _ plChartAlgebra c := by
    intro c
    rw [prodChartAlgebraMapEq c]
    exact chartNuD0.commutes c
  let NuRing : Γ((PL).left, D0) →+* Γ((PL).left, D0) := chartNuD0.toRingHom
  letI : Algebra ℂ Γ((PL).left, D0) := plChartAlgebra
  let AAlg : Γ((PL).left, D0) →ₐ[ℂ] Γ((PL).left, D0) :=
    AlgHom.mk' A (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hconstA c])
  let NuAlg : Γ((PL).left, D0) →ₐ[ℂ] Γ((PL).left, D0) :=
    AlgHom.mk' NuRing (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hconstNu c])
  have hs : AAlg plChartS0 = NuAlg plChartS0 := by
    show A plChartS0 = NuRing plChartS0
    rw [actMinusOne_left_appLE_plChartS0 hpre]
    change -plChartS0 = chartNuD0 plChartS0
    rw [chartNuD0_s0]
  have hAlg : AAlg = NuAlg := by
    apply AlgHom.ext
    intro d
    obtain ⟨p, rfl⟩ := plChartS0_aeval_surjective d
    rw [← Polynomial.aeval_algHom_apply AAlg plChartS0 p,
      ← Polynomial.aeval_algHom_apply NuAlg plChartS0 p, hs]
  have hring : AAlg.toRingHom = NuAlg.toRingHom := congrArg AlgHom.toRingHom hAlg
  have hA : AAlg.toRingHom = A := rfl
  have hNu : NuAlg.toRingHom = NuRing := rfl
  rw [hA, hNu] at hring
  exact hring

/-- The action at `-1` maps the standard chart `D0` into `D0` (preimage form). -/
theorem prodActionMinusOneD0_preimage :
    (D0 : (PL).left.Opens) ≤
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ⁻¹ᵁ D0 := by
  intro x hx
  have hxr : x ∈ Set.range (D0).ι := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hxr
  have hmem := prodActionMinusOneD0_range ⟨y, rfl⟩
  change (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left
    ((D0).ι y) ∈ (D0 : (PL).left.Opens)
  rwa [Scheme.Opens.range_ι] at hmem

/-- A lift of the action on `D0` to the chart scheme acts on sections over `D0`
by `chartNuD0`. -/
theorem prodActionMinusOneD0_lift_appTop
    (hpre : (D0 : (PL).left.Opens) ≤
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ⁻¹ᵁ D0)
    (liftL : (D0).toScheme ⟶ (D0).toScheme)
    (hlift : liftL ≫ (D0).ι =
      (D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)
    (e : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ (D0 : (PL).left.Opens))
    (d : Γ((PL).left, D0)) :
    liftL.appTop.hom (((D0).ι).appLE D0 ⊤ e d) =
      ((D0).ι).appLE D0 ⊤ e (chartNuD0.toRingHom d) := by
  have hpre_lift : (⊤ : (D0).toScheme.Opens) ≤
      (liftL ≫ (D0).ι) ⁻¹ᵁ (D0 : (PL).left.Opens) := by
    intro x _
    exact e (show liftL x ∈ (⊤ : (D0).toScheme.Opens) from trivial)
  have he2 : (⊤ : (D0).toScheme.Opens) ≤
      ((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left) ⁻¹ᵁ
          (D0 : (PL).left.Opens) := by
    intro x _
    exact hpre (e trivial)
  have h1 : ((D0).ι).appLE D0 ⊤ e ≫ liftL.appLE ⊤ ⊤ le_top =
      (liftL ≫ (D0).ι).appLE D0 ⊤ hpre_lift := by
    simpa only using Scheme.Hom.appLE_comp_appLE liftL ((D0).ι) D0 ⊤ ⊤ e le_top
  have h2 : (liftL ≫ (D0).ι).appLE D0 ⊤ hpre_lift =
      ((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 ⊤ he2 :=
    appLE_congr_mor hlift D0 ⊤ hpre_lift he2
  have h3 : ((actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre ≫
        ((D0).ι).appLE D0 ⊤ e =
      ((D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 ⊤ he2 := by
    simpa only using Scheme.Hom.appLE_comp_appLE ((D0).ι)
      (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left
      D0 D0 ⊤ hpre e
  have hEq : ((D0).ι).appLE D0 ⊤ e ≫ liftL.appTop =
      ((actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre ≫
        ((D0).ι).appLE D0 ⊤ e := by
    calc
      ((D0).ι).appLE D0 ⊤ e ≫ liftL.appTop
          = ((D0).ι).appLE D0 ⊤ e ≫ liftL.appLE ⊤ ⊤ le_top := by
              rw [Stacks.Smooth.appLE_top_top liftL]
      _ = (liftL ≫ (D0).ι).appLE D0 ⊤ hpre_lift := h1
      _ = ((D0).ι ≫ (actMinusOne PL
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 ⊤ he2 := h2
      _ = ((actMinusOne PL
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left).appLE D0 D0 hpre ≫
            ((D0).ι).appLE D0 ⊤ e := h3.symm
  have hleft := actMinusOne_left_appLE_eq_chartNuD0 hpre
  have hfun := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hEq) d
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hfun
  rw [hfun, hleft]
  rfl

/-- The specialized scaling action at `-1` on `ℙ¹` preserves the standard
chart `D0` and acts there by `chartNuD0` (ring homs only). -/
theorem prodActionMinusOneD0_affine (hD0 : IsAffineOpen D0) :
    (D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
      hD0.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom chartNuD0.toRingHom) ≫
        hD0.isoSpec.inv ≫ (D0).ι := by
  let act := actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hpre := prodActionMinusOneD0_preimage
  let liftL : (D0).toScheme ⟶ (D0).toScheme :=
    IsOpenImmersion.lift (D0).ι ((D0).ι ≫ act.left) prodActionMinusOneD0_range
  have hlift : liftL ≫ (D0).ι = (D0).ι ≫ act.left :=
    IsOpenImmersion.lift_fac _ _ _
  let e : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ D0 := by
    have h1 := (Scheme.Hom.preimage_image_eq (D0).ι ⊤).ge
    rwa [plChartImageTop] at h1
  let N : (D0).toScheme ⟶ (D0).toScheme :=
    hD0.isoSpec.hom ≫ (Spec.map (CommRingCat.ofHom chartNuD0.toRingHom) ≫
      hD0.isoSpec.inv)
  have hN : N = liftL := by
    haveI : IsAffine (D0).toScheme := hD0
    apply Stacks.AlgebraicGeometry.hom_ext_of_isAffine_target
    rw [Scheme.Γ_map_op, Scheme.Γ_map_op]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    let d : Γ((PL).left, D0) := prodChartRestrictD0.inv.hom x
    have hRd : ((D0).ι).appLE D0 ⊤ e d = x := by
      rw [show ((D0).ι).appLE D0 ⊤ e = prodChartRestrictD0.hom from
        appLE_D0_eq_prodChartRestrictD0 e]
      exact CategoryTheory.Iso.inv_hom_id_apply prodChartRestrictD0 x
    rw [← hRd]
    have hNapp : N.appTop =
        (hD0.isoSpec.inv.appTop ≫
          (Spec.map (CommRingCat.ofHom chartNuD0.toRingHom)).appTop) ≫
            hD0.isoSpec.hom.appTop := by
      dsimp [N]
    have hc : hD0.isoSpec.inv.appTop.hom (((D0).ι).appLE D0 ⊤ e d) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom d := by
      rw [show ((D0).ι).appLE D0 ⊤ e = (D0).topIso.inv from
        AlgebraicGeometry.ι_appLE_top_eq_topIso_inv (D0) e]
      rw [IsAffineOpen.isoSpec_inv_appTop hD0]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      exact congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom z)
        (CategoryTheory.Iso.inv_hom_id_apply (D0).topIso d)
    have hb : (Spec.map (CommRingCat.ofHom chartNuD0.toRingHom)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom d) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom
          (chartNuD0.toRingHom d) :=
      specMap_appTop_ΓSpecIso_inv_apply (CommRingCat.ofHom chartNuD0.toRingHom) d
    have ha : hD0.isoSpec.hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom
          (chartNuD0.toRingHom d)) =
        ((D0).ι).appLE D0 ⊤ e (chartNuD0.toRingHom d) :=
      isoSpec_hom_appTop_apply hD0 e (chartNuD0.toRingHom d)
    have hNR : N.appTop.hom (((D0).ι).appLE D0 ⊤ e d) =
        ((D0).ι).appLE D0 ⊤ e (chartNuD0.toRingHom d) := by
      rw [hNapp]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hc]
      exact (congrArg (fun z => hD0.isoSpec.hom.appTop.hom z) hb).trans ha
    rw [hNR]
    exact (prodActionMinusOneD0_lift_appTop hpre liftL hlift e d).symm
  calc
    (D0).ι ≫ act.left = liftL ≫ (D0).ι := hlift.symm
    _ = N ≫ (D0).ι := by rw [hN]
    _ = hD0.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom chartNuD0.toRingHom) ≫
          hD0.isoSpec.inv ≫ (D0).ι := by
        dsimp [N]
        rw [show hD0.fromSpec = hD0.isoSpec.inv ≫ (D0).ι from rfl]
        simp only [Category.assoc]

end HodgeAtoms
