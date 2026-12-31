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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one
public import Hironaka.Scheme.BlowUp.Glue.Charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import Hironaka.Scheme.BlowUp.AffineBlowUp.Chart
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_chart_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.action_minus_one_line_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_su.api
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import TauCeti.CategoryTheory.Comma.Over
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

/-- The specialized scaling action at `-1` on `ℙ¹` preserves the standard
chart `D0` and acts there by `chartNuD0` (ring homs only). -/
theorem prodActionMinusOneD0 (hD0 : IsAffineOpen D0) :
    (D0).ι ≫ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
      hD0.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom chartNuD0.toRingHom) ≫
        hD0.isoSpec.inv ≫ (D0).ι := by
  exact prodActionMinusOneD0_affine hD0

/-- The centre ideal on the product chart `UA`, transported along
`prodChartRingIso`, is `chartJ`; hence the blowup chart ring over `UA` for a
generator `gam` is ring-isomorphic to the tensor chart ring, over the base. -/
theorem existsChartRingIso (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgam : gam ∈ chartJ X Z A) :
    ∃ (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
      (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩),
      prodChartRingIso X A gamUA = gam ∧
      ∃ e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam,
        ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
          e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
            (affineBlowUpAlgebra
              ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x) =
          algebraMap (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
            (affineBlowUpAlgebra (chartJ X Z A) gam) (prodChartRingIso X A x) := by
  have hJmap : ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩).map
        (prodChartRingIso X A).toRingHom = chartJ X Z A := by
    exact masterCentre_ideal_map X Z A
  have hmem : gam ∈ ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩).map
      (prodChartRingIso X A).toRingHom := by
    rw [hJmap]
    exact hgam
  obtain ⟨y, hy, hyy⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (prodChartRingIso X A).surjective).mp hmem
  subst hyy
  obtain ⟨e, he⟩ := affineBlowUpAlgebra_ringEquivOfRingEquiv (prodChartRingIso X A)
    hJmap hy
  exact ⟨y, hy, rfl, e, he⟩


/-- The blowup chart morphism into the deformation blowup, transported to
the tensor chart ring along `e`. -/
noncomputable def chartW (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam) :
    Spec (CommRingCat.of (affineBlowUpAlgebra (chartJ X Z A) gam)) ⟶
      (Bl[X ⊗ PL, Cn[X,Z]]).left :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩

/-- Unfolding equation for the transported blowup chart morphism `chartW`. -/
theorem chartW_def (X : Over S) (Z : X.left.IdealSheafData)
    (A : X.left.affineOpens)
    (gamUA : Γ((X ⊗ PL).left, UA[X,A]))
    (hγ : gamUA ∈ (Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩)
    (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (e : affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA ≃+*
          affineBlowUpAlgebra (chartJ X Z A) gam) :
    chartW X Z A gamUA hγ gam e =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ := by
  delta chartW
  rfl

/-- The pullback of a section of `X` on `A` along the first projection to `UA`. -/
noncomputable def fstSections (X : Over S) (A : X.left.affineOpens) :
    Γ(X.left, A.1) →+* Γ((X ⊗ PL).left, UA[X,A]) :=
  ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left).hom

/-- `fstSections` is `prodChartInclA` under `prodChartRingIso`. -/
theorem prodChartRingIso_fstSections (X : Over S) (A : X.left.affineOpens)
    (a : Γ(X.left, A.1)) :
    prodChartRingIso X A (fstSections X A a) = a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)) :=
  prodChartRingIso_fstpull X A a

/-- `fstSections` agrees with `prodChartInclA`. -/
theorem fstSections_eq_prodChartInclA (X : Over S) (A : X.left.affineOpens)
    (a : Γ(X.left, A.1)) :
    fstSections X A a = prodChartInclA X A a := by
  apply (prodChartRingIso X A).injective
  rw [prodChartRingIso_fstSections, prodChartRingIso_inclA]
  rfl



/-- The product scaling morphism projects to the second projection on the first factor. -/
theorem projectiveLineScalingProductMorphism_fst (X : Over S) :
    projectiveLineScalingProductMorphism X (projectiveLineChartAction (k := ℂ) (index := Fin 1)) ≫
        CartesianMonoidalCategory.fst X PL =
      CartesianMonoidalCategory.snd T (X ⊗ PL) ≫ CartesianMonoidalCategory.fst X PL := by
  rw [projectiveLineScalingProductMorphism_def, CartesianMonoidalCategory.lift_fst]

/-- The second projection `X ⊗ ℙ¹ ⟶ ℙ¹` is equivariant for the product scaling action. -/
theorem snd_isModHom (X : Over S) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    IsModHom T (CartesianMonoidalCategory.snd X PL) := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  have hsmul := projectiveLineScalingProductAction_smul X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  refine ⟨?_⟩
  rw [hsmul, projectiveLineScalingProductMorphism_def]
  have hswap : (T ◁ CartesianMonoidalCategory.snd X PL : T ⊗ (X ⊗ PL) ⟶ T ⊗ PL) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst T (X ⊗ PL))
        (CartesianMonoidalCategory.snd T (X ⊗ PL) ≫ CartesianMonoidalCategory.snd X PL) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
    · rw [whiskerLeft_snd, CartesianMonoidalCategory.lift_snd]
  rw [show MonoidalLeftActionStruct.actionHomRight T (CartesianMonoidalCategory.snd X PL) =
    T ◁ CartesianMonoidalCategory.snd X PL from rfl, hswap, CartesianMonoidalCategory.lift_snd]

/-- The translation of the product at `-1` projects to the identity on the first factor. -/
theorem translation_prod_fst (X : Over S) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom ≫
        CartesianMonoidalCategory.fst X PL = CartesianMonoidalCategory.fst X PL := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hsmul := projectiveLineScalingProductAction_smul X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have htr2 : (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom =
      (toUnit (X ⊗ PL) ≫ torusPointNegOne) • 𝟙 (X ⊗ PL) := by
    have h := TauCeti.comp_translation_hom (X := (X ⊗ PL : Over S)) (𝟙 (X ⊗ PL)) torusPointNegOne
    rwa [Category.id_comp] at h
  rw [htr2, Hom.smul_def, Category.assoc, hsmul, projectiveLineScalingProductMorphism_fst,
    ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- The translation of the product at `-1` projects to the translation of `ℙ¹` on the second
factor. -/
theorem translation_prod_snd (X : Over S) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom ≫
        CartesianMonoidalCategory.snd X PL =
      CartesianMonoidalCategory.snd X PL ≫
        (TauCeti.translation PL torusPointNegOne).hom := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  haveI := snd_isModHom X
  exact TauCeti.translation_hom_comp torusPointNegOne (CartesianMonoidalCategory.snd X PL)

/-- The first component of the product action at `-1` is the identity. -/
theorem actMinusOne_prod_fst (X : Over S) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ≫
        (pullback.fst X.hom (PL).hom) =
      pullback.fst X.hom (PL).hom := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have htr : actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))) =
      (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom := by
    rw [actMinusOne_eq_translation (X ⊗ PL) _]
  have hstep : (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom ≫
      CartesianMonoidalCategory.fst X PL = CartesianMonoidalCategory.fst X PL :=
    translation_prod_fst X
  have hfst : (CartesianMonoidalCategory.fst X PL).left = pullback.fst X.hom (PL).hom := Over.fst_left
  rw [← hfst, ← Over.comp_left, htr, hstep]

/-- In a blowup chart over `UA`, the specialized action at `-1` is `Spec` of
`chartNuLift`. -/
theorem actMinusOneChart (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (A : X.left.affineOpens) (gam : Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))
    (hgamJ : gam ∈ chartJ X Z A)
    (hgam : chartNuU X A gam = gam ∨ chartNuU X A gam = -gam)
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
        (affineBlowUpAlgebra (chartJ X Z A) gam) (prodChartRingIso X A x)) :
    chartW X Z A gamUA hγ gam e ≫
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left =
      Spec.map (CommRingCat.ofHom
          (chartNuLift X Z A gam hgamJ hgam)) ≫
        chartW X Z A gamUA hγ gam e := by
  letI := act
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  have hI : ((Cn[X,Z]).comap
      ((chartW X Z A gamUA hγ gam e ≫
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) ≫
        (Cn[X,Z]).blowUpπ)).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    have hJ : ((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).IsInvertible :=
      Scheme.IdealSheafData.blowUp.isInvertible_comap_π (Cn[X,Z])
    haveI : IsIso (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act) := by
      rw [actMinusOne_eq_translation]
      exact CategoryTheory.Iso.isIso_hom (TauCeti.translation _ torusPointNegOne)
    haveI : IsIso ((actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) :=
      Over.isIso_left _
    have h1 : (((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).comap
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left).IsInvertible := by
      haveI : Flat ((actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) := inferInstance
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hJ
    unfold chartW
    rw [show ((((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).comap
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left).comap
          (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
              ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩)) =
        ((((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).comap
          (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left).comap
            (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
              ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩)).comap
          (Spec.map (CommRingCat.ofHom e.toRingHom)) from
      Scheme.IdealSheafData.comap_comp _ _ _]
    haveI hchart_open : IsOpenImmersion (blowUpOf.chart (Cn[X,Z])
        (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) :=
      blowUpOf.isOpenImmersion_chart (I := Cn[X,Z])
        (h := affineBlowUpNatTrans_equifibered (Cn[X,Z]))
        ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩
    have h2 : ((((Cn[X,Z]).comap (Cn[X,Z]).blowUpπ).comap
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left).comap
        (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩)).IsInvertible :=
      Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion
        (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
          ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) h1
    haveI : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
      AlgebraicGeometry.isIso_SpecMap_iff.mpr e.bijective
    haveI : Flat (Spec.map (CommRingCat.ofHom e.toRingHom)) := inferInstance
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ h2
  have hactφ : actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X ⊗ PL, Cn[X,Z]] ≫
        actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))) :=
    actMinusOne_comp_of_isModHom act
      (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))) hequiv
  have hactπ : (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left ≫ (Cn[X,Z]).blowUpπ =
      (Cn[X,Z]).blowUpπ ≫
        (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left := by
    have h := congrArg CommaMorphism.left hactφ
    simpa [Over.comp_left, Over.homMk_left] using h
  have hD0_aff : IsAffineOpen D0 := by
    haveI : IsAffineHom π₂ := Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂
  have hpreUA : UA[X,A] ≤
      (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ⁻¹ᵁ UA[X,A] := by
    intro y hy
    constructor
    · change pullback.fst X.hom (PL).hom
          ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left y) ∈ A.1
      have hfst : pullback.fst X.hom (PL).hom
          ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left y) =
          pullback.fst X.hom (PL).hom y :=
        congrArg (fun f : (X ⊗ PL).left ⟶ X.left => f y) (actMinusOne_prod_fst X)
      rw [hfst]
      exact hy.1
    · change pullback.snd X.hom (PL).hom
          ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left y) ∈ D0
      have htrP : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left =
          (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom.left :=
        congrArg CommaMorphism.left (actMinusOne_eq_translation _ _)
      have htrPL : (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
          (TauCeti.translation PL torusPointNegOne).hom.left :=
        congrArg CommaMorphism.left (actMinusOne_eq_translation _ _)
      have hsnd_comp : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ≫
            pullback.snd X.hom (PL).hom =
          pullback.snd X.hom (PL).hom ≫
            (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left := by
        rw [htrP, htrPL]
        haveI := snd_isModHom X
        have h := congrArg CommaMorphism.left
          (TauCeti.translation_hom_comp (X := (X ⊗ PL)) (Y := PL)
            torusPointNegOne (CartesianMonoidalCategory.snd X PL))
        change (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom.left ≫
            (CartesianMonoidalCategory.snd X PL).left =
          (CartesianMonoidalCategory.snd X PL).left ≫
            (TauCeti.translation PL torusPointNegOne).hom.left at h
        rw [Over.snd_left] at h
        exact h
      have hpt : pullback.snd X.hom (PL).hom
          ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left y) =
          (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left
            (pullback.snd X.hom (PL).hom y) :=
        congrArg (fun f : (X ⊗ PL).left ⟶ (PL).left => f y) hsnd_comp
      rw [hpt]
      have hmemD0 : ∀ z : (PL).left, z ∈ D0 →
          (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left z ∈ D0 := by
        intro z hz
        have hzrange : z ∈ Set.range (D0).ι := by
          rw [Scheme.Opens.range_ι]
          exact hz
        obtain ⟨x, rfl⟩ := hzrange
        have h := prodActionMinusOneD0_range ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := h
        have hy' : (actMinusOne PL
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ((D0).ι x) =
            (D0).ι y := hy.symm
        rw [hy']
        exact y.2
      exact hmemD0 (pullback.snd X.hom (PL).hom y) hy.2
  let nu : Γ((X ⊗ PL).left, UA[X,A]) →+* Γ((X ⊗ PL).left, UA[X,A]) :=
    (((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left).appLE
      UA[X,A] UA[X,A] hpreUA).hom
  have hnu_fst : ∀ a : Γ(X.left, A.1),
      nu (fstSections X A a) = fstSections X A a := by
    intro a
    have hcomp := Scheme.Hom.appLE_comp_appLE
      (f := (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left)
      (g := pullback.fst X.hom (PL).hom)
      (U := A.1) (V := UA[X,A]) (W := UA[X,A]) (inf_le_left) hpreUA
    have hle : UA[X,A] ≤ ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ≫
          pullback.fst X.hom (PL).hom) ⁻¹ᵁ A.1 := by
      rw [actMinusOne_prod_fst X]
      exact inf_le_left
    have hcongr := appLE_congr_mor (actMinusOne_prod_fst X) A.1 UA[X,A] hle inf_le_left
    have hfun := congrArg (fun φ : Γ(X.left, A.1) ⟶ Γ((X ⊗ PL).left, UA[X,A]) =>
      φ.hom a) hcomp
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hfun
    rw [hcongr] at hfun
    simpa [nu, fstSections] using hfun
  have hnu_snd : ∀ d : Γ((PL).left, D0),
      nu (((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right).hom d) =
        ((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right).hom
          (chartNuD0 d) := by
    intro d
    have hprePL_mem : ∀ z : (PL).left, z ∈ D0 →
        (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left z ∈ D0 := by
      intro z hz
      have hzrange : z ∈ Set.range (D0).ι := by
        rw [Scheme.Opens.range_ι]
        exact hz
      obtain ⟨x, rfl⟩ := hzrange
      have h := prodActionMinusOneD0_range ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := h
      have hy' : (actMinusOne PL
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ((D0).ι x) =
          (D0).ι y := hy.symm
      rw [hy']
      exact y.2
    have hprePL : D0 ≤ (actMinusOne PL
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left ⁻¹ᵁ D0 := by
      intro z hz
      exact hprePL_mem z hz
    have htrP : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left =
        (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom.left :=
      congrArg CommaMorphism.left (actMinusOne_eq_translation _ _)
    have htrPL : (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left =
        (TauCeti.translation PL torusPointNegOne).hom.left :=
      congrArg CommaMorphism.left (actMinusOne_eq_translation _ _)
    have hsnd_comp : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ≫
          pullback.snd X.hom (PL).hom =
        pullback.snd X.hom (PL).hom ≫
          (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left := by
      rw [htrP, htrPL]
      haveI := snd_isModHom X
      have h := congrArg CommaMorphism.left
        (TauCeti.translation_hom_comp (X := (X ⊗ PL)) (Y := PL)
          torusPointNegOne (CartesianMonoidalCategory.snd X PL))
      change (TauCeti.translation (X ⊗ PL) torusPointNegOne).hom.left ≫
          (CartesianMonoidalCategory.snd X PL).left =
        (CartesianMonoidalCategory.snd X PL).left ≫
          (TauCeti.translation PL torusPointNegOne).hom.left at h
      rw [Over.snd_left] at h
      exact h
    have hle : UA[X,A] ≤ ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left ≫
          pullback.snd X.hom (PL).hom) ⁻¹ᵁ D0 := by
      rw [hsnd_comp]
      intro z hz
      have hz2 : pullback.snd X.hom (PL).hom z ∈ D0 :=
        (Scheme.Hom.mem_preimage (pullback.snd X.hom (PL).hom)).mp hz.2
      exact hprePL_mem (pullback.snd X.hom (PL).hom z) hz2
    have hle' : UA[X,A] ≤ (pullback.snd X.hom (PL).hom ≫
        (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left) ⁻¹ᵁ D0 := by
      intro z hz
      have hz2 : pullback.snd X.hom (PL).hom z ∈ D0 :=
        (Scheme.Hom.mem_preimage (pullback.snd X.hom (PL).hom)).mp hz.2
      exact hprePL_mem (pullback.snd X.hom (PL).hom z) hz2
    have hcompA := Scheme.Hom.appLE_comp_appLE
      (f := (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left)
      (g := pullback.snd X.hom (PL).hom)
      (U := D0) (V := UA[X,A]) (W := UA[X,A]) (inf_le_right) hpreUA
    have hcompB := Scheme.Hom.appLE_comp_appLE
      (f := pullback.snd X.hom (PL).hom)
      (g := (actMinusOne PL (projectiveLineChartAction (k := ℂ) (index := Fin 1))).left)
      (U := D0) (V := D0) (W := UA[X,A]) hprePL inf_le_right
    have hfunA := congrArg (fun φ : Γ((PL).left, D0) ⟶
      Γ((X ⊗ PL).left, UA[X,A]) => φ.hom d) hcompA
    have hfunB := congrArg (fun φ : Γ((PL).left, D0) ⟶
      Γ((X ⊗ PL).left, UA[X,A]) => φ.hom d) hcompB
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hfunA hfunB
    rw [appLE_congr_mor hsnd_comp D0 UA[X,A] hle hle'] at hfunA
    have hnuD0 := actMinusOne_left_appLE_eq_chartNuD0 hprePL
    rw [← hfunB, hnuD0] at hfunA
    exact hfunA
  let fR : (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) →+*
      (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)) :=
    (prodChartRingIso X A).toRingHom.comp (nu.comp (prodChartRingIso X A).symm.toRingHom)
  have hR : fR = (chartNuU X A).toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext a
      change fR (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
        (chartNuU X A).toRingHom (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      simp only [fR, RingHom.comp_apply]
      change prodChartRingIso X A (nu ((prodChartRingIso X A).symm
        (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))))) =
        chartNuU X A (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0)))
      have hs : (prodChartRingIso X A).symm (a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) =
          fstSections X A a := by
        rw [← prodChartRingIso_fstSections X A a]
        exact (prodChartRingIso X A).symm_apply_apply _
      rw [hs, hnu_fst, prodChartRingIso_fstSections, chartNuU_tmul_one]
    · apply RingHom.ext
      intro d
      change fR ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d) =
        (chartNuU X A).toRingHom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d)
      simp only [fR, RingHom.comp_apply]
      change prodChartRingIso X A (nu ((prodChartRingIso X A).symm
        ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d))) =
        chartNuU X A ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d)
      have hs : (prodChartRingIso X A).symm ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d) =
          ((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right).hom d := by
        rw [← prodChartRingIso_sndpull X A hD0_aff d]
        exact (prodChartRingIso X A).symm_apply_apply _
      rw [hs, hnu_snd, prodChartRingIso_sndpull X A hD0_aff (chartNuD0 d)]
      rw [chartNuU_tmul]
  have hNu : ∀ x : Γ((X ⊗ PL).left, UA[X,A]),
      prodChartRingIso X A (nu x) = chartNuU X A (prodChartRingIso X A x) := by
    intro x
    have h := RingHom.congr_fun hR (prodChartRingIso X A x)
    simpa [fR, nu] using h
  have hchartπ : chartW X Z A gamUA hγ gam e ≫ (Cn[X,Z]).blowUpπ =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) ≫
        (prodChartUIsAffineOpen X A).isoSpec.inv ≫ UA[X,A].ι := by
    unfold chartW
    calc (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
            ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩) ≫
          (Cn[X,Z]).blowUpπ
        = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            (blowUpOf.chart (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z]))
              ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩ ≫
              (Cn[X,Z]).blowUpπ) := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
              (affineBlowUpAlgebra
                ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) ≫
              (prodChartUIsAffineOpen X A).isoSpec.inv ≫ UA[X,A].ι) := by
            rw [show (Cn[X,Z]).blowUpπ =
              blowUpOf.π (Cn[X,Z]) (affineBlowUpNatTrans_equifibered (Cn[X,Z])) from rfl]
            rw [blowUpOf.chart_π (I := Cn[X,Z])
              (h := affineBlowUpNatTrans_equifibered (Cn[X,Z]))
              ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ ⟨gamUA, hγ⟩]
      _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
              (affineBlowUpAlgebra
                ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) ≫
            (prodChartUIsAffineOpen X A).isoSpec.inv ≫ UA[X,A].ι := by
            simp only [Category.assoc]
  have hresLE : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
        UA[X,A] UA[X,A] hpreUA =
      (prodChartUIsAffineOpen X A).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom nu) ≫
        (prodChartUIsAffineOpen X A).isoSpec.inv := by
    have h := Scheme.Opens.toSpecΓ_SpecMap_appLE
      ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left)
      UA[X,A] UA[X,A] hpreUA
    have h' : (prodChartUIsAffineOpen X A).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom nu) =
        (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
          UA[X,A] UA[X,A] hpreUA ≫ (prodChartUIsAffineOpen X A).isoSpec.hom := by
      simpa [nu, IsAffineOpen.isoSpec_hom] using h
    calc (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
            UA[X,A] UA[X,A] hpreUA
        = (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
            UA[X,A] UA[X,A] hpreUA ≫
            ((prodChartUIsAffineOpen X A).isoSpec.hom ≫
              (prodChartUIsAffineOpen X A).isoSpec.inv) := by
              rw [Iso.hom_inv_id, Category.comp_id]
        _ = ((actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
            UA[X,A] UA[X,A] hpreUA ≫ (prodChartUIsAffineOpen X A).isoSpec.hom) ≫
            (prodChartUIsAffineOpen X A).isoSpec.inv := by rw [Category.assoc]
        _ = ((prodChartUIsAffineOpen X A).isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom nu)) ≫
            (prodChartUIsAffineOpen X A).isoSpec.inv := by rw [← h']
        _ = (prodChartUIsAffineOpen X A).isoSpec.hom ≫
              Spec.map (CommRingCat.ofHom nu) ≫
              (prodChartUIsAffineOpen X A).isoSpec.inv := by rw [Category.assoc]
  have hUAι : UA[X,A].ι ≫
      (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left =
      (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
        UA[X,A] UA[X,A] hpreUA ≫ UA[X,A].ι :=
    (Scheme.Hom.resLE_comp_ι (f := (actMinusOne (X ⊗ PL)
      (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left) (e := hpreUA)).symm
  have hring : e.toRingHom.comp ((algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA)).comp nu) =
      (chartNuLift X Z A gam hgamJ hgam).comp
        (e.toRingHom.comp (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    change e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
        (affineBlowUpAlgebra
          ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) (nu x)) =
      chartNuLift X Z A gam hgamJ hgam
        (e (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA) x))
    rw [he (nu x), he x, hNu x]
    rw [chartNuLift_algebraMap X Z A gam hgamJ hgam]
  have hS1 : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) ≫
        Spec.map (CommRingCat.ofHom nu) =
      Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
          (affineBlowUpAlgebra
            ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA))) := by
    have hspec := congrArg Spec.map (congrArg CommRingCat.ofHom hring)
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using hspec
  have key : (chartW X Z A gamUA hγ gam e ≫
        (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) ≫ (Cn[X,Z]).blowUpπ =
      (Spec.map (CommRingCat.ofHom
          (chartNuLift X Z A gam hgamJ hgam)) ≫
        chartW X Z A gamUA hγ gam e) ≫ (Cn[X,Z]).blowUpπ := by
    let eS := Spec.map (CommRingCat.ofHom e.toRingHom)
    let algS := Spec.map (CommRingCat.ofHom (algebraMap Γ((X ⊗ PL).left, UA[X,A])
      (affineBlowUpAlgebra
        ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩) gamUA)))
    let Ls := Spec.map (CommRingCat.ofHom (chartNuLift X Z A gam hgamJ hgam))
    let inv := (prodChartUIsAffineOpen X A).isoSpec.inv
    let hom := (prodChartUIsAffineOpen X A).isoSpec.hom
    let nuS := Spec.map (CommRingCat.ofHom nu)
    let actP := (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left
    have hkey1 : (chartW X Z A gamUA hγ gam e ≫
          (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) ≫ (Cn[X,Z]).blowUpπ =
        (chartW X Z A gamUA hγ gam e ≫ (Cn[X,Z]).blowUpπ) ≫ actP := by
      rw [Category.assoc, hactπ, ← Category.assoc]
    have hS1' : eS ≫ (algS ≫ nuS) = Ls ≫ (eS ≫ algS) := hS1
    have hchartπ' : chartW X Z A gamUA hγ gam e ≫ (Cn[X,Z]).blowUpπ =
        eS ≫ (algS ≫ (inv ≫ UA[X,A].ι)) := hchartπ
    have hresLE' : (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
          UA[X,A] UA[X,A] hpreUA = hom ≫ (nuS ≫ inv) := hresLE
    have hUAι' : UA[X,A].ι ≫ actP =
        (actMinusOne (X ⊗ PL) (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
          UA[X,A] UA[X,A] hpreUA ≫ UA[X,A].ι := hUAι
    calc ((chartW X Z A gamUA hγ gam e ≫
            (actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act).left) ≫ (Cn[X,Z]).blowUpπ)
        = (chartW X Z A gamUA hγ gam e ≫ (Cn[X,Z]).blowUpπ) ≫ actP := hkey1
      _ = (eS ≫ (algS ≫ (inv ≫ UA[X,A].ι))) ≫ actP := by rw [hchartπ']
      _ = eS ≫ (algS ≫ (inv ≫ (UA[X,A].ι ≫ actP))) := by
            simp only [Category.assoc]
      _ = eS ≫ (algS ≫ (inv ≫ ((actMinusOne (X ⊗ PL)
            (projectiveLineScalingProductAction X
              (projectiveLineChartAction (k := ℂ) (index := Fin 1)))).left.resLE
              UA[X,A] UA[X,A] hpreUA ≫ UA[X,A].ι))) := by rw [hUAι']
      _ = eS ≫ (algS ≫ (inv ≫ ((hom ≫ (nuS ≫ inv)) ≫ UA[X,A].ι))) := by
            rw [hresLE']
      _ = eS ≫ (algS ≫ (nuS ≫ (inv ≫ UA[X,A].ι))) := by
            rw [show inv ≫ ((hom ≫ (nuS ≫ inv)) ≫ UA[X,A].ι) =
                nuS ≫ (inv ≫ UA[X,A].ι) from by
              rw [← Category.assoc inv (hom ≫ (nuS ≫ inv)) UA[X,A].ι]
              rw [show inv ≫ (hom ≫ (nuS ≫ inv)) = nuS ≫ inv from by
                rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]]
              rw [Category.assoc]]
      _ = (eS ≫ (algS ≫ nuS)) ≫ (inv ≫ UA[X,A].ι) := by
            rw [← Category.assoc algS nuS (inv ≫ UA[X,A].ι)]
            rw [← Category.assoc eS (algS ≫ nuS) (inv ≫ UA[X,A].ι)]
      _ = (Ls ≫ (eS ≫ algS)) ≫ (inv ≫ UA[X,A].ι) := by rw [hS1']
      _ = Ls ≫ (eS ≫ (algS ≫ (inv ≫ UA[X,A].ι))) := by
            rw [Category.assoc Ls (eS ≫ algS) (inv ≫ UA[X,A].ι)]
            rw [Category.assoc eS algS (inv ≫ UA[X,A].ι)]
      _ = Ls ≫ (chartW X Z A gamUA hγ gam e ≫ (Cn[X,Z]).blowUpπ) := by
            rw [← hchartπ']
      _ = (Ls ≫ chartW X Z A gamUA hγ gam e) ≫ (Cn[X,Z]).blowUpπ :=
            (Category.assoc Ls (chartW X Z A gamUA hγ gam e) (Cn[X,Z]).blowUpπ).symm
  exact Scheme.IdealSheafData.blowUp.hom_ext (Cn[X,Z]) _ hI _ _ rfl key.symm

end HodgeAtoms
