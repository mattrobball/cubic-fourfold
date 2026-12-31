module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.strict_transform_self
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.Algebra.Regular.SMul
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import Hironaka.Scheme.BlowUpSequence.Restrict
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChern.SubbundleZeroSchemeCartier
import Hironaka.Scheme.BlowUp.FlatBaseChange
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_zero_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.action_map_smooth

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj CategoryTheory.MonoidalCategory.MonoidalLeftAction

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)
local notation "slice0[" X "," I "]" =>
  CartesianMonoidalCategory.lift (𝟙 Z[X,I])
    (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))

/-- The inclusion `Z × ℙ¹ → X × ℙ¹` lifts equivariantly to the master blowup,
taking the zero slice to the centre component; the exceptional ideal pulls
back to the zero-slice ideal. -/
@[blueprint "exceptional_center_family_lift"]
theorem exceptionalCenterFamilyLift
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∃ lift : Z[X,I] ⊗ Pline ⟶ masterBlowup X I,
      lift ≫ masterBlowupBlowdown X I = J[X,I] ∧
      (letI := projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))
       letI := g.action
       IsModHom (T).X lift) ∧
      slice0[X,I] ≫ lift = g.centerComponent ∧
      (C[X,I]).comap (J[X,I]).left = (slice0[X,I]).left.ker ∧
      (C[X,I]).exceptionalDivisor.comap
          (lift.left ≫ eqToHom (masterBlowup_left X I)) =
        (slice0[X,I]).left.ker := by
  have hjClosed : IsClosedImmersion (J[X,I]).left := by
    rw [Over.tensorHom_left]
    have e1 : (Z[X,I]).hom = (I).subschemeι ≫ (X).hom := rfl
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      (inferInstance : MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      inferInstance inferInstance e1 (Over.w (𝟙 Pline)).symm
  have hσClosed : IsClosedImmersion (slice0[X,I]).left := by
    have hSec : IsClosedImmersion
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      have hsep : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
      exact Scheme.Hom.isClosedImmersion_of_comp_eq_id _
        (by simpa using Over.w (scalingActionEndpoint (B := S) (0 : Fin 2)))
    have htens : IsClosedImmersion
        ((𝟙 Z[X,I] ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2))).left := by
      rw [Over.tensorHom_left]
      have e1 : (Z[X,I]).hom = 𝟙 (Z[X,I]).left ≫ (Z[X,I]).hom := by simp
      have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
        (inferInstance : MorphismProperty.IsMultiplicative
          @IsClosedImmersion).toIsStableUnderComposition
      exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
        inferInstance hSec e1 (Over.w _).symm
    have hsliceEq : slice0[X,I] = (ρ_ Z[X,I]).inv ≫
        (𝟙 Z[X,I] ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    haveI : IsClosedImmersion (ρ_ Z[X,I]).inv.left := by infer_instance
    haveI : IsClosedImmersion
        ((𝟙 Z[X,I] ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2))).left := htens
    rw [hsliceEq]
    exact inferInstanceAs (IsClosedImmersion
      ((ρ_ Z[X,I]).inv.left ≫
        ((𝟙 Z[X,I] ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2))).left))
  let CsubO : Over S := Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)
  let cιO : CsubO ⟶ X ⊗ Pline := Over.homMk (C[X,I]).subschemeι rfl
  let g0O : Z[X,I] ⟶ CsubO :=
    Over.homMk (masterBlowupCentreSubschemeIso X I).hom (by
      show (masterBlowupCentreSubschemeIso X I).hom ≫
          ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) = (Z[X,I]).hom
      rw [← Over.w (fst X Pline)]
      simp only [← Category.assoc]
      rw [Category.assoc (masterBlowupCentreSubschemeIso X I).hom
          (C[X,I]).subschemeι (fst X Pline).left,
        masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
      rfl)
  have hsqO : slice0[X,I] ≫ J[X,I] = g0O ≫ cιO := by
    apply CartesianMonoidalCategory.hom_ext
    · apply Over.OverMorphism.ext
      have h1 : (J[X,I]).left ≫ (fst X Pline).left =
          (fst Z[X,I] Pline).left ≫ (I).subschemeι := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_fst
            (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        exact h
      have h2 : (slice0[X,I]).left ≫ (fst Z[X,I] Pline).left = 𝟙 _ := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.lift_fst (𝟙 Z[X,I])
            (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
        simpa using h
      simp only [Over.comp_left, Category.assoc]
      rw [h1, ← Category.assoc, h2, Category.id_comp]
      exact (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X I).symm
    · apply Over.OverMorphism.ext
      have h1 : (J[X,I]).left ≫ (snd X Pline).left =
          (snd Z[X,I] Pline).left := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.tensorHom_snd
            (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
        exact h
      have h2 : (slice0[X,I]).left ≫ (snd Z[X,I] Pline).left =
          (Z[X,I]).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
        have h := congrArg CommaMorphism.left
          (CartesianMonoidalCategory.lift_snd (𝟙 Z[X,I])
            (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
        simpa using h
      simp only [Over.comp_left, Category.assoc]
      rw [h1, h2]
      exact (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I).symm
  have hc0fact : (slice0[X,I]).left ≫ (J[X,I]).left =
      (masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι := by
    have h := congrArg CommaMorphism.left hsqO
    simp only [Over.comp_left] at h
    exact h
  have hcomap : (C[X,I]).comap (J[X,I]).left = (slice0[X,I]).left.ker := by
    have hcιsnd : cιO ≫ snd X Pline =
        toUnit CsubO ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
      apply Over.OverMorphism.ext
      apply (cancel_epi (masterBlowupCentreSubschemeIso X I).hom).mp
      calc (masterBlowupCentreSubschemeIso X I).hom ≫
            (cιO ≫ snd X Pline).left
          = (I).subschemeι ≫ (X).hom ≫
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
            masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I
        _ = (masterBlowupCentreSubschemeIso X I).hom ≫
            ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) ≫
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
            rw [← Over.w (fst X Pline)]
            simp only [← Category.assoc]
            rw [Category.assoc (masterBlowupCentreSubschemeIso X I).hom
                (C[X,I]).subschemeι (fst X Pline).left,
              masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst,
              Category.assoc]
        _ = (masterBlowupCentreSubschemeIso X I).hom ≫
            (toUnit CsubO ≫ scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
            rfl
    have hfacLeft : ∀ s : PullbackCone (J[X,I]) cιO,
        (s.fst ≫ fst Z[X,I] Pline) ≫ slice0[X,I] = s.fst := by
      intro s
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.comp_id]
      · calc ((s.fst ≫ fst Z[X,I] Pline) ≫ slice0[X,I]) ≫ snd Z[X,I] Pline
            = s.fst ≫ fst Z[X,I] Pline ≫ slice0[X,I] ≫ snd Z[X,I] Pline := by
              simp only [Category.assoc]
          _ = s.fst ≫ fst Z[X,I] Pline ≫ (toUnit Z[X,I] ≫
                scalingActionEndpoint (B := S) (0 : Fin 2)) := by
              rw [CartesianMonoidalCategory.lift_snd]
          _ = s.fst ≫ toUnit (Z[X,I] ⊗ Pline) ≫
                scalingActionEndpoint (B := S) (0 : Fin 2) := by
              rw [← Category.assoc (fst Z[X,I] Pline) (toUnit Z[X,I])
                  (scalingActionEndpoint (B := S) (0 : Fin 2)),
                show fst Z[X,I] Pline ≫ toUnit Z[X,I] =
                  toUnit (Z[X,I] ⊗ Pline) from by simp]
          _ = s.snd ≫ toUnit CsubO ≫
                scalingActionEndpoint (B := S) (0 : Fin 2) := by
              rw [← Category.assoc s.fst (toUnit (Z[X,I] ⊗ Pline))
                  (scalingActionEndpoint (B := S) (0 : Fin 2)),
                show s.fst ≫ toUnit (Z[X,I] ⊗ Pline) = toUnit s.pt from
                  by simp,
                ← show s.snd ≫ toUnit CsubO = toUnit s.pt from
                  by simp,
                Category.assoc s.snd (toUnit CsubO)
                  (scalingActionEndpoint (B := S) (0 : Fin 2))]
          _ = s.snd ≫ cιO ≫ snd X Pline := by rw [hcιsnd]
          _ = s.fst ≫ J[X,I] ≫ snd X Pline := by
              rw [← Category.assoc s.snd cιO (snd X Pline),
                ← Category.assoc s.fst (J[X,I]) (snd X Pline), s.condition]
          _ = s.fst ≫ snd Z[X,I] Pline := by
              rw [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
    have hPB : IsPullback (slice0[X,I]) g0O (J[X,I]) cιO := by
      refine IsPullback.mk ⟨hsqO⟩ ⟨PullbackCone.IsLimit.mk hsqO
        (fun s => s.fst ≫ fst Z[X,I] Pline) (fun s => hfacLeft s) (fun s => ?_)
        (fun s m hm _ => ?_)⟩
      · apply Over.OverMorphism.ext
        apply (cancel_mono (C[X,I]).subschemeι).mp
        have hleft : g0O.left ≫ (C[X,I]).subschemeι =
            (slice0[X,I]).left ≫ (J[X,I]).left := by
          have h := congrArg CommaMorphism.left hsqO
          simp only [Over.comp_left] at h
          exact h.symm
        calc ((s.fst ≫ fst Z[X,I] Pline) ≫ g0O).left ≫ (C[X,I]).subschemeι
            = (s.fst ≫ fst Z[X,I] Pline).left ≫ (slice0[X,I]).left ≫
                (J[X,I]).left := by
              simp only [Over.comp_left, Category.assoc, hleft]
          _ = s.snd.left ≫ (C[X,I]).subschemeι := by
              have h1 := congrArg CommaMorphism.left (hfacLeft s)
              have h2 := congrArg CommaMorphism.left s.condition
              simp only [Over.comp_left] at h1 h2 ⊢
              rw [← Category.assoc (s.fst.left ≫ (fst Z[X,I] Pline).left)
                  (slice0[X,I]).left (J[X,I]).left, h1, h2]
              rfl
      · calc m = (m ≫ slice0[X,I]) ≫ fst Z[X,I] Pline := by
              rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
                Category.comp_id]
          _ = s.fst ≫ fst Z[X,I] Pline := by
              rw [hm]
    have hPBs : IsPullback (slice0[X,I]).left g0O.left (J[X,I]).left
        (C[X,I]).subschemeι := hPB.map (Over.forget S)
    have hker := Scheme.IdealSheafData.ker_eq_comap_of_isPullback
      (C[X,I]).subschemeι hPBs
    rw [Scheme.IdealSheafData.ker_subschemeι] at hker
    exact hker.symm
  have hInvSlice : ((slice0[X,I]).left.ker).IsInvertible := by
    haveI hsmooth1 : SmoothOfRelativeDimension 1
        (ProjectiveSpace.toBase (Fin 2) S) :=
      projective_space_smooth_relative_dimension 1
    haveI hsm : SmoothOfRelativeDimension 1 (Pline).hom :=
      projective_space_smooth_relative_dimension 1
    haveI : SmoothOfRelativeDimension 1 (fst Z[X,I] Pline).left :=
      Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst _ _ _
    haveI hproper : IsProper (Pline).hom :=
      ProjectiveSpace.toBaseProper (Fin 2) S
    haveI : IsProper (fst Z[X,I] Pline).left :=
      inferInstanceAs (IsProper (pullback.fst (Z[X,I]).hom (Pline).hom))
    have hσfst : (slice0[X,I]).left ≫ (fst Z[X,I] Pline).left = 𝟙 _ := by
      have h := congrArg CommaMorphism.left
        (CartesianMonoidalCategory.lift_fst (𝟙 Z[X,I])
          (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
      simpa using h
    have hEC := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (slice0[X,I]).left hσfst).isEffectiveCartier
    intro x
    obtain ⟨U, hxU, a, ha, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hEC x
    exact ⟨U, hxU, a, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mp ha, hUa⟩
  set Jid : (X ⊗ Pline).left.IdealSheafData := (J[X,I]).left.ker with hJid
  have hInvJ : ((C[X,I]).comap Jid.subschemeι).IsInvertible := by
    haveI : IsIso (J[X,I]).left.toImage :=
      @IsClosedImmersion.instIsIsoSchemeToImage _ _ (J[X,I]).left hjClosed
    have hfactor : Jid.subschemeι =
        (asIso (J[X,I]).left.toImage).inv ≫ (J[X,I]).left := by
      have h1 : (J[X,I]).left.toImage ≫ Jid.subschemeι = (J[X,I]).left :=
        Scheme.Hom.toImage_imageι _
      calc Jid.subschemeι
          = (asIso (J[X,I]).left.toImage).inv ≫
              (asIso (J[X,I]).left.toImage).hom ≫ Jid.subschemeι := by simp
        _ = (asIso (J[X,I]).left.toImage).inv ≫ (J[X,I]).left :=
            congrArg _ h1
    rw [hfactor, Scheme.IdealSheafData.comap_comp, hcomap]
    haveI : Flat (asIso (J[X,I]).left.toImage).inv := by infer_instance
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hInvSlice
  obtain ⟨eT, heT⟩ := centerSectionStrictTransformSelf (C[X,I]) Jid hInvJ
  haveI : IsIso (J[X,I]).left.toImage :=
    @IsClosedImmersion.instIsIsoSchemeToImage _ _ (J[X,I]).left hjClosed
  let isoZP : (Z[X,I] ⊗ Pline).left ≅ Jid.subscheme :=
    asIso (J[X,I]).left.toImage
  let liftS : (Z[X,I] ⊗ Pline).left ⟶ (C[X,I]).blowUp :=
    isoZP.hom ≫ eT.inv ≫ (Jid.strictTransform (C[X,I])).subschemeι
  have hliftOver : liftS ≫ (C[X,I]).blowUpπ = (J[X,I]).left := by
    have h2 : eT.inv ≫ (Jid.strictTransform (C[X,I])).subschemeι ≫
        (C[X,I]).blowUpπ = Jid.subschemeι := by
      rw [← heT]
      simp [← Category.assoc]
    calc liftS ≫ (C[X,I]).blowUpπ
        = isoZP.hom ≫ (eT.inv ≫ (Jid.strictTransform (C[X,I])).subschemeι ≫
            (C[X,I]).blowUpπ) := by simp [liftS, Category.assoc]
      _ = isoZP.hom ≫ Jid.subschemeι := by rw [h2]
      _ = (J[X,I]).left := Scheme.Hom.toImage_imageι _
  let liftOver : Z[X,I] ⊗ Pline ⟶ masterBlowup X I :=
    Over.homMk (liftS ≫ eqToHom (masterBlowup_left X I).symm) (by
      calc (liftS ≫ eqToHom (masterBlowup_left X I).symm) ≫ (masterBlowup X I).hom
          = liftS ≫ eqToHom (masterBlowup_left X I).symm ≫
              eqToHom (masterBlowup_left X I) ≫ (C[X,I]).blowUpπ ≫
              (X ⊗ Pline).hom := by
            rw [masterBlowup_hom, masterBlowupBlowdown_left]
            simp only [Category.assoc]
        _ = liftS ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom := by
            rw [← Category.assoc (eqToHom (masterBlowup_left X I).symm)
              (eqToHom (masterBlowup_left X I))
              ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom),
              eqToHom_trans, eqToHom_refl, Category.id_comp]
        _ = (Z[X,I] ⊗ Pline).hom := by
            rw [← Category.assoc, hliftOver]
            exact Over.w (J[X,I]))
  have hliftLeft : liftOver.left =
      liftS ≫ eqToHom (masterBlowup_left X I).symm := rfl
  have hliftBd : liftOver ≫ masterBlowupBlowdown X I = J[X,I] := by
    apply Over.OverMorphism.ext
    calc liftOver.left ≫ (masterBlowupBlowdown X I).left
        = liftS ≫ eqToHom (masterBlowup_left X I).symm ≫
            eqToHom (masterBlowup_left X I) ≫ (C[X,I]).blowUpπ := by
          rw [hliftLeft, masterBlowupBlowdown_left,
            Category.assoc liftS (eqToHom (masterBlowup_left X I).symm)
              (eqToHom (masterBlowup_left X I) ≫ (C[X,I]).blowUpπ)]
      _ = liftS ≫ (C[X,I]).blowUpπ := by
          rw [← Category.assoc (eqToHom (masterBlowup_left X I).symm)
            (eqToHom (masterBlowup_left X I)) (C[X,I]).blowUpπ,
            eqToHom_trans, eqToHom_refl, Category.id_comp]
      _ = (J[X,I]).left := hliftOver
  have hexc : (C[X,I]).exceptionalDivisor.comap
        (liftOver.left ≫ eqToHom (masterBlowup_left X I)) =
      (slice0[X,I]).left.ker := by
    have h3 : liftOver.left ≫ eqToHom (masterBlowup_left X I) = liftS := by
      simp [hliftLeft]
    rw [h3]
    show ((C[X,I]).comap (C[X,I]).blowUpπ).comap liftS = _
    rw [← Scheme.IdealSheafData.comap_comp, hliftOver, hcomap]
  refine ⟨liftOver, hliftBd, ?_, ?_, hcomap, hexc⟩
  · have hγfst : ∀ B : Over S,
        (projectiveLineScalingProductAction B
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
          fst B Pline = snd (T).X (B ⊗ Pline) ≫ fst B Pline := by
      intro B
      rw [projectiveLineScalingProductAction_smul,
        projectiveLineScalingProductMorphism_def,
        CartesianMonoidalCategory.lift_fst]
    have hγsnd : ∀ B : Over S,
        (projectiveLineScalingProductAction B
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
          snd B Pline =
        CartesianMonoidalCategory.lift (fst (T).X (B ⊗ Pline))
          (snd (T).X (B ⊗ Pline) ≫ snd B Pline) ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
      intro B
      rw [projectiveLineScalingProductAction_smul,
        projectiveLineScalingProductMorphism_def,
        CartesianMonoidalCategory.lift_snd]
    have hjh : (projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
          J[X,I] = ((T).X ◁ J[X,I]) ≫
        (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul := by
      apply CartesianMonoidalCategory.hom_ext
      · calc ((projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
              J[X,I]) ≫ fst X Pline
            = (projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                fst Z[X,I] Pline ≫
                (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) := by
              rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
          _ = ((T).X ◁ J[X,I]) ≫
                (projectiveLineScalingProductAction X
                  (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                fst X Pline := by
              rw [← Category.assoc
                  ((projectiveLineScalingProductAction Z[X,I]
                      (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul)
                  (fst Z[X,I] Pline)
                  (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X),
                hγfst, hγfst,
                ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                Category.assoc, Category.assoc,
                CartesianMonoidalCategory.tensorHom_fst]
      · have hliftcomp : ((T).X ◁ J[X,I]) ≫
            CartesianMonoidalCategory.lift (fst (T).X (X ⊗ Pline))
              (snd (T).X (X ⊗ Pline) ≫ snd X Pline) =
            CartesianMonoidalCategory.lift (fst (T).X (Z[X,I] ⊗ Pline))
              (snd (T).X (Z[X,I] ⊗ Pline) ≫ snd Z[X,I] Pline) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.whiskerLeft_fst,
              CartesianMonoidalCategory.lift_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
              ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
              Category.comp_id, CartesianMonoidalCategory.lift_snd]
        calc ((projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
              J[X,I]) ≫ snd X Pline
            = (projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                snd Z[X,I] Pline := by
              rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
                Category.comp_id]
          _ = ((T).X ◁ J[X,I]) ≫
                (projectiveLineScalingProductAction X
                  (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                snd X Pline := by
              rw [hγsnd, hγsnd,
                ← Category.assoc, hliftcomp]
    have hbd : g.action.smul ≫ masterBlowupBlowdown X I =
        ((T).X ◁ masterBlowupBlowdown X I) ≫
        (projectiveLineScalingProductAction X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul :=
      g.blowdown_equivariant.smul_hom
    have hγflat : Flat ((projectiveLineScalingProductAction Z[X,I]
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul).left := by
      letI : ModObj (T).X (Over.mk (Z[X,I] ⊗ Pline).hom) :=
        projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))
      haveI hsmooth : Smooth ((projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul).left :=
        HodgeAtoms.actionMap_smooth (Z[X,I] ⊗ Pline).hom
      infer_instance
    have hAdm : ((C[X,I]).comap
        ((projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul.left ≫
          (J[X,I]).left)).IsInvertible := by
      rw [Scheme.IdealSheafData.comap_comp, hcomap]
      haveI := hγflat
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hInvSlice
    have h3lift : liftOver.left ≫ eqToHom (masterBlowup_left X I) = liftS := by
      simp [hliftLeft]
    have hmain : (projectiveLineScalingProductAction Z[X,I]
          (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
          liftOver = ((T).X ◁ liftOver) ≫ g.action.smul := by
      apply Over.OverMorphism.ext
      have hL1 : (((projectiveLineScalingProductAction Z[X,I]
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
            liftOver).left ≫ eqToHom (masterBlowup_left X I)) ≫
            (C[X,I]).blowUpπ =
          (projectiveLineScalingProductAction Z[X,I]
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul.left ≫
            (J[X,I]).left := by
        simp only [Over.comp_left, Category.assoc]
        rw [← Category.assoc liftOver.left (eqToHom (masterBlowup_left X I))
            (C[X,I]).blowUpπ, h3lift, hliftOver]
      have hL2 : ((((T).X ◁ liftOver) ≫ g.action.smul).left ≫
            eqToHom (masterBlowup_left X I)) ≫ (C[X,I]).blowUpπ =
          (projectiveLineScalingProductAction Z[X,I]
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul.left ≫
            (J[X,I]).left := by
        have hOver : ((T).X ◁ liftOver) ≫ g.action.smul ≫
              masterBlowupBlowdown X I =
            (projectiveLineScalingProductAction Z[X,I]
              (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
              J[X,I] := by
          calc ((T).X ◁ liftOver) ≫ g.action.smul ≫ masterBlowupBlowdown X I
              = ((T).X ◁ liftOver) ≫ (((T).X ◁ masterBlowupBlowdown X I) ≫
                  (projectiveLineScalingProductAction X
                    (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul) := by
                rw [hbd]
            _ = ((T).X ◁ J[X,I]) ≫
                  (projectiveLineScalingProductAction X
                    (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul := by
                rw [← Category.assoc,
                  ← CategoryTheory.MonoidalCategory.whiskerLeft_comp, hliftBd]
            _ = (projectiveLineScalingProductAction Z[X,I]
                  (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                  J[X,I] := hjh.symm
        calc ((((T).X ◁ liftOver) ≫ g.action.smul).left ≫
                eqToHom (masterBlowup_left X I)) ≫ (C[X,I]).blowUpπ
            = (((T).X ◁ liftOver) ≫ g.action.smul ≫
                masterBlowupBlowdown X I).left := by
              simp only [Over.comp_left, masterBlowupBlowdown_left,
                Category.assoc]
          _ = (projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul.left ≫
                (J[X,I]).left :=
              congrArg CommaMorphism.left hOver
      have hEqS := Scheme.IdealSheafData.blowUp.hom_ext (C[X,I]) _ hAdm _ _ hL1 hL2
      calc ((projectiveLineScalingProductAction Z[X,I]
              (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
              liftOver).left
          = (((projectiveLineScalingProductAction Z[X,I]
                (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul ≫
                liftOver).left ≫ eqToHom (masterBlowup_left X I)) ≫
              eqToHom (masterBlowup_left X I).symm := by simp
        _ = ((((T).X ◁ liftOver) ≫ g.action.smul).left ≫
                eqToHom (masterBlowup_left X I)) ≫
              eqToHom (masterBlowup_left X I).symm := by rw [hEqS]
        _ = (((T).X ◁ liftOver) ≫ g.action.smul).left := by
            simp [Category.assoc]
    letI : ModObj (T).X (Z[X,I] ⊗ Pline) :=
      projectiveLineScalingProductAction Z[X,I]
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : ModObj (T).X (masterBlowup X I) := g.action
    exact ⟨hmain⟩
  · have h3lift : liftOver.left ≫ eqToHom (masterBlowup_left X I) = liftS := by
      simp [hliftLeft]
    have hexcS : (C[X,I]).exceptionalDivisor.comap liftS =
        (slice0[X,I]).left.ker := by
      rw [← h3lift]
      exact hexc
    have hliftSClosed : IsClosedImmersion liftS :=
      inferInstanceAs (IsClosedImmersion
        (isoZP.hom ≫ eT.inv ≫ (Jid.strictTransform (C[X,I])).subschemeι))
    have hmscheme := exceptionalCenterZeroSlice g liftS hliftOver hcomap hexcS
      hjClosed hσClosed eT heT hc0fact hliftSClosed
      ⟨isoZP.hom ≫ eT.inv, by
        show isoZP.hom ≫ eT.inv ≫ (Jid.strictTransform (C[X,I])).subschemeι =
          (isoZP.hom ≫ eT.inv) ≫ (Jid.strictTransform (C[X,I])).subschemeι
        rw [Category.assoc]⟩
    apply Over.OverMorphism.ext
    calc (slice0[X,I] ≫ liftOver).left
        = ((slice0[X,I]).left ≫ liftS) ≫
            eqToHom (masterBlowup_left X I).symm := by
          simp [hliftLeft, Category.assoc]
      _ = (g.centerComponent.left ≫ eqToHom (masterBlowup_left X I)) ≫
            eqToHom (masterBlowup_left X I).symm := by rw [hmscheme]
      _ = g.centerComponent.left := by simp [Category.assoc]

end HodgeAtoms
