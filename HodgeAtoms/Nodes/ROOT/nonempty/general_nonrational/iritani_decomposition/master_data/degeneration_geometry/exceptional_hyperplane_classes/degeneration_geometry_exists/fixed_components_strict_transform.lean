module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import Hironaka.Scheme.BlowUp.ProductCenter
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibre.RationalTailExceptional

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)


/-- The strict transform of the zero slice `X × {0}` in the deformation blowup
`W = Bl_{Z × {0}}(X × ℙ¹)` is the blow-up `X̃ = Bl_Z X`: the centre pulls back
along the zero slice to `Z`, so the blow-up of `X` along `Z` is the strict
transform, the exceptional divisor pulls back to the exceptional divisor of
`X̃`, and the blowdown compatibility holds. -/
@[blueprint "degeneration_fixed_components_strict_transform"]
theorem degenerationFixedComponents_strictTransform
    (X : Over S) (Z : X.left.IdealSheafData) :
    ∃ (st : Z.blowUp ≅ ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
        (Cn[X,Z])).subscheme)
      (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]]),
      sp.left = st.hom ≫
        ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.strictTransform
          (Cn[X,Z])).subschemeι ∧
      (Cn[X,Z]).exceptionalDivisor.comap sp.left = Z.exceptionalDivisor ∧
      sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
        φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := by
  set sliceX : X.left ⟶ (X ⊗ PL).left :=
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left with hsliceXdef
  have hslice_fst : sliceX ≫ pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom = 𝟙 X.left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ fst X PL = 𝟙 X)
    simpa [hsliceXdef] using h
  have hslice_snd : sliceX ≫ pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
      X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_snd (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] ≫ snd X PL =
          toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    simpa [hsliceXdef] using h
  have hw : sliceX ≫ (X ⊗ PL).hom = X.hom := by
    simpa [hsliceXdef] using congrArg CommaMorphism.left
      (Over.w (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]))
  -- The centre is the kernel of `Z → X` followed by the zero slice.
  have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
      Z.subschemeι ≫ sliceX := by
    have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.fst X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom = Z.subschemeι := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
    have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.snd X.hom (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom =
        Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
    apply pullback.hom_ext
    · simp only [Category.assoc, hf, hslice_fst, Category.comp_id]
    · simp only [Category.assoc, hs, hslice_snd]
  have hkerCn : (Z.subschemeι ≫ sliceX).ker = Cn[X,Z] := by
    calc (Z.subschemeι ≫ sliceX).ker
        = ((masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι).ker := by
          rw [hA]
      _ = (Cn[X,Z]).subschemeι.ker := Scheme.Hom.ker_comp_of_isIso _ _
      _ = Cn[X,Z] := Scheme.IdealSheafData.ker_subschemeι _
  haveI : IsSeparated (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsSeparated (pullback.fst X.hom
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) := inferInstance
  haveI : IsClosedImmersion sliceX :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id sliceX hslice_fst
  -- The centre restricts along the zero slice to `Z` itself.
  have hCnSlice : (Cn[X,Z]).comap sliceX = Z := by
    rw [← hkerCn, Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_comp,
      Scheme.IdealSheafData.ker_subschemeι]
  -- Identify `X` with the zero-slice subscheme.
  haveI : IsIso sliceX.toImage :=
    @IsClosedImmersion.instIsIsoSchemeToImage _ _ sliceX inferInstance
  set eX : X.left ≅ (sliceX.ker).subscheme := asIso sliceX.toImage with heXdef
  have heXhom : eX.hom ≫ (sliceX.ker).subschemeι = sliceX := by
    rw [heXdef]
    exact Scheme.Hom.toImage_imageι sliceX
  -- On the slice, the centre `Cn` is the original ideal `Z`.
  have hcenter : Z.comap eX.inv = (Cn[X,Z]).comap (sliceX.ker).subschemeι := by
    have key : (Z.comap eX.inv).comap eX.hom =
        ((Cn[X,Z]).comap (sliceX.ker).subschemeι).comap eX.hom := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Iso.hom_inv_id, Scheme.IdealSheafData.comap_id, heXhom, hCnSlice]
    have h2 := congrArg (fun I => I.comap eX.inv) key
    simp only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, Iso.hom_inv_id,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      Scheme.IdealSheafData.comap_id] at h2
    exact h2
  have hblow : IsBlowUp ((Cn[X,Z]).comap (sliceX.ker).subschemeι)
      (Z.blowUpπ ≫ eX.hom) := by
    rw [← hcenter]
    exact IsBlowUp.comp_iso (Scheme.IdealSheafData.blowUp.isBlowUp (I := Z)) eX
  obtain ⟨eSt, heSt⟩ := exists_iso_strictTransform_subscheme
    (Scheme.IdealSheafData.blowUp.isBlowUp (I := Cn[X,Z])) hblow
  have hmap : (eSt.hom ≫ ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι) ≫
        (Cn[X,Z]).blowUpπ = Z.blowUpπ ≫ sliceX := by
    calc (eSt.hom ≫ ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι) ≫
          (Cn[X,Z]).blowUpπ
        = eSt.hom ≫ (((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι ≫
            (Cn[X,Z]).blowUpπ) := Category.assoc _ _ _
      _ = (Z.blowUpπ ≫ eX.hom) ≫ (sliceX.ker).subschemeι := heSt
      _ = Z.blowUpπ ≫ (eX.hom ≫ (sliceX.ker).subschemeι) := Category.assoc _ _ _
      _ = Z.blowUpπ ≫ sliceX := by rw [heXhom]
  refine ⟨eSt, Over.homMk
    (eSt.hom ≫ ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι) ?_, rfl, ?_, ?_⟩
  · show (eSt.hom ≫ ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι) ≫
        ((Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom) = Z.blowUpπ ≫ X.hom
    rw [← Category.assoc, hmap, Category.assoc, hw]
  · calc (Cn[X,Z]).exceptionalDivisor.comap
          (eSt.hom ≫ ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι)
        = (Cn[X,Z]).comap ((eSt.hom ≫
            ((sliceX.ker).strictTransform (Cn[X,Z])).subschemeι) ≫
            (Cn[X,Z]).blowUpπ) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = (Cn[X,Z]).comap (Z.blowUpπ ≫ sliceX) := by rw [hmap]
      _ = ((Cn[X,Z]).comap sliceX).comap Z.blowUpπ :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = Z.comap Z.blowUpπ := by rw [hCnSlice]
      _ = Z.exceptionalDivisor := rfl
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left]
    exact hmap

end HodgeAtoms
