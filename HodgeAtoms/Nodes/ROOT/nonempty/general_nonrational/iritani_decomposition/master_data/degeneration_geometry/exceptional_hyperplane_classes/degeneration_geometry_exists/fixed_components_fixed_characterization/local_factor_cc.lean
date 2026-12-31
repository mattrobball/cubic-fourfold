module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_strict_transform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_strict_transform
import TauCeti.CategoryTheory.Comma.Over
import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap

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

/-- The kernel of the product map `Z × ℙ¹ ⟶ X × ℙ¹` is `Z` pulled back along the first
projection. -/
theorem tensorSub_ker_eq (X : Over S) (Z : X.left.IdealSheafData) :
    ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker =
      Z.comap (pullback.fst X.hom (PL).hom) := by
  let gO : Zov[X,Z] ⟶ X := Over.homMk Z.subschemeι rfl
  haveI : IsClosedImmersion gO.left := by
    change IsClosedImmersion Z.subschemeι
    infer_instance
  have hpb := CategoryTheory.Over.isPullback_pullback_map_left (PL).hom gO
  have htop : ((Over.pullback (PL).hom).map gO).left =
      (gO ⊗ₘ 𝟙 PL).left := by
    apply pullback.hom_ext
    · -- projection to X
      have h1 : ((Over.pullback (PL).hom).map gO).left ≫
          pullback.fst X.hom (PL).hom =
          pullback.fst (Zov[X,Z]).hom (PL).hom ≫ gO.left := by
        simp [CategoryTheory.Over.pullback_map_left]
      have h2 : (gO ⊗ₘ 𝟙 PL).left ≫ pullback.fst X.hom (PL).hom =
          pullback.fst (Zov[X,Z]).hom (PL).hom ≫ gO.left := by
        simpa using CategoryTheory.Over.tensorHom_left_fst X.hom (PL).hom gO (𝟙 PL)
      rw [h1, h2]
    · -- projection to ℙ¹
      have h1 : ((Over.pullback (PL).hom).map gO).left ≫
          pullback.snd X.hom (PL).hom =
          pullback.snd (Zov[X,Z]).hom (PL).hom := by
        simp [CategoryTheory.Over.pullback_map_left]
      have h2 : (gO ⊗ₘ 𝟙 PL).left ≫ pullback.snd X.hom (PL).hom =
          pullback.snd (Zov[X,Z]).hom (PL).hom := by
        simpa using CategoryTheory.Over.tensorHom_left_snd X.hom (PL).hom gO (𝟙 PL)
      rw [h1, h2]
  have hker := Scheme.IdealSheafData.ker_eq_comap_of_isPullback gO.left hpb
  rw [htop] at hker
  rw [show gO.left = Z.subschemeι from rfl, Scheme.IdealSheafData.ker_subschemeι] at hker
  exact hker

/-- The strict transform piece `sp` of the deformation blowup has kernel equal to the
strict transform of the zero-slice ideal. -/
theorem sp_ker_eq (X : Over S) (Z : X.left.IdealSheafData)
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) :
    sp.left.ker = ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker).strictTransform
      (Cn[X,Z]) := by
  obtain ⟨st, sp0, hsp0left, hexc0, hsp0φ⟩ :=
    degenerationFixedComponents_strictTransform X Z
  have hfI : ((Cn[X,Z]).comap
      ((φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)).IsInvertible := by
    have e1 : (Cn[X,Z]).comap
          ((φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
        Z.exceptionalDivisor := by
      show (Cn[X,Z]).comap (Z.blowUpπ ≫
        (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) = _
      exact masterCentreComapBlowUpSliceZero X Z
    rw [e1]
    exact Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z
  have e1 : sp.left ≫ (Cn[X,Z]).blowUpπ =
      (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have h := congrArg CommaMorphism.left hspφ
    simpa using h
  have e2 : sp0.left ≫ (Cn[X,Z]).blowUpπ =
      (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have h := congrArg CommaMorphism.left hsp0φ
    simpa using h
  have hsp_eq : sp = sp0 := by
    apply Over.OverMorphism.ext
    show sp.left = sp0.left
    exact Scheme.IdealSheafData.blowUp.hom_ext (Cn[X,Z]) _ hfI _ _ e1 e2
  subst hsp_eq
  rw [hsp0left]
  rw [Scheme.Hom.ker_comp_of_isIso st.hom]
  exact Scheme.IdealSheafData.ker_subschemeι _

end HodgeAtoms
