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
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)

/-- The map `Z × ℙ¹ → X × ℙ¹` induced by the closed immersion `Z → X` is a
closed immersion, being the base change of `Z → X` along the first projection. -/
theorem tensorSubIsClosedImmersion (X : Over S) (Z : X.left.IdealSheafData) :
    IsClosedImmersion
      (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) := by
  exact MorphismProperty.of_isPullback
    (IsPullback.pullback_map_fst (f := 𝟙 S) (pX := X.hom) (pY := (PL).hom)
      (pX' := (Zov[X,Z]).hom) (pY' := (PL).hom) (iX := Z.subschemeι)
      (iY := 𝟙 (PL).left) (by simp) IsPullback.of_id_snd).flip inferInstance

/-- The tensor map `Z × ℙ¹ → X × ℙ¹` is equivariant for the product scaling
actions on the two products. -/
theorem tensorSubEquivariant (X : Over S) (Z : X.left.IdealSheafData) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI := projectiveLineScalingProductAction (Zov[X,Z])
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    (T ◁ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) ≫
        ModObj.smul (M := T) (X := X ⊗ PL) =
      ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) ≫
        ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL) := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI := projectiveLineScalingProductAction (Zov[X,Z])
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hsmulX : (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul =
      projectiveLineScalingProductMorphism X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)) :=
    projectiveLineScalingProductAction_smul X _
  have hsmulZ : (projectiveLineScalingProductAction (Zov[X,Z])
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul =
      projectiveLineScalingProductMorphism (Zov[X,Z])
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)) :=
    projectiveLineScalingProductAction_smul (Zov[X,Z]) _
  have hswap : (T ◁ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) ≫
        CartesianMonoidalCategory.lift (fst T (X ⊗ PL)) (snd T (X ⊗ PL) ≫ snd X PL) =
      CartesianMonoidalCategory.lift (fst T (Zov[X,Z] ⊗ PL))
        (snd T (Zov[X,Z] ⊗ PL) ≫ snd (Zov[X,Z]) PL) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerLeft_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        whiskerLeft_snd, Category.assoc, CartesianMonoidalCategory.lift_snd,
        tensorHom_snd, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · calc ((T ◁ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) ≫
          ModObj.smul (M := T) (X := X ⊗ PL)) ≫ fst X PL
        = (T ◁ ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) ≫
            (snd T (X ⊗ PL) ≫ fst X PL) := by
          rw [Category.assoc, hsmulX, projectiveLineScalingProductMorphism_def,
            CartesianMonoidalCategory.lift_fst]
      _ = snd T (Zov[X,Z] ⊗ PL) ≫
            (fst (Zov[X,Z]) PL ≫ (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X)) := by
          rw [← Category.assoc, whiskerLeft_snd, Category.assoc, tensorHom_fst]
      _ = (ModObj.smul (M := T) (X := (Zov[X,Z] ⊗ PL)) ≫
            ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL)) ≫ fst X PL := by
          rw [Category.assoc, tensorHom_fst, ← Category.assoc, hsmulZ,
            projectiveLineScalingProductMorphism_def, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst]
  · simp only [Category.assoc, hsmulX, hsmulZ, projectiveLineScalingProductMorphism_def,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
      tensorHom_fst, tensorHom_snd, whiskerLeft_snd, whiskerLeft_fst,
      Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hswap]

/-- The master centre pulled back along `Z × ℙ¹ → X × ℙ¹` is the kernel of the
zero section `Z → Z × ℙ¹`. -/
theorem masterCentreComapTensor (X : Over S) (Z : X.left.IdealSheafData) :
    (Cn[X,Z]).comap (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) =
      (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker := by
  haveI : IsClosedImmersion
      (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) :=
    tensorSubIsClosedImmersion X Z
  have hv_eq : (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left ≫
        (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
    have hOver : slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)] ≫
          ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL) =
        (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ≫
          slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.id_comp, Category.assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · simp only [Category.assoc, tensorHom_snd, CartesianMonoidalCategory.lift_snd,
          Category.comp_id]
        rw [← Category.assoc]
        have hterm : CartesianMonoidalCategory.toUnit (Zov[X,Z]) =
            (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ≫
              CartesianMonoidalCategory.toUnit X :=
          Subsingleton.elim _ _
        exact congrArg (· ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) hterm
    exact congrArg CommaMorphism.left hOver
  have hkerCn : (Z.subschemeι ≫
        (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left).ker = Cn[X,Z] := by
    have hf : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.fst X.hom (PL).hom = Z.subschemeι := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X Z
    have hs : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι ≫
        pullback.snd X.hom (PL).hom =
        Z.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
      simpa using masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X Z
    have hA : (masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι =
        Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hf, (sliceEndpointFstSnd X (0 : Fin 2)).1,
          Category.comp_id]
      · simp only [Category.assoc, hs, (sliceEndpointFstSnd X (0 : Fin 2)).2]
    calc (Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left).ker
        = ((masterBlowupCentreSubschemeIso X Z).hom ≫ (Cn[X,Z]).subschemeι).ker := by
          rw [hA]
      _ = (Cn[X,Z]).subschemeι.ker := Scheme.Hom.ker_comp_of_isIso _ _
      _ = Cn[X,Z] := Scheme.IdealSheafData.ker_subschemeι _
  have step1 : (Cn[X,Z]).comap
        (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) =
      (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker := by
    have h2 := Scheme.Hom.comap_ker_comp_of_isClosedImmersion
      (slice[Zov[X,Z], scalingActionEndpoint (B := S) (0 : Fin 2)]).left
      (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left)
    rw [hv_eq, hkerCn] at h2
    exact h2
  rw [masterCentreEqSup, Scheme.IdealSheafData.comap_sup] at step1
  have ht : (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) ≫
        pullback.fst X.hom (PL).hom =
      pullback.fst (Zov[X,Z]).hom (PL).hom ≫ Z.subschemeι :=
    congrArg CommaMorphism.left
      (tensorHom_fst (Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) (𝟙 PL))
  have hbot : ((Z.comap (pullback.fst X.hom (PL).hom))).comap
        (((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left) = ⊥ := by
    rw [← Scheme.IdealSheafData.comap_comp, ht, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_subschemeι_eq_bot, Scheme.IdealSheafData.comap_bot]
  rw [masterCentreEqSup, Scheme.IdealSheafData.comap_sup, hbot, bot_sup_eq]
  rw [hbot, bot_sup_eq] at step1
  exact step1

end HodgeAtoms
