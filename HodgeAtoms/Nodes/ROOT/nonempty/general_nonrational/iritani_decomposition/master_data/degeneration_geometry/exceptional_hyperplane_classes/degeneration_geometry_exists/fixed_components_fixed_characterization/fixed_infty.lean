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
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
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
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)

/-- The product action on `X × ℙ¹` fixes each endpoint slice. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_smul_slice_endpoint"]
theorem prodSmulSliceEndpoint (X : Over S) (i : Fin 2) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    (T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫ ModObj.smul (M := T) (X := X ⊗ PL) =
      snd T X ≫ slice[X, scalingActionEndpoint (B := S) i] := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hsmul : (projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul =
      projectiveLineScalingProductMorphism X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)) :=
    projectiveLineScalingProductAction_smul X _
  have hchart : (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) :=
    projectiveLineChartAction_smul
  apply CartesianMonoidalCategory.hom_ext
  · calc ((T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫
          ModObj.smul (M := T) (X := X ⊗ PL)) ≫ fst X PL
        = (T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫ (snd T (X ⊗ PL) ≫ fst X PL) := by
          rw [Category.assoc, hsmul, projectiveLineScalingProductMorphism_def,
            CartesianMonoidalCategory.lift_fst]
      _ = snd T X ≫ slice[X, scalingActionEndpoint (B := S) i] ≫ fst X PL := by
          rw [← Category.assoc, whiskerLeft_snd, Category.assoc]
      _ = (snd T X ≫ slice[X, scalingActionEndpoint (B := S) i]) ≫ fst X PL := by
          rw [← Category.assoc]
  · have hswap : (T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫
        CartesianMonoidalCategory.lift (fst T (X ⊗ PL))
          (snd T (X ⊗ PL) ≫ snd X PL) =
        T ◁ (toUnit X ≫ scalingActionEndpoint (B := S) i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          whiskerLeft_snd, Category.assoc, CartesianMonoidalCategory.lift_snd,
          whiskerLeft_snd]
    calc ((T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫
          ModObj.smul (M := T) (X := X ⊗ PL)) ≫ snd X PL
        = (T ◁ slice[X, scalingActionEndpoint (B := S) i]) ≫
            (CartesianMonoidalCategory.lift (fst T (X ⊗ PL))
              (snd T (X ⊗ PL) ≫ snd X PL) ≫
              (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) := by
          rw [Category.assoc, hsmul, projectiveLineScalingProductMorphism_def,
            CartesianMonoidalCategory.lift_snd]
      _ = (T ◁ (toUnit X ≫ scalingActionEndpoint (B := S) i)) ≫
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
          rw [← Category.assoc, hswap]
      _ = (T ◁ toUnit X) ≫ ((T ◁ scalingActionEndpoint (B := S) i) ≫
            (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = (T ◁ toUnit X) ≫ (snd T (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) i) := by
          rw [hchart, scalingActionEndpoint_fixed]
      _ = ((T ◁ toUnit X) ≫ snd T (𝟙_ (Over S))) ≫ scalingActionEndpoint (B := S) i := by
          rw [← Category.assoc]
      _ = (snd T X ≫ toUnit X) ≫ scalingActionEndpoint (B := S) i := by
          rw [whiskerLeft_snd]
      _ = snd T X ≫ (toUnit X ≫ scalingActionEndpoint (B := S) i) := by
          rw [Category.assoc]
      _ = (snd T X ≫ slice[X, scalingActionEndpoint (B := S) i]) ≫ snd X PL := by
          rw [Category.assoc, CartesianMonoidalCategory.lift_snd]

/-- A map to the deformation blowup over the infinity slice factors uniquely
through the infinity lift. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.infty_factor"]
theorem inftyFactor (X : Over S) (Z : X.left.IdealSheafData)
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)])
    (Q : Over S) (g : Q ⟶ X) (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hf : f ≫ φ[X ⊗ PL, Cn[X,Z]] =
      g ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]) :
    f = g ≫ inf := by
  have hfI : (Cn[X,Z].comap ((g ≫
        slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left)).IsInvertible := by
    have e : Cn[X,Z].comap ((g ≫
          slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left) =
        (Cn[X,Z].comap
          (slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left).comap g.left := by
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    rw [e, masterCentreComapInfty]
    simpa using (Scheme.IdealSheafData.isInvertible_top (X := Q.left))
  have e1 : f.left ≫ (Cn[X,Z]).blowUpπ =
      (g ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left := by
    have h := congrArg CommaMorphism.left hf
    simpa using h
  have e2 : (g ≫ inf).left ≫ (Cn[X,Z]).blowUpπ =
      (g ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left := by
    have h : (g ≫ inf) ≫ φ[X ⊗ PL, Cn[X,Z]] =
        g ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] := by
      rw [Category.assoc, hinfφ]
    have h2 := congrArg CommaMorphism.left h
    simpa using h2
  apply Over.OverMorphism.ext
  show f.left = (g ≫ inf).left
  rw [Over.comp_left]
  exact Scheme.IdealSheafData.blowUp.hom_ext Cn[X,Z] _ hfI f.left (g ≫ inf).left e1 e2

/-- The infinity lift is fixed by any equivariant torus action on the blowup. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.infty_fixed"]
theorem inftyFixed (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]) :
    letI := act
    MonoidalCategory.whiskerLeft T inf ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
      snd T X ≫ inf := by
  letI := act
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  haveI : IsModHom T (φ[X ⊗ PL, Cn[X,Z]]) := hequiv
  have hsmul : ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫ φ[X ⊗ PL, Cn[X,Z]] =
      (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
        ModObj.smul (M := T) (X := X ⊗ PL) := by
    have h := hequiv.smul_hom
    simpa [selfLeftAction_actionHomRight] using h
  have hfact : (T ◁ inf) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫
        φ[X ⊗ PL, Cn[X,Z]] =
      snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] := by
    rw [hsmul, ← Category.assoc, ← whiskerLeft_comp, hinfφ]
    exact prodSmulSliceEndpoint X (1 : Fin 2)
  have hfI : (Cn[X,Z].comap
      ((snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left)).IsInvertible := by
    have e : Cn[X,Z].comap
          ((snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left) =
        (Cn[X,Z].comap
          (slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left).comap
          (snd T X).left := by
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    rw [e, masterCentreComapInfty]
    simpa using (Scheme.IdealSheafData.isInvertible_top (X := (T ⊗ X).left))
  have e1 : ((T ◁ inf) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫
        (Cn[X,Z]).blowUpπ =
      (snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left := by
    exact congrArg CommaMorphism.left hfact
  have e2 : (snd T X ≫ inf).left ≫ (Cn[X,Z]).blowUpπ =
      (snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)]).left := by
    have h : (snd T X ≫ inf) ≫ φ[X ⊗ PL, Cn[X,Z]] =
        snd T X ≫ slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)] := by
      rw [Category.assoc, hinfφ]
    have h2 := congrArg CommaMorphism.left h
    simpa using h2
  apply Over.OverMorphism.ext
  show ((T ◁ inf) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left =
    (snd T X ≫ inf).left
  exact Scheme.IdealSheafData.blowUp.hom_ext Cn[X,Z] _ hfI _ _ e1 e2

end HodgeAtoms
