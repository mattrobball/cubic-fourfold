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
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_infty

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

/-- The strict transform lift is fixed by any equivariant torus action on the
blowup. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.sp_fixed"]
theorem spFixed (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) :
    letI := act
    MonoidalCategory.whiskerLeft T sp ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
      snd T (Bl[X,Z]) ≫ sp := by
  letI := act
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  haveI : IsModHom T (φ[X ⊗ PL, Cn[X,Z]]) := hequiv
  haveI hfg : AddGroup.FG (Fin 1 →₀ ℤ) :=
    Module.Finite.iff_addGroup_fg.mp inferInstance
  haveI hsm : Smooth (T).hom :=
    TauCeti.GroupScheme.IsSplitTorus.smooth
      (TauCeti.GroupScheme.isSplitTorus_iff.mpr
        ⟨(Fin 1 →₀ ℤ), inferInstance, inferInstance, inferInstance,
          ⟨(TauCeti.GroupScheme.diagonalizableSpecIso (Fin 1 →₀ ℤ) ℂ).symm⟩⟩)
  haveI hflatT : AlgebraicGeometry.Flat (T).hom := inferInstance
  haveI hflatSnd : AlgebraicGeometry.Flat (snd T (Bl[X,Z])).left := by
    rw [Over.snd_left]
    infer_instance
  have hsmul : ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫ φ[X ⊗ PL, Cn[X,Z]] =
      (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
        ModObj.smul (M := T) (X := X ⊗ PL) := by
    have h := hequiv.smul_hom
    simpa [selfLeftAction_actionHomRight] using h
  have hfact : (T ◁ sp) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫
        φ[X ⊗ PL, Cn[X,Z]] =
      snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) := by
    calc (T ◁ sp) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫
          φ[X ⊗ PL, Cn[X,Z]]
        = (T ◁ sp) ≫ ((T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
            ModObj.smul (M := T) (X := X ⊗ PL)) := by
          rw [hsmul]
      _ = (T ◁ (sp ≫ φ[X ⊗ PL, Cn[X,Z]])) ≫ ModObj.smul (M := T) (X := X ⊗ PL) := by
          rw [← Category.assoc, ← whiskerLeft_comp]
      _ = (T ◁ (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])) ≫
            ModObj.smul (M := T) (X := X ⊗ PL) := by
          rw [hspφ]
      _ = (T ◁ φ[X,Z]) ≫ ((T ◁ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) ≫
            ModObj.smul (M := T) (X := X ⊗ PL)) := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = (T ◁ φ[X,Z]) ≫ (snd T X ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) := by
          rw [prodSmulSliceEndpoint]
      _ = ((T ◁ φ[X,Z]) ≫ snd T X) ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := by
          rw [← Category.assoc]
      _ = (snd T (Bl[X,Z]) ≫ φ[X,Z]) ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)] := by
          rw [whiskerLeft_snd]
      _ = snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) := by
          rw [Category.assoc]
  have hfI : (Cn[X,Z].comap
      ((snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])).left)).IsInvertible := by
    have e1 : Cn[X,Z].comap
          ((φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left) =
        Z.exceptionalDivisor :=
      masterCentreComapBlowUpSliceZero X Z
    have e : Cn[X,Z].comap
          ((snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫
            slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])).left) =
        Z.exceptionalDivisor.comap (snd T (Bl[X,Z])).left := by
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, e1]
    rw [e]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π Z)
  have e1 : ((T ◁ sp) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left ≫
        (Cn[X,Z]).blowUpπ =
      (snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])).left :=
    congrArg CommaMorphism.left hfact
  have e2 : (snd T (Bl[X,Z]) ≫ sp).left ≫ (Cn[X,Z]).blowUpπ =
      (snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫
        slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)])).left := by
    have h : (snd T (Bl[X,Z]) ≫ sp) ≫ φ[X ⊗ PL, Cn[X,Z]] =
        snd T (Bl[X,Z]) ≫ (φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) := by
      rw [Category.assoc, hspφ]
    have h2 := congrArg CommaMorphism.left h
    simpa using h2
  apply Over.OverMorphism.ext
  show ((T ◁ sp) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])).left =
    (snd T (Bl[X,Z]) ≫ sp).left
  exact Scheme.IdealSheafData.blowUp.hom_ext Cn[X,Z] _ hfI _ _ e1 e2

end HodgeAtoms
