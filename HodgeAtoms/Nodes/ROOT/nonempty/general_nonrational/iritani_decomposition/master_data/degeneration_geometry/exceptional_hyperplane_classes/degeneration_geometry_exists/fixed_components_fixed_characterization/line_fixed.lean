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

/-- The second projection is equivariant for the product action. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.prod_smul_snd"]
theorem prodSmulSnd (X : Over S) :
    letI := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    (T ◁ snd X PL) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      ModObj.smul (M := T) (X := X ⊗ PL) ≫ snd X PL := by
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  have hswap : (T ◁ snd X PL) =
      CartesianMonoidalCategory.lift (fst T (X ⊗ PL)) (snd T (X ⊗ PL) ≫ snd X PL) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
    · rw [whiskerLeft_snd, CartesianMonoidalCategory.lift_snd]
  rw [hswap, projectiveLineScalingProductAction_smul,
    projectiveLineScalingProductMorphism_def, CartesianMonoidalCategory.lift_snd]

/-- A fixed map to the blowup induces a fixed map to the projective line. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.fixed_snd_comp"]
theorem fixedSndComp (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (Q : Over S) (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hf : letI := act
      MonoidalCategory.whiskerLeft T f ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T Q ≫ f) :
    MonoidalCategory.whiskerLeft T (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      snd T Q ≫ (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) := by
  letI := act
  letI := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  haveI : IsModHom T (φ[X ⊗ PL, Cn[X,Z]]) := hequiv
  have hsmul : ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫ φ[X ⊗ PL, Cn[X,Z]] =
      (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
        ModObj.smul (M := T) (X := X ⊗ PL) := by
    have h := hequiv.smul_hom
    simpa [selfLeftAction_actionHomRight] using h
  have hf' : (T ◁ f) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
      snd T Q ≫ f := hf
  calc (T ◁ (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL)) ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul
      = (T ◁ f) ≫ (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫ ((T ◁ snd X PL) ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) := by
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
    _ = (T ◁ f) ≫ (T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
          (ModObj.smul (M := T) (X := X ⊗ PL) ≫ snd X PL) := by
        rw [prodSmulSnd]
    _ = (T ◁ f) ≫ ((T ◁ φ[X ⊗ PL, Cn[X,Z]]) ≫
          ModObj.smul (M := T) (X := X ⊗ PL)) ≫ snd X PL := by
        rw [Category.assoc (T ◁ φ[X ⊗ PL, Cn[X,Z]])
          (ModObj.smul (M := T) (X := X ⊗ PL)) (snd X PL)]
    _ = (T ◁ f) ≫ (ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) ≫
          φ[X ⊗ PL, Cn[X,Z]]) ≫ snd X PL := by
        rw [← hsmul]
    _ = ((T ◁ f) ≫ ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) ≫
          φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL := by
        rw [Category.assoc, Category.assoc]
    _ = (snd T Q ≫ f) ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL := by
        rw [hf']
    _ = snd T Q ≫ (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) := by
        rw [Category.assoc]

end HodgeAtoms
