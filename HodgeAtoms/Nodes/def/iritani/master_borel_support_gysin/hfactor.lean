module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_family_lift
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Hironaka.Scheme.BlowUp.Glue.Global
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.Algebra.Regular.SMul

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

universe u

/-- Two lifts to a blowup of the same admissible morphism agree: uniqueness of
maps to a blowup (Stacks, Tag 0806). -/
theorem eq_of_comp_blowUpπ_eq_of_isInvertible_comap
    {Y X : Scheme.{u}} (C : X.IdealSheafData) (f : Y ⟶ X)
    (hf : (C.comap f).IsInvertible) {a b : Y ⟶ C.blowUp}
    (ha : a ≫ C.blowUpπ = f) (hb : b ≫ C.blowUpπ = f) : a = b :=
  Scheme.IdealSheafData.blowUp.hom_ext C f hf a b ha hb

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

/-- The kernel ideal of the zero slice `Z → Z × ℙ¹` is invertible: it is the
relative effective Cartier divisor of a smooth codimension-one slice. -/
theorem zeroSliceKer_isInvertible (X : Over S) (I : X.left.IdealSheafData) :
    ((slice0[X,I]).left.ker).IsInvertible := by
  haveI hsmooth1 : SmoothOfRelativeDimension 1
      (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  haveI hsm : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1 (fst Z[X,I] Pline).left :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_pullback_fst _ _ _
  haveI : IsProper (Pline).hom :=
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

/-- hfactor: the zero section `Z → Z × ℙ¹` composed with any lift of the
inclusion `Z × ℙ¹ → X × ℙ¹` to the master blowup is the centre component.
The lift is identified with the strict-transform lift of
`exceptionalCenterFamilyLift` by uniqueness of maps to a blowup, since the
centre ideal pulls back along the inclusion to the invertible zero-slice
ideal. -/
theorem zeroSlice_comp_eq_centerComponent
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (jW : Z[X,I] ⊗ Pline ⟶ masterBlowup X I)
    (hjW : jW ≫ masterBlowupBlowdown X I = J[X,I]) :
    slice0[X,I] ≫ jW = g.centerComponent := by
  obtain ⟨liftOver, hliftBd, -, hsliceLift, hcomap, -⟩ :=
    exceptionalCenterFamilyLift (X := X) (I := I) g
  have hInv : ((C[X,I]).comap (J[X,I]).left).IsInvertible := by
    rw [hcomap]
    exact zeroSliceKer_isInvertible X I
  have hEqS : jW.left ≫ eqToHom (masterBlowup_left X I) =
      liftOver.left ≫ eqToHom (masterBlowup_left X I) := by
    apply eq_of_comp_blowUpπ_eq_of_isInvertible_comap (C[X,I]) (J[X,I]).left hInv
    · calc (jW.left ≫ eqToHom (masterBlowup_left X I)) ≫ (C[X,I]).blowUpπ
          = jW.left ≫ (masterBlowupBlowdown X I).left := by
            rw [masterBlowupBlowdown_left, Category.assoc]
        _ = (J[X,I]).left := by
            have h := congrArg CommaMorphism.left hjW
            simpa using h
    · calc (liftOver.left ≫ eqToHom (masterBlowup_left X I)) ≫ (C[X,I]).blowUpπ
          = liftOver.left ≫ (masterBlowupBlowdown X I).left := by
            rw [masterBlowupBlowdown_left, Category.assoc]
        _ = (J[X,I]).left := by
            have h := congrArg CommaMorphism.left hliftBd
            simpa using h
  have hjLift : jW.left = liftOver.left := by
    calc jW.left = (jW.left ≫ eqToHom (masterBlowup_left X I)) ≫
          eqToHom (masterBlowup_left X I).symm := by simp
      _ = (liftOver.left ≫ eqToHom (masterBlowup_left X I)) ≫
          eqToHom (masterBlowup_left X I).symm := by rw [hEqS]
      _ = liftOver.left := by simp [Category.assoc]
  apply Over.OverMorphism.ext
  calc (slice0[X,I] ≫ jW).left = (slice0[X,I] ≫ liftOver).left := by
        simp only [Over.comp_left, hjLift]
    _ = g.centerComponent.left := congrArg CommaMorphism.left hsliceLift

end HodgeAtoms
