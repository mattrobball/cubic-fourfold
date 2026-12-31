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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks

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

/-- The point `-1` of the rank-one split torus over `ℂ`, as a morphism from
the monoidal unit in schemes over `Spec ℂ`. -/
noncomputable def torusPointNegOne : 𝟙_ (Over S) ⟶ T :=
  ClosedPointAction.pointsEquiv.symm (-1)

/-- The character coordinate of the point `-1` is `-1`. -/
theorem torusPointNegOne_coord :
    TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
      (ClosedPointAction.baseIso.hom ≫ torusPointNegOne) 0 = -1 :=
  ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm _

/-- The action of a `T`-object specialized at the point `-1`
(`TauCeti.translation` at `torusPointNegOne`, hom component). -/
noncomputable def actMinusOne (Y : Over S) (actY : ModObj T Y) : Y ⟶ Y :=
  letI := actY
  (TauCeti.translation Y torusPointNegOne).hom

/-- A fixed morphism is fixed by the specialized action at `-1`. -/
theorem fixedMinusOne (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (Q : Over S) (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hf : letI := act
      MonoidalCategory.whiskerLeft T f ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) =
        snd T Q ≫ f) :
    f ≫ actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act = f := by
  letI := act
  have htr : actMinusOne (Bl[X ⊗ PL, Cn[X,Z]]) act =
      (TauCeti.translation (Bl[X ⊗ PL, Cn[X,Z]]) torusPointNegOne).hom := rfl
  rw [htr, TauCeti.comp_translation_hom, Hom.smul_def]
  calc CartesianMonoidalCategory.lift (toUnit Q ≫ torusPointNegOne) f ≫
        ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])
      = CartesianMonoidalCategory.lift (toUnit Q ≫ torusPointNegOne) (𝟙 Q) ≫
          (MonoidalCategory.whiskerLeft T f ≫
            ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]])) := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
          Category.id_comp]
    _ = CartesianMonoidalCategory.lift (toUnit Q ≫ torusPointNegOne) (𝟙 Q) ≫
          (snd T Q ≫ f) := by rw [hf]
    _ = f := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- Specialization at `-1` commutes with equivariant morphisms. -/
theorem actMinusOne_comp_of_isModHom {Y ZW : Over S} (actY : ModObj T Y)
    (actZW : ModObj T ZW) {h : Y ⟶ ZW}
    (hh : letI := actY; letI := actZW; IsModHom T h) :
    actMinusOne Y actY ≫ h = h ≫ actMinusOne ZW actZW :=
  letI := actY
  letI := actZW
  TauCeti.translation_hom_comp torusPointNegOne h

end HodgeAtoms
