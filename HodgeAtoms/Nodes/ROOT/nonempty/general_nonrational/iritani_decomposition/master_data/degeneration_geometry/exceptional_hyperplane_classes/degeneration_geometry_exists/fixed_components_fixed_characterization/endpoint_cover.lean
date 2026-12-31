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
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.fixed_locally_endpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.line_fixed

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

/-- A fixed map to the deformation blowup lies over a constant endpoint slice
on each member of an open cover of the source: composing with the blowdown
and the first projection to `X` gives the map to `X` on each piece. -/
@[blueprint "degeneration_fixed_components_fixed_characterization.fixed_endpoint_cover"]
theorem fixedEndpointCover (X : Over S) (Z : X.left.IdealSheafData)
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
    ∃ 𝒰 : Scheme.OpenCover.{0} Q.left, ∀ j : 𝒰.I₀, ∃ (i : Fin 2)
      (g : Over.mk (𝒰.f j ≫ Q.hom) ⟶ X),
      (Over.homMk (𝒰.f j) rfl ≫ f) ≫ φ[X ⊗ PL, Cn[X,Z]] =
        g ≫ slice[X, scalingActionEndpoint (B := S) i] := by
  have hf' : MonoidalCategory.whiskerLeft T (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      snd T Q ≫ (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) :=
    fixedSndComp X Z act hequiv Q f hf
  obtain ⟨𝒰, h𝒰⟩ := fixedProjectiveLine_locally_endpoint Q
    (f ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ snd X PL) hf'
  refine ⟨𝒰, fun j => ?_⟩
  obtain ⟨i, hi⟩ := h𝒰 j
  set g : Over.mk (𝒰.f j ≫ Q.hom) ⟶ X :=
    (Over.homMk (𝒰.f j) rfl ≫ f) ≫ φ[X ⊗ PL, Cn[X,Z]] ≫ fst X PL with hgdef
  refine ⟨i, g, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp only [hgdef, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
    apply Over.OverMorphism.ext
    have hg : g.left ≫ X.hom = 𝒰.f j ≫ Q.hom := by
      have h1 := Over.w f
      have h2 := Over.w (fst X PL)
      rw [hgdef]
      simp only [Over.comp_left]
      calc 𝒰.f j ≫ f.left ≫ (Cn[X,Z]).blowUpπ ≫ (fst X PL).left ≫ X.hom
          = 𝒰.f j ≫ (f.left ≫ ((Cn[X,Z]).blowUpπ ≫ (X ⊗ PL).hom)) := by
            rw [h2]
        _ = 𝒰.f j ≫ Q.hom := congrArg _ h1
    simp only [Over.comp_left, Over.toUnit_left, Over.homMk_left] at hi ⊢
    rw [hi, ← Category.assoc]
    exact congrArg (· ≫ (scalingActionEndpoint (B := S) i).left) hg.symm

end HodgeAtoms
