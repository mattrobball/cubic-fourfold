module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)

/-- hsnd: a complex point of `Z × ℙ¹` lying on the special component `X̃`
under a lift of the inclusion `Z × ℙ¹ → X × ℙ¹` to the master blowup has
`ℙ¹`-coordinate the zero endpoint. Both points lie over the zero slice in
`X × ℙ¹`, and the `ℙ¹`-coordinates agree after the blowdown. -/
theorem snd_eq_endpoint_zero_of_comp_eq_special
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (jW : Z[X,I] ⊗ Pline ⟶ masterBlowup X I)
    (hjW : jW ≫ masterBlowupBlowdown X I = J[X,I])
    (zp : ComplexPoint (Z[X,I] ⊗ Pline)) (b : ComplexPoint Bl[X,I])
    (heq : zp ≫ jW = b ≫ g.special) :
    zp ≫ snd Z[X,I] Pline = scalingActionEndpoint (B := S) (0 : Fin 2) := by
  have hjPsnd : J[X,I] ≫ snd X Pline = snd Z[X,I] Pline := by
    apply Over.OverMorphism.ext
    have h := congrArg CommaMorphism.left
      (CartesianMonoidalCategory.tensorHom_snd
        (Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
    simpa using h
  have hL : ((zp ≫ jW) ≫ masterBlowupBlowdown X I) ≫ snd X Pline =
      zp ≫ snd Z[X,I] Pline := by
    calc ((zp ≫ jW) ≫ masterBlowupBlowdown X I) ≫ snd X Pline =
          (zp ≫ (jW ≫ masterBlowupBlowdown X I)) ≫ snd X Pline := by
          simp only [Category.assoc]
      _ = (zp ≫ J[X,I]) ≫ snd X Pline := by rw [hjW]
      _ = zp ≫ snd Z[X,I] Pline := by rw [Category.assoc, hjPsnd]
  have hR : ((b ≫ g.special) ≫ masterBlowupBlowdown X I) ≫ snd X Pline =
      scalingActionEndpoint (B := S) (0 : Fin 2) := by
    rw [show ((b ≫ g.special) ≫ masterBlowupBlowdown X I) =
        b ≫ ((Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) ≫
          lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))) from by
        rw [Category.assoc, g.special_over],
      ← Category.assoc, Category.assoc, Category.assoc, lift_snd, ← Category.assoc,
      ← Category.assoc, toUnit_unique ((b ≫ (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X)) ≫
        toUnit X) (𝟙 _)]
    exact Category.id_comp _
  have h1 := congrArg (fun q => (q ≫ masterBlowupBlowdown X I) ≫ snd X Pline) heq
  rw [hL, hR] at h1
  exact h1

end HodgeAtoms
