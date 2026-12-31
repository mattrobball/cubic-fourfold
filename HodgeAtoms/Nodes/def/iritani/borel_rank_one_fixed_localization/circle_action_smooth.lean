module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
public import Mathlib.Geometry.Manifold.Instances.Sphere
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory AlgebraicGeometry.ComplexPoint
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The unit circle in a rank-one split torus acts smoothly on the complex points of a smooth
scheme of constant relative dimension, seen as a real manifold. -/
theorem complexPoint_circle_contMDiffSMul
    (X : Over S) [ModObj (Grp.X T) X] (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction Circle (ComplexPoint X) := MulAction.compHom _ Circle.toUnits
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, Fin d → ℂ) ∞ Circle (ComplexPoint X) := by
  let _ : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : MulAction Circle (ComplexPoint X) := MulAction.compHom _ Circle.toUnits
  have h := (rankOneTorusComplexPointActionHolomorphic X d).restrictScalars ℝ
  rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
    modelWithCornersSelf_restrictScalars] at h
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle => (c : ℂ)) := contMDiff_coe_sphere
  have hp : ContMDiff ((𝓡 1).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun p : Circle × ComplexPoint X => ((p.1 : ℂ), p.2)) :=
    (hc.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 := (h.of_le le_top).comp_contMDiff hp fun p => p.1.coe_ne_zero
  refine ⟨h2.congr fun p => ?_⟩
  change Circle.toUnits p.1 • p.2 = borelUnit (p.1 : ℂ) • p.2
  congr 1
  exact Units.ext (borelUnit_val p.1.coe_ne_zero).symm

end HodgeAtoms
