module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_pullback


public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra
namespace HodgeAtoms.Stack

/-- A smooth map pulling back the centre induces a smooth map of extended Rees spectra preserving constants and the parameter. -/
theorem coneSpecialization_smoothRees {R S : CommRingCat.{0}} (f : R ⟶ S)
    (hf : Smooth (Spec.map f)) (I : Ideal R) (J : Ideal S) (e : I.map f.hom = J) :
    ∃ k : CommRingCat.of I.extendedReesAlgebra ⟶ CommRingCat.of J.extendedReesAlgebra,
      Smooth (Spec.map k) ∧ k (tInv I) = tInv J ∧
      ∀ r : R, k (algebraMap R I.extendedReesAlgebra r) =
        algebraMap S J.extendedReesAlgebra (f r) := by
  obtain ⟨k, hk, ht, hc⟩ := coneSpecialization_reesPullback f hf I J e
  exact ⟨k, MorphismProperty.of_isPullback (P := @Smooth) hk.flip hf, ht, hc⟩

end HodgeAtoms.Stack
