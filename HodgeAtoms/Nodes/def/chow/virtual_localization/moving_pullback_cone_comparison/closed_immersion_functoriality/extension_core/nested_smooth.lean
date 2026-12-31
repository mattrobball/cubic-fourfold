module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_rees
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra
namespace HodgeAtoms.Stack

/-- A smooth map of affine charts pulling back both nested centres induces a smooth map on nested Rees spectra preserving constants and the two parameters. -/
theorem coneSpecialization_nestedSmooth {R S : CommRingCat.{0}} (f : R ⟶ S)
    (hf : Smooth (Spec.map f)) (I J : Ideal R) (I' J' : Ideal S)
    (e : I.map f.hom = I') (e' : J.map f.hom = J') :
    ∃ k : CommRingCat.of (nestedIdeal I J).extendedReesAlgebra ⟶
        CommRingCat.of (nestedIdeal I' J').extendedReesAlgebra,
      Smooth (Spec.map k) ∧ k (tInv (nestedIdeal I J)) = tInv (nestedIdeal I' J') ∧
      k (algebraMap I.extendedReesAlgebra _ (tInv I)) =
        algebraMap I'.extendedReesAlgebra _ (tInv I') ∧
      ∀ r : R, k (algebraMap I.extendedReesAlgebra _ (algebraMap R I.extendedReesAlgebra r)) =
        algebraMap I'.extendedReesAlgebra _ (algebraMap S I'.extendedReesAlgebra (f r)) := by
  obtain ⟨g, hg, ht, hc⟩ := coneSpecialization_smoothRees f hf I I' e
  have h := coneSpecialization_nestedMap f I J I' J' e e' g ht hc
  obtain ⟨k, hk, hu, hb⟩ := coneSpecialization_smoothRees g hg (nestedIdeal I J)
    (nestedIdeal I' J') h
  refine ⟨k, hk, hu, ?_, fun r => ?_⟩
  · exact (hb _).trans (congrArg _ ht)
  · exact (hb _).trans (congrArg _ (hc r))

end HodgeAtoms.Stack
