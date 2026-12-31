module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial.api

/-!
# First component of the dual-number partial derivative
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The dual-number lift of `∂/∂x_k` on `A_x` has first component the identity: `(localizationDualPartial x k a).fst = a`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial_fst"]
theorem localizationDualPartial_fst (x : ProjectiveSpectrum A) (k : Fin 6)
    (a : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :
    (localizationDualPartial x k a).fst = a := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have h := IsLocalization.ringHom_ext (M := x.asHomogeneousIdeal.toIdeal.primeCompl)
    (S := Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (j := (TrivSqZeroExt.fstHom ℂ _ _).toRingHom.comp (localizationDualPartial x k))
    (k := RingHom.id _) (by
      ext f
      · simp [localizationDualPartial_algebraMap]
      · simp [localizationDualPartial_algebraMap])
  exact congrArg (fun φ => φ a) h

end
