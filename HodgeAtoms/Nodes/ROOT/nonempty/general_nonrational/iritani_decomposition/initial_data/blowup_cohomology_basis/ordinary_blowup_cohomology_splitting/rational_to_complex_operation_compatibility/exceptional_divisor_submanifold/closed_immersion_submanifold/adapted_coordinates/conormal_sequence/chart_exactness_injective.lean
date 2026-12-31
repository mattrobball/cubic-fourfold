module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness_injective.affine_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness_injective.restriction_naturality


open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness.injective"]
theorem conormal_sequence_chart_exactness_injective
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i] :
    let f := conormalToPullbackDifferentialsMap W Y pY i
    ∀ (j : Y.affineOpens),
      Function.Injective (f.app (i ⁻¹ᵁ (j : Y.Opens))) := by
  intro f j
  let U : Y.Opens := j
  let V : W.Opens := i ⁻¹ᵁ U
  have hVaffine : IsAffineOpen V := by
    exact j.property.preimage i
  have : IsAffine (U : Scheme) := j.property
  have : IsAffine (V : Scheme) := hVaffine
  let iU : (V : Scheme) ⟶ (U : Scheme) := i ∣_ U
  have hι : iU ≫ U.ι = V.ι ≫ i := morphismRestrict_ι i U
  have hcompU : iU ≫ (U.ι ≫ pY) = V.ι ≫ pW := by
    calc
      iU ≫ (U.ι ≫ pY) = (iU ≫ U.ι) ≫ pY := by rw [← Category.assoc]
      _ = (V.ι ≫ i) ≫ pY := by rw [hι]
      _ = V.ι ≫ pW := by rw [← hcomp, Category.assoc]
  have : Smooth (U.ι ≫ pY) := by infer_instance
  have : Smooth (V.ι ≫ pW) := by infer_instance
  have hlocal : Function.Injective (f.app V) := by
    apply conormal_sequence_chart_exactness_restriction_naturality
      W Y pY pW i hcomp U
    exact conormal_sequence_chart_exactness_injective_affine_case
      (V : Scheme) (U : Scheme) (U.ι ≫ pY) (V.ι ≫ pW) iU hcompU
  exact hlocal

end HodgeAtoms
