module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A closed immersion into standard projective space induces a holomorphic immersion of complex
points into the sphere-quotient model, compatible with the homogeneous-coordinate map. -/
@[blueprint "closed_immersion_to_standard_projective_holomorphic_immersion"]
theorem closedImmersionToStandardProjectiveHolomorphicImmersion
    (Y : Over (Spec (CommRingCat.of ℂ))) (N n : ℕ)
    [SmoothOfRelativeDimension N Y.hom]
    (i : Y ⟶ (standardProjectiveO1 n).1)
    (hI : IsClosedImmersion i.left) :
    ∃ f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n,
      (∀ x, standardProjectiveComplexPointMap n (f x) = Point.map i x) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := by
  have hEq : (standardProjectiveO1 n).1.hom = AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ := by
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra
    have hmap : (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv =
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) := by
      show Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).symm.toRingHom) =
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))
      congr 1
    have hhom : (standardProjectiveO1 n).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
          (Scheme.Spec.mapIso
            (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def, hmap]
    rw [hhom, hmap]
    rfl
  letI : SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom := by
    rw [hEq]; exact projectiveSpace_toSpec_smoothOfRelativeDimension n ℂ
  obtain ⟨e, he⟩ := standardProjectiveComplexPointDiffeomorph n
  letI : IsClosedImmersion i.left := hI
  have hY := closedImmersion_complexPoint_isSmoothEmbedding i n N
  let h_embedding :
      ComplexPoint Y → TauCeti.ComplexProjectiveSpace n :=
    fun x => e.symm (Point.map i x)
  refine ⟨h_embedding, ?_, ?_⟩
  · intro x
    calc
      standardProjectiveComplexPointMap n (h_embedding x) = e (h_embedding x) :=
        (he (h_embedding x)).symm
      _ = Point.map i x := by
        simpa [h_embedding] using Diffeomorph.apply_symm_apply e (Point.map i x)
  · simpa [h_embedding, Function.comp_def] using
      Diffeomorph.isSmoothEmbedding_comp e.symm le_top hY

end HodgeAtoms
