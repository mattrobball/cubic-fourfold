module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.inverse_lift.equation_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every complex point of the quotient has homogeneous coordinates in the zero locus. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.inverse_lift"]
lemma cubicCoordinateInverseLift
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let X := ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
    let Y := ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    ∀ (q : Y), ∃ (p : X) (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 ∧
        q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) =
        ComplexProjectiveSpace.chartIntegralProj v hv := by
  classical
  dsimp only
  intro q
  obtain ⟨⟨v, hv⟩, hchart⟩ :=
    ComplexProjectiveSpace.surjective_chartIntegralProj
      (q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ))
  have hzero : Projectivization.mk ℂ v hv ∈
      TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    let S := scheme_hypersurface_subscheme (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) F 3 hhom
    have hinc : HodgeAtoms.cubicHypersurfaceInclusion F hF hhom = S.ι := by
      unfold HodgeAtoms.cubicHypersurfaceInclusion
      rw [scheme_hypersurface_subscheme_ι_eq_proj_map]
    have hchart' : q.left ≫ S.ι ≫
        @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) =
        ComplexProjectiveSpace.chartIntegralProj v hv := by
      simpa [hinc] using hchart.symm
    exact cubicCoordinateInverseLift_equationVanishes
      (n := 5) (d := 3) (by decide) F hhom q v hv hchart'
  exact ⟨⟨Projectivization.mk ℂ v hv, hzero⟩, v, hv, rfl, hchart.symm⟩
