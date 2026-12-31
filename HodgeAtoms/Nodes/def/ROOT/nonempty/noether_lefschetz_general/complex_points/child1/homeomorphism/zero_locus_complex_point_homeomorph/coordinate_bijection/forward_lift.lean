module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.forward_lift.standard_chart_lift
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every projective zero-locus point lifts to a complex point of the cube quotient. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection.forward_lift"]
lemma cubicCoordinateForwardLift
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let X := ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
    let Y := ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)
    ∀ (p : X), ∃ (q : Y), ∀ (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = p.1 →
        q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ (ULift.algebra' ℤ ℂ) =
        ComplexProjectiveSpace.chartIntegralProj v hv := by
  classical
  dsimp only
  intro p
  have hv₀ : p.1.rep ≠ 0 := p.1.rep_ne_zero
  have hF₀ : MvPolynomial.eval p.1.rep F = 0 := by
    have hp : p.1 ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := p.2
    rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep
      (fun _ => (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom)] at hp
    exact hp 0
  obtain ⟨q, hq⟩ := HodgeAtoms.homogeneousCoordinateStandardChartLift
    F hhom p.1.rep hv₀ hF₀
  refine ⟨q, ?_⟩
  have hι : HodgeAtoms.cubicHypersurfaceInclusion F hF hhom =
      (scheme_hypersurface_subscheme (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) F 3 hhom).ι := by
    rw [scheme_hypersurface_subscheme_ι_eq_proj_map] <;> rfl
  have hq' : q.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
      @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
        (ULift.algebra' ℤ ℂ) =
        ComplexProjectiveSpace.chartIntegralProj p.1.rep hv₀ := by
    rw [hι]
    exact hq
  intro v hv hvp
  have hprojective : Projectivization.mk ℂ v hv =
      Projectivization.mk ℂ p.1.rep hv₀ := hvp.trans p.1.mk_rep.symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ v p.1.rep hv hv₀).mp hprojective
  have hchart : ComplexProjectiveSpace.chartIntegralProj v hv =
      ComplexProjectiveSpace.chartIntegralProj p.1.rep hv₀ := by
    subst hc
    exact ComplexProjectiveSpace.chartIntegralProj_smul p.1.rep hv₀ (c : ℂ) c.ne_zero
  exact hq'.trans hchart.symm
