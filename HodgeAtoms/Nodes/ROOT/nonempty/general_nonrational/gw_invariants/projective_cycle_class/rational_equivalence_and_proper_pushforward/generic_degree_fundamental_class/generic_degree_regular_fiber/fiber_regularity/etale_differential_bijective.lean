module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective.cotangent_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective.chart_mfderiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Filter
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- An étale morphism induces a bijective manifold differential on complex points: étale local
coordinates give an invertible Jacobian. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.etale_differential_bijective"]
theorem etale_differential_bijective
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral A.left] [IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    (g : A ⟶ B) (x : ComplexPoint A)
    (hEtale : ∃ U : A.left.Opens, x.underlying ∈ U ∧ Etale (U.ι ≫ g.left)) :
    Function.Bijective
      (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
        (Point.map g : ComplexPoint A → ComplexPoint B) x) := by
  obtain ⟨U, hU_mem, hEtU⟩ := hEtale
  have hyD : Point.map g x ∈
      Point.overOpen
        (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen := by
    simpa only [LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using
      ComplexPoint.mem_localEtaleCoordinates B k (Point.map g x)
  have hxV : x ∈ Point.overOpen
      (U ⊓ g.left ⁻¹ᵁ
        (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen) :=
    ⟨hU_mem, (Point.mem_overOpen_map_iff g x _).mp hyD⟩
  have hb := etale_cotangent_basis k A B g x U hU_mem hEtU
    (U ⊓ g.left ⁻¹ᵁ
      (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen)
    le_rfl hxV
  obtain ⟨L0, hL0⟩ := kahler_basis_gives_complex_derivative_equiv A k
    (U ⊓ g.left ⁻¹ᵁ
      (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen)
    x hxV
    (fun i => A.left.presheaf.map (homOfLE ((le_inf_iff.mp le_rfl).2)).op
      (g.left.app _
        ((ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateSection i)))
    hb
  have ha_tgt : ComplexPoint.localChart A k x x ∈
      (ComplexPoint.localChart A k x).target :=
    (ComplexPoint.localChart A k x).map_source
      (ComplexPoint.mem_localChart_source A k x)
  have hcont : ContinuousAt (ComplexPoint.localChart A k x).symm
      (ComplexPoint.localChart A k x x) :=
    (ComplexPoint.localChart A k x).continuousAt_symm ha_tgt
  have h1 : ∀ᶠ v in nhds (ComplexPoint.localChart A k x x),
      (ComplexPoint.localChart A k x).symm v ∈ Point.overOpen
        (U ⊓ g.left ⁻¹ᵁ
          (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen) := by
    apply hcont ((Point.isOpen_overOpen _).mem_nhds _)
    rw [(ComplexPoint.localChart A k x).left_inv
      (ComplexPoint.mem_localChart_source A k x)]
    exact hxV
  have hcont2 : ContinuousAt
      (fun v => Point.map g ((ComplexPoint.localChart A k x).symm v))
      (ComplexPoint.localChart A k x x) :=
    ((Point.continuous_map g).continuousAt.comp hcont)
  have h2 : ∀ᶠ v in nhds (ComplexPoint.localChart A k x x),
      Point.map g ((ComplexPoint.localChart A k x).symm v) ∈
        (ComplexPoint.localChart B k (Point.map g x)).source := by
    apply hcont2 ((ComplexPoint.localChart B k (Point.map g x)).open_source.mem_nhds _)
    change Point.map g ((ComplexPoint.localChart A k x).symm
      (ComplexPoint.localChart A k x x)) ∈
      (ComplexPoint.localChart B k (Point.map g x)).source
    rw [(ComplexPoint.localChart A k x).left_inv
      (ComplexPoint.mem_localChart_source A k x)]
    exact ComplexPoint.mem_localChart_source B k (Point.map g x)
  have key : ∀ z : ComplexPoint A,
      z ∈ Point.overOpen
        (U ⊓ g.left ⁻¹ᵁ
          (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen) →
      Point.map g z ∈ (ComplexPoint.localChart B k (Point.map g x)).source →
      ComplexPoint.localChart B k (Point.map g x) (Point.map g z) =
        fun i => Point.evaluate
          (U ⊓ g.left ⁻¹ᵁ
            (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen)
          (A.left.presheaf.map (homOfLE ((le_inf_iff.mp le_rfl).2)).op
            (g.left.app _
              ((ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateSection i)))
          z := by
    intro z hzV hzS
    funext i
    rw [ComplexPoint.localChart_apply_component_eq_evaluate B k (Point.map g x)
      (Point.map g z) hzS i, Point.evaluate_map]
    exact Point.evaluate_res ((le_inf_iff.mp le_rfl).2) _ z hzV
  have heq : (fun v => ComplexPoint.localChart B k (Point.map g x)
      (Point.map g ((ComplexPoint.localChart A k x).symm v)))
      =ᶠ[nhds (ComplexPoint.localChart A k x x)]
    (fun v i => Point.evaluate
      (U ⊓ g.left ⁻¹ᵁ
        (ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateOpen)
      (A.left.presheaf.map (homOfLE ((le_inf_iff.mp le_rfl).2)).op
        (g.left.app _
          ((ComplexPoint.localEtaleCoordinates B k (Point.map g x)).ambientCoordinateSection i)))
      ((ComplexPoint.localChart A k x).symm v)) := by
    filter_upwards [h1, h2] with v hv1 hv2
    exact key _ hv1 hv2
  have hL1 : HasFDerivAt
      (fun v => ComplexPoint.localChart B k (Point.map g x)
        (Point.map g ((ComplexPoint.localChart A k x).symm v)))
      (L0 : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ))
      (ComplexPoint.localChart A k x x) :=
    hL0.congr_of_eventuallyEq heq
  exact chart_derivative_invertible_mfderiv_bijective k A B g x L0 hL1

end HodgeAtoms
