module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.Circle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_action_smooth
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_glue
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_moves_point
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Components
import TauCeti.Topology.Algebra.ConstMulAction
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory AlgebraicGeometry.ComplexPoint
open Set Topology MulAction
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms
/-- The complex torus fixed set is locally connected, by restriction to its compact circle. -/
theorem bigJFixed_fixed_open (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom] [Smooth Y.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    LocallyConnectedSpace (MulAction.fixedPoints ℂˣ (ComplexPoint Y)) := by
  let _ := a
  let _ : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  let _ : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : MulAction Circle (ComplexPoint Y) := MulAction.compHom _ Circle.toUnits
  have hcircle (t : ℂˣ) (ht : ‖(t : ℂ)‖ = 1) : ∃ c : Circle, Circle.toUnits c = t :=
    ⟨⟨t, mem_sphere_zero_iff_norm.2 ht⟩, Units.ext rfl⟩
  have hfix : MulAction.fixedPoints Circle (ComplexPoint Y) = MulAction.fixedPoints ℂˣ (ComplexPoint Y) := by
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨t, ht, hty⟩ := exists_unit_norm_smul_ne_of_not_fixed_point Y a y hn
      obtain ⟨c, rfl⟩ := hcircle t ht
      exact hty (hy c)
    · exact fun hy c => hy (Circle.toUnits c)
  rw [← hfix]
  have : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
  have : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  have : SecondCountableTopology (ComplexPoint Y) :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, Fin d → ℂ) ∞ Circle (ComplexPoint Y) :=
    complexPoint_circle_contMDiffSMul Y d
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y) := by
    have h : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint Y) := IsManifold.of_le le_top
    exact h.restrictScalars ℝ
  have : ContMDiffConstSMul 𝓘(ℝ, Fin d → ℂ) ∞ Circle (ComplexPoint Y) :=
    ContMDiffSMul.contMDiffConstSMul (𝓡 1)
  exact TauCeti.of_forall_riemannianBundle_inner_mfderiv
    (I := 𝓘(ℝ, Fin d → ℂ)) (M := ComplexPoint Y) (𝓡 1) Circle
    fun h => TauCeti.locallyConnectedSpace_fixedPoints h

end HodgeAtoms
