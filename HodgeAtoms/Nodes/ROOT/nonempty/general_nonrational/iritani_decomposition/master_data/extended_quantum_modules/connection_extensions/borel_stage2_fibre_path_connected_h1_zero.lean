module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import TauCeti.Topology.ComplexProjectiveSpace.Sphere2
import TauCeti.Geometry.Sphere.Connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.local_field_orientation_generator.integral_local_homology_vanishes_below.euclidean_integral_local_homology_vanishes_below

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- Fibre step for the stage-2 Borel fibration of the standard projective
line: the complex points of the standard projective line are path-connected,
and their degree-1 integral singular homology vanishes. -/
@[blueprint "borel_stage2_fibre_path_connected_h1_zero"]
theorem borelStage2FibrePathConnectedH1Zero :
    PathConnectedSpace (ComplexPoint Pline) ∧
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (TopCat.of (ComplexPoint Pline)) 1) := by
  obtain ⟨e1⟩ := projectiveSpaceComplexPointsHomeomorph 1
  let e : ComplexPoint Pline ≃ₜ TauCeti.Sphere2 :=
    e1.trans TauCeti.ComplexProjectiveSpace.homeomorphSphere2
  refine ⟨e.symm.pathConnectedSpace, ?_⟩
  have hsphere : IsZero (AlgebraicTopology.Singular.Homology ℤ
      (TopCat.of TauCeti.Sphere2) 1) :=
    integralUnitSphereHomology_isZero_of_lt 3 1 (by norm_num) (by norm_num)
  have hiso := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (ComplexPoint Pline))
        (Y := TopCat.of TauCeti.Sphere2) e))
  have hzero : IsZero (AlgebraicTopology.Singular.Homology ℤ
      (TopCat.of (ComplexPoint Pline)) 1) :=
    hsphere.of_iso hiso
  exact ModuleCat.isZero_iff_subsingleton.mp hzero

end HodgeAtoms
