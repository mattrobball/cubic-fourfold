module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_public.weightOneLineBundle_holomorphic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The actual coefficient image of c₁(O(1)), with the action convention
(t v,t z) and local coordinate z/v_j. Reference: Hatcher, Vector Bundles and K-Theory, §3.1. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class"]
def weightOneChernClass (n : ℕ) :
    (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 := by
  letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ)
    (TauCeti.ComplexProjectiveSpace n)
  letI := weightOneLineBundle_holomorphic n
  exact complexIntegralClass _ 2 (integralFirstChernClass n
    (TauCeti.ComplexProjectiveSpace n) (weightOneLineBundle n).Fiber)

end HodgeAtoms
