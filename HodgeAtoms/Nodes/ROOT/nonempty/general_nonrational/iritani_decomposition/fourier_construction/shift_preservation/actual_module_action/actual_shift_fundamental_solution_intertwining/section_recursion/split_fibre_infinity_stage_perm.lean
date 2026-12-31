module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]

/-- A class of negative torus-Borel degree is zero. -/
theorem torusBorelDegree_eq_zero_of_neg {w : ℤ} (hw : w < 0)
    {x : torusBorelCohomology Bool (ComplexPoint V.over)}
    (hx : x ∈ torusBorelDegree Bool (ComplexPoint V.over) w) : x = 0 := by
  apply Subtype.ext
  funext n
  apply DirectSum.ext
  intro k
  have hk : ((k : ℕ) : ℤ) ≠ w := by
    have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    omega
  exact (torusBorelDegree_mem_iff Bool (ComplexPoint V.over)).mp hx n k hk


end HodgeAtoms
