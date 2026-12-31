module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import TauCeti.Topology.KrullDimension.Irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective

public noncomputable section


open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The point as a smooth projective complex variety. -/
@[blueprint "HodgeAtoms.pointVariety"]
def pointVariety : SmoothProjectiveComplexVariety where
  scheme := S
  structureMap := 𝟙 S
  projective := complexSpecIdentity_isProjective

/-- The unique complex point of the point. -/
def pointVarietyPoint : ComplexPoint pointVariety.over :=
  Over.homMk (𝟙 S) (Category.comp_id _)

/-- The trivial algebraic action of the rank-one torus on the point. -/
abbrev pointVarietyModObj : ModObj (T₁).X pointVariety.over :=
  ModObj.trivialAction (T₁).X pointVariety.over

/-- The trivial action of the nonzero complex numbers on the complex points of the point. -/
abbrev pointVarietyAction : MulAction ℂˣ (ComplexPoint pointVariety.over) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The point has dimension zero. -/
theorem pointVariety_dim : TopologicalSpace.dim pointVariety.over.left = 0 := by
  have : Subsingleton pointVariety.over.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  rw [TopologicalSpace.dim, TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr this]
  rfl

end HodgeAtoms
