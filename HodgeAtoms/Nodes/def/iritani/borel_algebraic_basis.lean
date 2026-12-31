module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.Polynomial.AlgebraMap
import HodgeAtoms.Nodes.def.iritani.borel_homogeneous_basis
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Equivariant formality with a prescribed unit for smooth projective
complex varieties. -/
theorem borelHomogeneousBasis_of_algebraic_action (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (haction : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∃ (N : ℕ) (basis : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ),
      (∃ j, basis j = 1) ∧ ∀ j q, q ≠ degree j → (basis j) q = 0 := by
  let n := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension n Y.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  obtain ⟨a, h⟩ := exists_borel_lefschetz_class Y haction n
  exact borelHomogeneousBasis_of_lambda_injective Y
    (borelLambda_injective_of_lefschetz_class (ComplexPoint Y.over) a n
      (ordinaryCohomologyRing_vanish_above_dimension Y n) h)

end HodgeAtoms
