module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Bundle
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)


/-- The equivariant divisor pairing `H_2(E_2 ×_T Y; ℤ) →+ ℂ` attached to a `T`-equivariant
complex line bundle `(L, ρ)` on a space `Y` with continuous `ℂˣ`-action: it evaluates the
equivariant first Chern class `c₁^T(L) ∈ H_T²(Y; ℂ)` via the singular Kronecker pairing on the
image of an integral class under `H_2(E_2 ×_T Y; ℤ) →+ H_2(E_2 ×_T Y; ℂ)`. -/
def equivariantDivisorPairing (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ_one : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation Y 2) 2) →+ ℂ :=
  let c1 : borelCohomology (ModuleCat.of ℂ ℂ) Y 2 :=
    equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont
  let ev : AlgebraicTopology.Singular.Homology ℂ (borelApproximation Y 2) 2 ⟶ ModuleCat.of ℂ ℂ :=
    TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelApproximation Y 2) ℂ 2 c1
  (ev.hom.toAddMonoidHom).comp (integralToComplexHomology (borelApproximation Y 2) 2)



/- The quotient construction below applies to any complex scheme with a continuous torus action;
the master blowup is only one instance. -/




end HodgeAtoms
