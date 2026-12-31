module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.coefficient_cup_square

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The hyperplane square has Hodge type `(2, 2)`.
For a compact complex manifold, the cup square of a class of type `(1, 1)`
has type `(2, 2)`; the integral cup square maps under `Z → Q` to the
rational cup power. For `X = V(F) ⊆ P^5_C` this places `h^2` in the
integral Hodge classes and `P^2` in the rational Hodge classes. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge"]
theorem squareInHodge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y] :
    let hodge := (deRhamClass (E := E) Y).2
    let X := TopCat.of Y
    let BZ := ModuleCat.of ℤ ℤ
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let ρ := HodgeAtoms.integralCoefficientMap X
    let cupC (k l : ℕ)
        (x : (TauCeti.singularCohomologyFunctor BC ℂ BC k).obj (Opposite.op X))
        (y : (TauCeti.singularCohomologyFunctor BC ℂ BC l).obj (Opposite.op X)) :=
      X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
        (λ_ _).inv (λ_ _).hom k l (k + l) rfl x y
    (∀ (p q : ℕ) (a : X.singularCohomology BZ ℤ BZ p) (b : X.singularCohomology BZ ℤ BZ q),
      (ρ (p + q)).hom (X.singularCup ℤ (λ_ BZ).inv (λ_ BZ).hom p q (p + q) rfl a b) =
        X.singularCup ℚ (λ_ BQ).inv (λ_ BQ).hom p q (p + q) rfl ((ρ p).hom a) ((ρ q).hom b)) ∧
    (∀ (c : X.singularCohomology BZ ℤ BZ 2),
      (ρ 4).hom (X.singularCup ℤ (λ_ BZ).inv (λ_ BZ).hom 2 2 4 rfl c c) =
        (HodgeAtoms.singularCohomologyCupPower X ((ρ 2).hom c)).1 2) ∧
    (∀ (a : hodge 1 1),
      cupC 2 2 (a : _) (a : _) ∈ hodge 2 2) := by
  intro hodge X BZ BQ BC ρ cupC
  have hcoeff := coefficientCupSquare Y
  refine ⟨hcoeff.1, hcoeff.2.1, fun a => ?_⟩
  exact (cup_type_additive (E := E) Y).1 1 1 1 1 a a

end HodgeAtoms
