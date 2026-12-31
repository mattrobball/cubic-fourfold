module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- For a smooth connected projective complex variety of complex dimension `N`, the integral of
the triple cup of `P`, `P^j` and `P^k` equals the integral of `P^(1+j+k)`. -/
@[blueprint "complex_top_integral.triple_cup_power"]
theorem cubicComplexCupPowerTriple
    (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left]
    (P : (TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (j k : ℕ) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let power := (singularCohomologyCupPower T P).1
    let p1 := power 1
    let pj := power j
    let pk := power k
    let c1 := T.singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
      (CategoryTheory.MonoidalCategory.leftUnitor _).hom (2 * 1) (2 * j)
      (2 * 1 + 2 * j) rfl p1 pj
    let c := T.singularCup ℂ (CategoryTheory.MonoidalCategory.leftUnitor _).inv
      (CategoryTheory.MonoidalCategory.leftUnitor _).hom (2 * 1 + 2 * j) (2 * k)
      (2 + 2 * j + 2 * k) rfl c1 pk
    integration N Y
      (DirectSum.of (β := fun n => AlgebraicTopology.Singular.Cohomology ℂ T n)
        (2 + 2 * j + 2 * k)
        ((cochainModelComparison ℂ T (2 + 2 * j + 2 * k)).symm.toLinearEquiv c)) =
    integration N Y
      (DirectSum.of (β := fun n => AlgebraicTopology.Singular.Cohomology ℂ T n) (2 * (1 + j + k))
        ((cochainModelComparison ℂ T (2 * (1 + j + k))).symm.toLinearEquiv (power (1 + j + k)))) := by
  intro T power p1 pj pk c1 c
  let H : ℕ → Type := fun n ↦
    T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  have hpower (a : ℕ) :
      DirectSum.of H (2 * a) (power a) = DirectSum.of H 2 P ^ a :=
    (singularCohomologyCupPower T P).2.2.2.1 a
  have hcup : DirectSum.of H (2 + 2 * j + 2 * k) c =
      DirectSum.of H (2 * (1 + j + k)) (power (1 + j + k)) := calc
    _ = DirectSum.of H (2 * 1 + 2 * j) c1 * DirectSum.of H (2 * k) pk :=
      (DirectSum.of_mul_of (A := H) c1 pk).symm
    _ = (DirectSum.of H (2 * 1) p1 * DirectSum.of H (2 * j) pj) *
        DirectSum.of H (2 * k) pk := by
      exact congrArg (fun x ↦ x * DirectSum.of H (2 * k) pk)
        (DirectSum.of_mul_of (A := H) p1 pj).symm
    _ = _ := by
      dsimp only [p1, pj, pk]
      rw [hpower 1, hpower j, hpower k, hpower (1 + j + k), pow_add, pow_add]
  let compare (n : ℕ) : H n →+ AlgebraicTopology.Singular.Cohomology ℂ T n :=
    (cochainModelComparison ℂ T n).symm.toLinearEquiv.toAddMonoidHom
  apply congrArg (integration N Y)
  calc
    _ = DirectSum.map compare (DirectSum.of H (2 + 2 * j + 2 * k) c) :=
      (DirectSum.map_of compare _ c).symm
    _ = _ := (congrArg (DirectSum.map compare) hcup).trans
      (DirectSum.map_of compare _ (power (1 + j + k)))

end HodgeAtoms
