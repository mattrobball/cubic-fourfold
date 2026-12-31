module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct DirectSum

namespace HodgeAtoms

/-- Coefficient change commutes with cup product by a rational class power, stated with
the parent's `cup`/`cupC` maps. -/
@[blueprint "cup_by_hodge_class_power_coefficient_commutation"]
theorem cupByHodgeClassPowerCoefficientCommutation
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : «def.projective_variety» Y.left Y.hom)
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] :
    let X := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => X.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => X.singularCohomology BC ℂ BC n
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ X).1).hom
    ∀ (c : HQ 2) (l k : ℕ),
      let power := (singularCohomologyCupPower X (K := ℚ) c).1 l
      let cup : HQ k →ₗ[ℚ] HQ (2 * l + k) :=
        X.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ) (P := BQ)
          (λ_ _).inv (λ_ _).hom (2 * l) k (2 * l + k) rfl power
      let cupC : HC k →ₗ[ℂ] HC (2 * l + k) :=
        X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
          (λ_ _).inv (λ_ _).hom (2 * l) k (2 * l + k) rfl
          ((j (2 * l)).hom power : HC (2 * l))
      ∀ x : HQ k,
        ((j (2 * l + k)).hom (cup x) : HC (2 * l + k)) = cupC ((j k).hom x : HC k) := by
  intro X BQ BC HQ HC RQ j c l k power cup cupC
  obtain ⟨-, -, hCup, -, -⟩ := complexCoefficientCupMultiplicative X
  exact hCup (2 * l) k power

end HodgeAtoms
