module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra MonoidalCategory
open scoped BigOperators CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

/-- The cup product commutes with the rational-to-complex coefficient change, read through the
ULift comparisons: the coefficient change of the rational cup product (transported to the ULift
cohomology) cupped in complex coefficients equals the complex cup product of the coefficient
changes. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.cup_trace_coefficient_comparison.cup_coefficient_change"]
theorem cup_coefficient_change
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    letI : ∀ m : ℕ, Module ℚ
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type)) :=
      fun m ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let j : ∀ m : ℕ,
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op X) : Type)
        →ₗ[ℚ]
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op X) : Type) :=
      fun m ↦ (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).1.1
    ∀ (p q : ℕ)
        (A : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) p).obj (Opposite.op X) : Type))
        (B : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) q).obj (Opposite.op X) : Type)),
      (actualComplexPointSingularCohomologyULiftIso Y ℂ (p + q)).toLinearEquiv
        (j (p + q) ((actualComplexPointSingularCohomologyULiftIso Y ℚ (p + q)).symm.toLinearEquiv
          (X.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ) (T := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ) (P := ModuleCat.of ℚ ℚ)
            (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).toLinearEquiv A)
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).toLinearEquiv B))))
      = X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ) (T := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ)
          (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv (j p A))
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv (j q B)) := by
  intro X j p q A B
  let : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  let T : TopCat.{0} := X
  obtain ⟨-, hcup, -⟩ := HodgeAtoms.rationalToComplex_pullback_cup_unit (𝟙 T)
  have hcc : ∀ m, j m = ((rationalToComplexBettiCoefficients T).1.2.1 m).hom := fun m =>
    congrArg Prod.fst (@complexCoefficients.{0} (ComplexPoint Y) inferInstance m).2.1
  let BQ := ModuleCat.of ℚ ℚ
  let BC := ModuleCat.of ℂ ℂ
  let eQ (m : ℕ) := actualComplexPointSingularCohomologyULiftIso Y ℚ m
  let eC (m : ℕ) := actualComplexPointSingularCohomologyULiftIso Y ℂ m
  let jPlain : ∀ m,
      T.singularCohomology BQ ℚ BQ m → T.singularCohomology BC ℂ BC m := fun m x =>
    (eC m).hom (((rationalToComplexBettiCoefficients T).1.2.1 m).hom ((eQ m).inv x))
  let a := (eQ p).hom A
  let b := (eQ q).hom B
  have hRaw : jPlain (p + q)
      (T.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ) (P := BQ)
        (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q (p + q) rfl a b) =
      T.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
        (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q (p + q) rfl (jPlain p a) (jPlain q b) :=
    hcup p q a b
  have hround : ∀ m (x :
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) m).obj (Opposite.op T))),
      (eQ m).inv ((eQ m).hom x) = x := by
    intro m x
    simp
  have hA : (eQ p).inv a = A := hround p A
  have hB : (eQ q).inv b = B := hround q B
  simp only [hcc, CategoryTheory.Iso.toLinearEquiv_apply]
  refine hRaw.trans ?_
  dsimp only [jPlain]
  rw [hA, hB]
  rfl

end HodgeAtoms
