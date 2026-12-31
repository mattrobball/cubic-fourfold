module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreToLocalization
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreToLocalization
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
import all HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkToLocalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

section

/-- The canonical map from a completed fibre module to its Novikov localization is linear over
the Novikov monoid algebra. -/
theorem seidelFibreToLocalization_single
    (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    (M : Type) [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ) (δ : M)
    (y : gradedNovikovBulkCompletion ℂ (SeidelFibreCohomology k Y)
      (seidelFibreGrading k Y) M degM wt d) :
    letI := gradedNovikovBulkModule ℂ (SeidelFibreCohomology k Y)
      (seidelFibreGrading k Y) M degM wt d hwt
    seidelFibreToLocalization k Y M degM wt hwt d
        (AddMonoidAlgebra.single δ (1 : ℂ) • y) =
      AddMonoidAlgebra.single δ (1 : ℂ) •
        seidelFibreToLocalization k Y M degM wt hwt d y := by
  letI := gradedNovikovBulkModule ℂ (SeidelFibreCohomology k Y)
    (seidelFibreGrading k Y) M degM wt d hwt
  unfold seidelFibreToLocalization
  exact (gradedNovikovBulkToLocalization ℂ (SeidelFibreCohomology k Y)
    (seidelFibreGrading k Y) M degM wt hwt d).map_smul
      (AddMonoidAlgebra.single δ (1 : ℂ)) y

end

section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The first half of `IsSeidelCorrespondence`: for every input `x` some Novikov monomial times
`F x` is the image of an element of the completed target fibre module. -/
theorem IsSeidelCorrespondence.rep
    (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (degM : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ)
    (wt : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ) (hwt : ∀ m, 0 ≤ wt m)
    (ordinary : ↥(projectiveEffectiveCurveHomology Y.over) →+
      EquivariantNumericalCurveGroup Y.over)
    (hordinary : ordinary = ordinaryEquivariantCurveClass Y.over)
    (β : EquivariantNumericalCurveGroup Y.over)
    (βbar : EquivariantNumericalCurveGroup Y.over →+ ℤ)
    (hβbar : ∀ b, ((βbar b : ℤ) : ℂ) = equivariantWeightOnePairing Y.over b)
    (hk : k = -βbar β)
    (F : seidelFibreCompletion 0 (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
        seidelFibreLocalization k (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt)
    (h : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F)
    (x : seidelFibreCompletion 0 (ComplexPoint Y.over)
      ↥(projectiveEffectiveCurveHomology Y.over) degM wt d) :
    ∃ (δ : ↥(projectiveEffectiveCurveHomology Y.over))
      (y : gradedNovikovBulkCompletion ℂ
        (SeidelFibreCohomology k (ComplexPoint Y.over))
        (seidelFibreGrading k (ComplexPoint Y.over))
        ↥(projectiveEffectiveCurveHomology Y.over) degM wt d),
      AddMonoidAlgebra.single δ (1 : ℂ) • F x =
        seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d y :=
  (h x).1

/-- The second half of `IsSeidelCorrespondence`, as a projection: whenever a Novikov monomial
times `F x` is the image of `y`, the Poincare pairing of the coefficients of `y` is the
corresponding section-invariant expression. -/
theorem IsSeidelCorrespondence.pairing
    (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (degM : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ)
    (wt : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ) (hwt : ∀ m, 0 ≤ wt m)
    (ordinary : ↥(projectiveEffectiveCurveHomology Y.over) →+
      EquivariantNumericalCurveGroup Y.over)
    (hordinary : ordinary = ordinaryEquivariantCurveClass Y.over)
    (β : EquivariantNumericalCurveGroup Y.over)
    (βbar : EquivariantNumericalCurveGroup Y.over →+ ℤ)
    (hβbar : ∀ b, ((βbar b : ℤ) : ℂ) = equivariantWeightOnePairing Y.over b)
    (hk : k = -βbar β)
    (F : seidelFibreCompletion 0 (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
        seidelFibreLocalization k (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt)
    (h : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F)
    (x : seidelFibreCompletion 0 (ComplexPoint Y.over)
      ↥(projectiveEffectiveCurveHomology Y.over) degM wt d)
    (δ : ↥(projectiveEffectiveCurveHomology Y.over))
    (y : gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology k (ComplexPoint Y.over))
      (seidelFibreGrading k (ComplexPoint Y.over))
      ↥(projectiveEffectiveCurveHomology Y.over) degM wt d)
    (hy : AddMonoidAlgebra.single δ (1 : ℂ) • F x =
      seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d y)
    (q : ↥(projectiveEffectiveCurveHomology Y.over)) (mb : BulkIndex[d])
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    seidelFibrePairing k Y action
        (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
          (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d q mb y) aInf =
      ∑ᶠ t : ↥(projectiveEffectiveCurveHomology Y.over) × BulkIndex[d] × BulkIndex[d],
        if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
          ((bulkKoszulSign (fun a => (d a : ℤ))
            ((bulkIndexExponent t.2.1).toMultiset.sort ++
              (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
            seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
              (-β + ordinary q - ordinary δ - ordinary t.1) (bulkIndexExponent t.2.2)
              (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint Y.over))
                (seidelFibreGrading 0 (ComplexPoint Y.over)) _ degM wt d t.1 t.2.1 x) aInf
        else 0 :=
  (h x).2 δ y hy q mb aInf

end

section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- If the Seidel fibre pairing is separating, then an untransported section-class correspondence
of `β` is unique: two additive maps satisfying `IsSeidelCorrespondence` agree. -/
theorem masterSeidelCorrespondence_unique_of_separating
    (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (degM : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℤ)
    (wt : ↥(projectiveEffectiveCurveHomology Y.over) →+ ℝ) (hwt : ∀ m, 0 ≤ wt m)
    (ordinary : ↥(projectiveEffectiveCurveHomology Y.over) →+
      EquivariantNumericalCurveGroup Y.over)
    (hordinary : ordinary = ordinaryEquivariantCurveClass Y.over)
    (β : EquivariantNumericalCurveGroup Y.over)
    (βbar : EquivariantNumericalCurveGroup Y.over →+ ℤ)
    (hβbar : ∀ b, ((βbar b : ℤ) : ℂ) = equivariantWeightOnePairing Y.over b)
    (hk : k = -βbar β)
    (hsep : ∀ u : SeidelFibreCohomology k (ComplexPoint Y.over),
      (∀ aInf, seidelFibrePairing k Y action u aInf = 0) → u = 0)
    (F F' : seidelFibreCompletion 0 (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
        seidelFibreLocalization k (ComplexPoint Y.over)
          ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt)
    (hF : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F)
    (hF' : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F') :
    F = F' := by
  ext x
  obtain ⟨δ, y, hy⟩ :=
    IsSeidelCorrespondence.rep action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F hF x
  obtain ⟨δ', y', hy'⟩ :=
    IsSeidelCorrespondence.rep action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F' hF' x
  letI := gradedNovikovBulkModule ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
    (seidelFibreGrading k (ComplexPoint Y.over)) ↥(projectiveEffectiveCurveHomology Y.over)
    degM wt d hwt
  have hsingle : ∀ a b : ↥(projectiveEffectiveCurveHomology Y.over),
      AddMonoidAlgebra.single (a + b) (1 : ℂ) =
        AddMonoidAlgebra.single a (1 : ℂ) * AddMonoidAlgebra.single b (1 : ℂ) := by
    intro a b
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have hy1 : AddMonoidAlgebra.single (δ + δ') (1 : ℂ) • F x =
      seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d
        (AddMonoidAlgebra.single δ' (1 : ℂ) • y) := by
    rw [seidelFibreToLocalization_single k (ComplexPoint Y.over) _ degM wt hwt d δ' y,
      ← hy, ← mul_smul, ← hsingle δ' δ, add_comm δ' δ]
  have hy2 : AddMonoidAlgebra.single (δ + δ') (1 : ℂ) • F' x =
      seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d
        (AddMonoidAlgebra.single δ (1 : ℂ) • y') := by
    rw [seidelFibreToLocalization_single k (ComplexPoint Y.over) _ degM wt hwt d δ y',
      ← hy', ← mul_smul, ← hsingle δ δ']
  have hpair : ∀ (q : ↥(projectiveEffectiveCurveHomology Y.over)) (mb : BulkIndex[d])
      (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)),
      seidelFibrePairing k Y action
          (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
            (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d q mb
            (AddMonoidAlgebra.single δ' (1 : ℂ) • y)) aInf =
        seidelFibrePairing k Y action
          (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
            (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d q mb
            (AddMonoidAlgebra.single δ (1 : ℂ) • y')) aInf := by
    intro q mb aInf
    exact (IsSeidelCorrespondence.pairing action E d e degM wt hwt ordinary hordinary β βbar
      hβbar hk F hF x (δ + δ') _ hy1 q mb aInf).trans
      (IsSeidelCorrespondence.pairing action E d e degM wt hwt ordinary hordinary β βbar
        hβbar hk F' hF' x (δ + δ') _ hy2 q mb aInf).symm
  have hyeq : AddMonoidAlgebra.single δ' (1 : ℂ) • y =
      AddMonoidAlgebra.single δ (1 : ℂ) • y' := by
    refine gradedNovikovBulkCoeff_ext ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
      (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d fun q mb => ?_
    refine sub_eq_zero.mp (hsep _ fun aInf => ?_)
    rw [map_sub, LinearMap.sub_apply, hpair q mb aInf, sub_self]
  have hfin : AddMonoidAlgebra.single (δ + δ') (1 : ℂ) • F x =
      AddMonoidAlgebra.single (δ + δ') (1 : ℂ) • F' x := by
    have h := congrArg
      (seidelFibreToLocalization k (ComplexPoint Y.over) _ degM wt hwt d) hyeq
    rw [seidelFibreToLocalization_single k (ComplexPoint Y.over) _ degM wt hwt d δ' y,
      seidelFibreToLocalization_single k (ComplexPoint Y.over) _ degM wt hwt d δ y',
      ← hy, ← hy', ← mul_smul, ← mul_smul, ← hsingle δ' δ, ← hsingle δ δ', add_comm δ' δ] at h
    exact h
  have hmem : AddMonoidAlgebra.single (δ + δ') (1 : ℂ) ∈ novikovMonomials ℂ
      ↥(projectiveEffectiveCurveHomology Y.over) :=
    ⟨Multiplicative.ofAdd (δ + δ'), by rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]⟩
  have hinj : Function.Injective (fun z : seidelFibreLocalization k (ComplexPoint Y.over)
      ↥(projectiveEffectiveCurveHomology Y.over) degM wt d hwt =>
      AddMonoidAlgebra.single (δ + δ') (1 : ℂ) • z) := by
    have hunit := IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (novikovMonomials ℂ
        ↥(projectiveEffectiveCurveHomology Y.over))
        (↥(gradedNovikovBulkCompletion ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
          (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d)))
      ⟨AddMonoidAlgebra.single (δ + δ') (1 : ℂ), hmem⟩
    have hbij := (Module.End.isUnit_iff _).mp hunit
    intro a b hab
    exact hbij.1 hab
  exact hinj hfin

end

end HodgeAtoms
