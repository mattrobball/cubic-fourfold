module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreToLocalization
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreToLocalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localize_numerator
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.isSeidelCorrespondence.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.nonzero.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_separating
import Mathlib.Tactic.Abel

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- A single completed numerator with the section formula suffices. The support
bound forces vanishing at indices missed by translation to any other denominator. -/
theorem seidelCorrespondence_existsUnique_of_cleared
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
    (Δ : ↥(projectiveEffectiveCurveHomology Y.over))
    (hs : ∀ (q δ t : ↥(projectiveEffectiveCurveHomology Y.over)) ε,
      E.IsSectionClass ε (-β + ordinary q - ordinary δ - ordinary t) →
        ∃ p : ↥(projectiveEffectiveCurveHomology Y.over), q + Δ = p + δ + t)
    (Z : seidelFibreCompletion 0 (ComplexPoint Y.over)
        ↥(projectiveEffectiveCurveHomology Y.over) degM wt d →+
      seidelFibreCompletion k (ComplexPoint Y.over)
        ↥(projectiveEffectiveCurveHomology Y.over) degM wt d)
    (hz : ∀ x q mb aInf,
    seidelFibrePairing k Y action
        (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
          (seidelFibreGrading k (ComplexPoint Y.over)) _ degM wt d q mb (Z x)) aInf =
      ∑ᶠ t : ↥(projectiveEffectiveCurveHomology Y.over) × BulkIndex[d] × BulkIndex[d],
        if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
          ((bulkKoszulSign (fun a => (d a : ℤ))
            ((bulkIndexExponent t.2.1).toMultiset.sort ++
              (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
            seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
              (-β + ordinary q - ordinary Δ - ordinary t.1) (bulkIndexExponent t.2.2)
              (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint Y.over))
                (seidelFibreGrading 0 (ComplexPoint Y.over)) _ degM wt d t.1 t.2.1 x) aInf
        else 0) :
    ∃! F, IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F := by
  classical
  let M := ↥(projectiveEffectiveCurveHomology Y.over)
  let := gradedNovikovBulkModule ℂ (SeidelFibreCohomology k (ComplexPoint Y.over))
    (seidelFibreGrading k (ComplexPoint Y.over)) M degM wt d hwt
  obtain ⟨F, hF, hcoeff⟩ := gradedNovikovBulk_localize_numerator ℂ
    (SeidelFibreCohomology k (ComplexPoint Y.over))
    (seidelFibreGrading k (ComplexPoint Y.over)) M degM wt hwt d Δ Z
  suffices h : IsSeidelCorrespondence action E d e degM wt hwt ordinary hordinary β βbar hβbar hk F from
    ⟨F, h, fun G hG => masterSeidelCorrespondence_unique_of_separating action E d e degM
      wt hwt ordinary hordinary β βbar hβbar hk (seidelFibrePairing_separating k Y action) G F hG h⟩
  intro x
  refine ⟨⟨Δ, Z x, hF x⟩, ?_⟩
  intro δ y hy q mb aInf
  rw [hcoeff x δ y hy q mb]
  by_cases hp : ∃ p : M, p + δ = q + Δ
  · obtain ⟨p, hp⟩ := hp
    let : Subsingleton {r : M // r + δ = q + Δ} :=
      ⟨fun a b => Subtype.ext (add_right_cancel (a.2.trans b.2.symm))⟩
    let : Unique {r : M // r + δ = q + Δ} := uniqueOfSubsingleton ⟨p, hp⟩
    have eq : -β + ordinary p - ordinary Δ = -β + ordinary q - ordinary δ := by
      have h := congrArg ordinary hp
      rw [map_add, map_add] at h
      calc
        _ = -β + (ordinary p + ordinary δ) - ordinary Δ - ordinary δ := by abel
        _ = _ := by rw [h]; abel
    rw [finsum_unique]
    exact (hz x p mb aInf).trans (by simp only [eq])
  · let : IsEmpty {r : M // r + δ = q + Δ} := ⟨fun r => hp ⟨r.val, r.property⟩⟩
    rw [finsum_of_isEmpty, map_zero, LinearMap.zero_apply]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    split
    · suffices hz' : ∀ m a, seidelSectionCoefficient E e (fun j => decide (d j % 2 = 1))
          (-β + ordinary q - ordinary δ - ordinary t.1) m a aInf = 0 by
        rw [hz', smul_zero]
      intro m a
      by_contra hn
      obtain ⟨ε, he⟩ := seidelSectionCoefficient_exists_section_of_ne_zero E e _ _ m a aInf hn
      obtain ⟨p, heq⟩ := hs q δ t.1 ε he
      exact hp ⟨p + t.1, by rw [heq]; abel⟩
    · rfl

end

end HodgeAtoms
