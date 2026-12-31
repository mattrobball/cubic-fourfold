module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Unfold `OrdinaryFourierSolutionValue` directly in terms of `ordinaryFourierSolutionRawTerm`. -/
theorem ordinaryFourierSolutionValue_def_rawTerm (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out ↔
      let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let D := effectiveNumericalCurveClasses Y.structureMap
      ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
        OrdinaryFundamentalSolutionInputs Y B cor ∧
        ∀ (N : ℕ) (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ),
          (∀ a, ∃ c, b a = DirectSum.of _ (deg a) c) →
          ∀ l m z,
          let term := ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z
          (Function.support term).Finite ∧ out l m z = ∑ᶠ t, term t := by
  rfl

open scoped Classical in
/-- Unfold `OrdinaryFourierSolutionValue`: with the specified numerical `exponent` map and scalar
`character`, the fundamental solution inputs, and, for every homogeneous basis, the
coefficientwise identity in which each term carries its bulk Koszul sign and its own
`character d`, the contribution support is finite before the finite sum is taken. -/
theorem ordinaryFourierSolutionValue_def (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    let S := L × (J →₀ ℕ)
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out ↔
      ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
        OrdinaryFundamentalSolutionInputs Y B cor ∧
        ∀ (N : ℕ) (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ),
          (∀ a, ∃ c, b a = DirectSum.of _ (deg a) c) →
          ∀ l m z,
          let term (t : D × ℕ × Fin N × S × List (Fin N × S)) : H := Id.run do
            let (d, k, a, vIndex, factors) := t
            let labels := factors.map Prod.fst
            let positions := factors.map Prod.snd
            let blocks := vIndex :: positions
            if exponent d + (blocks.map Prod.fst).sum ≠ l ∨ (blocks.map Prod.snd).sum ≠ m ∨
                (k : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) ∨
                (∃ j, Odd (bulkDegree j) ∧ 1 < m j) then return 0
            let word := blocks.flatMap fun x => x.2.toMultiset.sort
            let sign : ℂ := bulkKoszulSign bulkDegree word.get
            let coeff := ((b.repr ((v vIndex.1 vIndex.2).coeff k)) a) *
              (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod
            let powers := (labels : Multiset (Fin N)).toFinsupp
            let odd (j : Fin N) := decide (deg j % 2 = 1)
            return (sign * character d * coeff) •
              genusZeroFundamentalSolution B b odd cor (b a) (odd a) d powers ((k : ℤ) - z).toNat
          (Function.support term).Finite ∧ out l m z = ∑ᶠ t, term t := by
  dsimp only
  rw [ordinaryFourierSolutionValue_def_rawTerm]
  dsimp only
  refine exists_congr fun B => exists_congr fun cor => and_congr_right fun _ =>
    forall_congr' fun N => forall_congr' fun b => forall_congr' fun deg =>
      forall_congr' fun _ => forall_congr' fun l => forall_congr' fun m =>
        forall_congr' fun z => ?_
  have hterm :
      ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z =
        fun t => Id.run do
          let (d, k, a, vIndex, factors) := t
          let labels := factors.map Prod.fst
          let positions := factors.map Prod.snd
          let blocks := vIndex :: positions
          if exponent d + (blocks.map Prod.fst).sum ≠ l ∨ (blocks.map Prod.snd).sum ≠ m ∨
              (k : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) ∨
              (∃ j, Odd (bulkDegree j) ∧ 1 < m j) then return 0
          let word := blocks.flatMap fun x => x.2.toMultiset.sort
          let sign : ℂ := bulkKoszulSign bulkDegree word.get
          let coeff := ((b.repr ((v vIndex.1 vIndex.2).coeff k)) a) *
            (factors.map fun x => b.repr (τ x.2.1 x.2.2) x.1).prod
          let powers := (labels : Multiset (Fin N)).toFinsupp
          let odd (j : Fin N) := decide (deg j % 2 = 1)
          return (sign * character d * coeff) •
            genusZeroFundamentalSolution B b odd cor (b a) (odd a) d powers ((k : ℤ) - z).toNat := by
    funext t
    rcases t with ⟨d, k, a, vIndex, factors⟩
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only [Id.run, bind, pure]
  exact iff_of_eq (by rw [hterm])

end HodgeAtoms
