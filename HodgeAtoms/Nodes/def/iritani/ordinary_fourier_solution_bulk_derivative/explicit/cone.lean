module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.cone_order
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- For Novikov exponents in a cone with a positive weight and finite sublevel sets: a family over
the cone whose solution value is the left bulk derivative of the value of `v`, shifted by one loop
mode, is `z ∂_a v + (∂_a τ) ⋆_τ v`. -/
theorem eq_bulkVPrime_of_cone
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (cone : AddSubmonoid L) (φ : L →+ ℝ) (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l | l ∈ cone ∧ φ l ≤ B}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFib : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, exponent d ∈ cone)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l ∉ cone → τ l m = 0) (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, l ∉ cone → v l m = 0) (hv' : ∀ l m, l ∉ cone → v' l m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue Y theta exponent (fun _ => 1) τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (a : J)
    (hout' : OrdinaryFourierSolutionValue Y theta exponent (fun _ => 1) τ v'
      (fun l m z => fourierLeftBulkCoefficient theta a m •
        out l (m + Finsupp.single a 1) (z - 1))) :
    v' = bulkVPrime Y theta exponent (fun _ => 1) b deg B cor τ v a := by
  obtain ⟨ρ, hρpos, hρmin⟩ := exists_coneMonomialOrder (J := J) cone φ hφpos hφfin
  have hA : ∀ (l : L) (m : J →₀ ℕ), (l, m) ∉ cone.prod ⊤ → l ∉ cone := fun l m h hl =>
    h (AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩)
  refine eq_bulkVPrime_of_solutionValue Y theta exponent (fun _ => 1) (cone.prod ⊤) τ v out rfl
    (fun _ _ => (one_mul _).symm) hexpAdd hexpFib
    (fun d => AddSubmonoid.mem_prod.mpr ⟨hexpMem d, trivial⟩)
    (fun x hx => finite_lists_prod_cone cone φ hφpos hφfin x hx)
    (fun l m h => hτsupp l m (hA l m h)) (fun l m h => hv l m (hA l m h)) hτ00 hparity hout b deg hb
    B cor hIn a ρ (fun d hd => hρpos _ (hexpMem d) 0 fun h => hd (hexpZero d (congrArg Prod.fst h)))
    (fun l m h => ?_) v' hodd (fun U hU hUA => hρmin U hU fun s hs => ?_) hout'
  · refine hρpos l (by_contra fun hl => h (hτsupp l m hl)) m fun h0 => h ?_
    rw [show l = 0 from congrArg Prod.fst h0, show m = 0 from congrArg Prod.snd h0, hτ00]
  · rcases hUA s hs with h | h
    · exact (AddSubmonoid.mem_prod.mp h).1
    · exact by_contra fun hl => h (hv' s.1 s.2 hl)

end HodgeAtoms
