module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The class of the constant cocycle `1` is a left unit for the complex singular cup product,
read through linear equivalences to a graded family `H` and a linear functional on `⊕ H_k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.singular_cup_transport_unit"]
theorem singular_cup_transport_unit (T : TopCat.{0}) (H : ℕ → Type) [∀ k, AddCommGroup (H k)]
    [∀ k, Module ℂ (H k)]
    (e : ∀ j : ℕ, (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) ≃ₗ[ℂ] H j)
    (I : DirectSum ℕ H →ₗ[ℂ] ℂ) (q : ℕ)
    (y : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj
      (Opposite.op T)) :
    I (DirectSum.of H (0 + q) (e (0 + q)
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 0 q (0 + q) rfl
          (T.singularCohomologyZeroOne (k := ℂ)) y))) =
      I (DirectSum.of H q (e q y)) := by
  have key : ∀ (n : ℕ) (h : 0 + q = n),
      DirectSum.of H n (e n
        (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 0 q n h
          (T.singularCohomologyZeroOne (k := ℂ)) y)) =
      DirectSum.of H q (e q y) := by
    intro n h
    obtain rfl : q = n := by omega
    have h1 := T.singularCup_singularCohomologyZeroOne_left (k := ℂ)
      (M := 𝟙_ (ModuleCat.{0} ℂ)) h y
    exact congrArg (fun w => DirectSum.of H q (e q w)) h1
  exact congrArg I (key (0 + q) rfl)

end HodgeAtoms
