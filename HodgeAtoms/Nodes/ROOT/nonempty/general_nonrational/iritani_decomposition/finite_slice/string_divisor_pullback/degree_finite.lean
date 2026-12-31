module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.term_finiteness

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A fixed exponent profile determines the Novikov degree. Thus degreewise finiteness
suffices for reduced correlators at topologically nilpotent coordinates. -/
theorem termFinite_of_curveDegreeFinite
    {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (i j k : Fin (L + 1)) (I : Ideal A)
    (u : Fin (L + 1) → A) (hu : ∀ l, u l ∈ 𝒜 ((deg l : ℤ) : ZMod 2))
    (hnil : ∀ l, ∃ N : ℕ, ∀ n ≥ N, u l ^ n ∈ I)
    (Q : effectiveNumericalCurveClasses Y.over.hom → A) (hQ : ∀ c, Q c ∈ 𝒜 0)
    (hfin : ∀ n : ℤ, {c | Q c ∉ I ∧
      actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c = n}.Finite) :
    {p : effectiveNumericalCurveClasses Y.over.hom ×
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
      reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧ Q p.1 *
        (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
          (· ≤ ·)).map (fun l => u l.1 ^ p.2 l)).prod ∉ I}.Finite := by
  obtain ⟨w, hw⟩ := reducedCorrelatorCoefficient_degree Y φ deg hφ i j k
  refine termFinite_of_degreeFinite 𝒜
    (fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} => u l.1)
    (fun l => ((deg l.1 : ℤ) : ZMod 2)) hsc (fun l => hu l.1) Q hQ
    (reducedCorrelatorCoefficient Y φ deg hφ i j k) I (fun l => hnil l.1)
    (actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left)) ?_ hfin
  intro P
  refine ⟨(w - ∑ l, P l • ((2 - (deg l.1 : ℤ), ((deg l.1 : ℤ) : ZMod 2)) :
    ℤ × ZMod 2)).1, fun c hc => ?_⟩
  exact congrArg Prod.fst (eq_sub_of_add_eq (hw c P hc))

end HodgeAtoms
