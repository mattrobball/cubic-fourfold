module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a compact complex manifold `X`, if the cup product of the de Rham classes of two closed
smooth complex forms `η` and `α` vanishes, then `η ∧ α` is closed and has zero de Rham class. -/
theorem wedge_deRhamClassMap_eq_zero_of_cup_eq_zero
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
    (p q : ℕ)
    (η : (closedForms E X).1 p)
    (α : (closedForms E X).1 q)
    (hcup0 :
      (TopCat.of X).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl
        (deRhamClassMap (E := E) X p η)
        (deRhamClassMap (E := E) X q α) = 0) :
    ∃ hclosed : (wedgeAlgebra (𝓘(ℝ, E)) X).1 p q η.1 α.1 ∈ (closedForms E X).1 (p + q),
      deRhamClassMap (E := E) X (p + q)
        ⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 p q η.1 α.1, hclosed⟩ = 0 := by
  obtain ⟨⟨hclosed, hcupEq⟩, -⟩ := deRhamMultiplicative (E := E) X p q η α
  refine ⟨hclosed, ?_⟩
  rw [hcupEq]
  exact hcup0

end HodgeAtoms
