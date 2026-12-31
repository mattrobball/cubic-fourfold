module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.universal_generator
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The homogeneous ideal spanned by the universal polynomials of a degree profile. -/
@[blueprint "projective_universal_generator_ideal"]
noncomputable def universalGeneratorIdeal {σ ι : Type} [Finite σ]
    (R : Type) [CommRing R] (degrees : ι → ℕ) :
    HomogeneousIdeal (homogeneousSubmodule σ
      (MvPolynomial (Σ i, {m : σ →₀ ℕ // m.degree = degrees i}) R)) :=
  ⟨Ideal.span (Set.range fun j => (universalHomogeneousGenerator R degrees j).1),
    Ideal.homogeneous_span _ _ (by
      rintro _ ⟨j, rfl⟩
      exact ⟨degrees j, (universalHomogeneousGenerator R degrees j).2⟩)⟩

/-- The underlying ideal of the universal generator ideal is the span of the equations. -/
theorem universalGeneratorIdeal_toIdeal {σ ι : Type} [Finite σ]
    (R : Type) [CommRing R] (d : ι → ℕ) :
    (universalGeneratorIdeal (σ := σ) R d).toIdeal =
      Ideal.span (Set.range fun j => (universalHomogeneousGenerator (σ := σ) R d j).1) := by
  rfl

/-- Applying coefficient evaluation to the universal ideal gives the ideal spanned by the
specialized polynomials. -/
theorem universalGeneratorIdeal_map_eval {σ ι : Type} [Finite σ]
    {R : Type} [CommRing R] (d : ι → ℕ) (g : ∀ j, homogeneousSubmodule σ R (d j)) :
    (universalGeneratorIdeal (σ := σ) R d).toIdeal.map
      (map (eval fun v => (g v.1).1.coeff v.2.1)) =
        Ideal.span (Set.range fun j => (g j).1) := by
  rw [universalGeneratorIdeal_toIdeal, Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun h : ι → MvPolynomial σ R => Ideal.span (Set.range h))
    (funext (universalHomogeneousGenerator_map_eval d g))

end HodgeAtoms
