module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
import all TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal

public section

namespace HodgeAtoms

universe u v w

/-- The fixed-point ideal of a comodule over a monoid algebra is the ideal spanned by the
weight submodules of nontrivial weight. -/
theorem comoduleFixedPointIdeal_eq_span {R : Type u} {M : Type v} {A : Type w}
    [CommRing R] [Monoid M] [CommRing A] [Algebra R A]
    [TauCeti.Comodule R (MonoidAlgebra R M) A] :
    TauCeti.Comodule.fixedPointIdeal R M A =
      Ideal.span (⋃ m ∈ ({1}ᶜ : Set M), (TauCeti.Comodule.weightSpace R M A m : Set A)) := by
  rfl

end HodgeAtoms
