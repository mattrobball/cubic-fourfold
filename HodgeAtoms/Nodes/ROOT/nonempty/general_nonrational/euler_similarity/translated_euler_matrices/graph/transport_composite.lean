module

public import Mathlib.Algebra.Category.AlgCat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport

public section
open CategoryTheory

namespace HodgeAtoms

/-- Transport a composite coefficient map to an equal algebra without unfolding
the ring homomorphism or the equality of completed algebras at the application. -/
theorem heq_algHom_comp_eqToIso {R A C : Type} [CommRing R] [Ring A] [Algebra R A]
    [Semiring C] {B D : AlgCat R} (h : B = D)
    (φ : A →ₐ[R] B) (ψ : C →+* A) (x : C) :
    HEq (φ (ψ x)) ((eqToIso h).toAlgEquiv ((φ.toRingHom.comp ψ) x)) :=
  heq_eqToIso_toAlgEquiv h ((φ.toRingHom.comp ψ) x)

end HodgeAtoms
