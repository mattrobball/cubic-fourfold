module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms


/-- Transport a linear endomorphism across an equality of algebra objects. -/
noncomputable def algCatEqTransportLinearMap
    {R : Type*} [CommRing R] {A B : AlgCat R} (h : A = B)
    (f : B →ₗ[R] B) : A →ₗ[R] A :=
  (eqToIso h.symm).toAlgEquiv.toLinearEquiv.conj f


end HodgeAtoms
