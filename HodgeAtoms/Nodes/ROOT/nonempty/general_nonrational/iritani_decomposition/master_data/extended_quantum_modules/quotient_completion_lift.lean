module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.algCatEqTransportLinearMap
import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

open scoped DirectSum
open CategoryTheory

namespace HodgeAtoms



/-- Transporting an involution across an equality of algebra objects preserves involutivity. -/
theorem algCatEqTransportLinearMap_involutive
    {R : Type*} [CommRing R] {A B : AlgCat R} (h : A = B)
    (f : B →ₗ[R] B) (hf : Function.Involutive f) :
    Function.Involutive (algCatEqTransportLinearMap h f) := by
  cases h
  have hrr : algCatEqTransportLinearMap rfl f = f := by
    ext x
    simp [algCatEqTransportLinearMap, LinearEquiv.conj_apply]
  rw [hrr]
  exact hf

end HodgeAtoms
