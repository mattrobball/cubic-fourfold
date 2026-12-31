module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace HodgeAtoms

variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V]

/-- The characteristic polynomial `det(T - κ|_{R ⊗ S})` of an `R`-linear endomorphism `κ` of
`R ⊗_K V` that maps the scalar extension of the subspace `S` into itself. The restriction is
computed on the free `R`-module `R ⊗_K S`, identified with its image in `R ⊗_K V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly"]
noncomputable def baseChangeCharpoly [FiniteDimensional K V] (S : Submodule K V)
    (κ : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V))
    (hκ : ∀ x ∈ S.baseChange R, κ x ∈ S.baseChange R) : R[X] :=
  LinearMap.charpoly (R := R) (M := R ⊗[K] S)
    ((Submodule.toBaseChange.toLinearEquiv R S).symm.toLinearMap ∘ₗ κ.restrict hκ ∘ₗ
      (Submodule.toBaseChange.toLinearEquiv R S).toLinearMap)


end HodgeAtoms
