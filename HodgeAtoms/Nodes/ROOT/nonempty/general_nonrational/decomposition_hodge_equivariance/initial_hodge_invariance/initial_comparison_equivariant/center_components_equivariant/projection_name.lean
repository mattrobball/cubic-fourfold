module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Basic

public section

namespace HodgeAtoms

/-- A reindexed projection, with a new name for the projection. -/
theorem FourierCoefficientReindex.exists_name {L L' J A : Type*} [AddCommMonoid A]
    {e : L → L'} {v : L → J → A} {p : L' → J → A}
    (h : FourierCoefficientReindex e v p) :
    ∃ q, q = p ∧ FourierCoefficientReindex e v q := ⟨p, rfl, h⟩

/-- Equal to an element of a submodule, hence in it. -/
theorem mem_of_eq_coe {M : Type*} [AddCommGroup M] [Module ℂ M] {Q : Submodule ℂ M} {x : Q} {q : M}
    (h : q = (x : M)) : q ∈ Q := h ▸ x.2

end HodgeAtoms
