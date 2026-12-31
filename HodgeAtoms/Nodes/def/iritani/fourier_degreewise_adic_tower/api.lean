module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower
import all HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower

public section

namespace HodgeAtoms

/-- The weight-`w` piece of the degreewise tower is spanned by the words with first index zero. -/
theorem mem_fourierDegreewiseAdicTower_carrier {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (words : ℤ → ℕ → ℕ → Set V) (w : ℤ) (v : V) :
    v ∈ (fourierDegreewiseAdicTower (k := k) words).1 w ↔
      v ∈ Submodule.span k {x | ∃ j, x ∈ words w 0 j} :=
  Iff.rfl

/-- A vector of the weight-`w` piece lies in level `n` of the degreewise tower exactly when it is a
combination of words with `i + j ≥ n`. -/
theorem mem_fourierDegreewiseAdicTower_level {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (words : ℤ → ℕ → ℕ → Set V) (w : ℤ) (n : ℕ)
    (v : (fourierDegreewiseAdicTower (k := k) words).1 w) :
    v ∈ (fourierDegreewiseAdicTower (k := k) words).2.1 w n ↔
      v.val ∈ Submodule.span k {x | ∃ i j, n ≤ i + j ∧ x ∈ words w i j} :=
  Iff.rfl

end HodgeAtoms
