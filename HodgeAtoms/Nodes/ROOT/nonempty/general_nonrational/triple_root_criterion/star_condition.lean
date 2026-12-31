module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

open Polynomial

/-- Condition (★) for a pair of monic polynomials `f, g` over a commutative ring `R`:
with `m` the degree of `g`, the polynomial `g` divides `f ^ m`, `(f') ^ m` and `(f'') ^ m`,
where `f'` and `f''` are the first and second formal derivatives of `f`. -/
@[blueprint "ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition"]
def HodgeAtoms.StarCondition {R : Type*} [CommRing R] (f g : R[X])
    (_hf : f.Monic) (_hg : g.Monic) : Prop :=
  g ∣ f ^ g.natDegree ∧
    g ∣ (derivative f) ^ g.natDegree ∧
    g ∣ (derivative (derivative f)) ^ g.natDegree
