module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.Rat

/-!
# A big algebraically closed field of prescribed characteristic

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_centre_index`:
for a carrier `C` and an index `q` (`none` for characteristic zero, `some p` for a prime `p`),
`bigField C q` is the algebraic closure of the rational function field in variables indexed by
`C` over the prime field of characteristic `q` (the rationals for `none`, `ZMod p` for
`some p`). It is transparent (`abbrev`) so users can unfold it and find its instances.
-/

public section

namespace HodgeAtoms.Stack

universe u

/-- The algebraic closure of the rational function field in variables indexed by `C` over the
prime field of characteristic `q`: over `ℚ` for `q = none`, over `ZMod p` for `q = some p`.
Transparent so its unfolding and instances are available to users. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_big_field"]
abbrev bigField (C : Type u) (q : Option {p : ℕ // p.Prime}) : Type u :=
  match q with
  | none => AlgebraicClosure (FractionRing (MvPolynomial C ℚ))
  | some p =>
    letI : Fact p.1.Prime := ⟨p.2⟩
    AlgebraicClosure (FractionRing (MvPolynomial C (ZMod p.1)))

noncomputable instance bigFieldField (C : Type u) (q : Option {p : ℕ // p.Prime}) :
    Field (bigField C q) := by
  cases q with
  | none => infer_instance
  | some p =>
    haveI : Fact p.1.Prime := ⟨p.2⟩
    infer_instance

noncomputable instance bigFieldIsAlgClosed (C : Type u) (q : Option {p : ℕ // p.Prime}) :
    IsAlgClosed (bigField C q) := by
  cases q with
  | none => infer_instance
  | some p =>
    haveI : Fact p.1.Prime := ⟨p.2⟩
    infer_instance

end HodgeAtoms.Stack
