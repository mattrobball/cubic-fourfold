module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation

public section

namespace HodgeAtoms

local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- A nonzero homogeneous linear form in the two parameters is a unit of the homogeneous
localization. -/
@[blueprint "HodgeAtoms.homogeneousParameter_linear_isUnit"]
theorem homogeneousParameter_linear_isUnit (u v : ℂ) (h : u ≠ 0 ∨ v ≠ 0) :
    IsUnit (algebraMap P A (MvPolynomial.C u * MvPolynomial.X false +
      MvPolynomial.C v * MvPolynomial.X true)) := by
  have hne : (MvPolynomial.C u * MvPolynomial.X false +
      MvPolynomial.C v * MvPolynomial.X true : P) ≠ 0 := by
    intro h0
    have hf := congrArg (MvPolynomial.eval (fun i : Bool => if i then (0 : ℂ) else 1)) h0
    have ht := congrArg (MvPolynomial.eval (fun i : Bool => if i then (1 : ℂ) else 0)) h0
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero, if_true,
      Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero, zero_add] at hf ht
    exact h.elim (fun k => k hf) (fun k => k ht)
  have hhom : (MvPolynomial.C u * MvPolynomial.X false +
      MvPolynomial.C v * MvPolynomial.X true : P).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ false).C_mul u).add
      ((MvPolynomial.isHomogeneous_X ℂ true).C_mul v)
  exact IsLocalization.map_units A
    (⟨_, Submonoid.subset_closure ⟨hne, 1, hhom⟩⟩ : Submonoid.closure
      {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})

end HodgeAtoms
