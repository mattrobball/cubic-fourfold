module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.bicharacter_euler
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.line_cohomology.weights.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.weight_split_index.api

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

section Generic

/-- The `H¹` weight-space dimension of the character `(α, b)` of the linearized `O(-α)` on `ℙ¹`. -/
noncomputable def seidelH1Dim (α b : ℤ) : ℕ :=
  Module.finrank ℂ (seidelLineCohomologyWeightSpace α b true)

/-- The `H⁰` weight-space dimension of the character `(α, b)` of the linearized `O(-α)` on `ℙ¹`. -/
noncomputable def seidelH0Dim (α b : ℤ) : ℕ :=
  Module.finrank ℂ (seidelLineCohomologyWeightSpace α b false)

/-- The inverse Euler factor of a character `(α, b)` for a family of units `e : ℤ → (Subring.center
R)ˣ`: the first factor carries the `H¹` dimension and the second the `H⁰` dimension, as in
[`seidel_weight_split_inverse_euler_index`]. -/
noncomputable def seidelInverseEulerFactor {R : Type*} [CommRing R]
    (e : ℤ → (Subring.center R)ˣ) (χ : ℤ × ℤ) : (Subring.center R)ˣ :=
  if χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
    e χ.1 ^ seidelH1Dim χ.1 χ.2 * (e χ.1)⁻¹ ^ seidelH0Dim χ.1 χ.2
  else 1

theorem seidelInverseEulerFactor_mul {R : Type*} [CommRing R] (e f : ℤ → (Subring.center R)ˣ)
    (χ : ℤ × ℤ) :
    seidelInverseEulerFactor (fun α => e α * f α) χ =
      seidelInverseEulerFactor e χ * seidelInverseEulerFactor f χ := by
  unfold seidelInverseEulerFactor
  simp only
  split_ifs with hχ
  · rw [mul_pow, mul_inv, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  · rw [one_mul]

/-- The product of the inverse Euler factors of a family of units over the character lattice. -/
noncomputable def seidelInverseEulerProduct {R : Type*} [CommRing R]
    (e : ℤ → (Subring.center R)ˣ) : (Subring.center R)ˣ :=
  ∏ᶠ χ : ℤ × ℤ, seidelInverseEulerFactor e χ

/-- The inverse Euler product is multiplicative in the family of units, assuming finite
support of the factors. -/
theorem seidelInverseEulerProduct_mul {R : Type*} [CommRing R] (e f : ℤ → (Subring.center R)ˣ)
    (he : Function.HasFiniteMulSupport (seidelInverseEulerFactor e))
    (hf : Function.HasFiniteMulSupport (seidelInverseEulerFactor f)) :
    seidelInverseEulerProduct (fun α => e α * f α) =
      seidelInverseEulerProduct e * seidelInverseEulerProduct f := by
  unfold seidelInverseEulerProduct
  rw [finprod_congr fun χ => seidelInverseEulerFactor_mul e f χ]
  exact finprod_mul_distrib (f := seidelInverseEulerFactor e)
    (g := seidelInverseEulerFactor f) he hf

/-- Character-lattice product of the lifted inverse Euler factors of a bundle family. -/
noncomputable def seidelLiftedInverseEulerProduct (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ := by
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  classical
  letI : CommRing (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)) :=
    Subring.instCommRingSubtypeMemCenter
  letI : CommMonoid (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ))ˣ :=
    inferInstance
  exact ∏ᶠ χ : ℤ × ℤ,
    if hχ : χ.1 ≠ 0 ∨ χ.2 ≠ 0 then
      (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ) ^ seidelH1Dim χ.1 χ.2 *
        (seidelBundleEulerUnit F (V χ.1) χ.1 χ.2 hχ)⁻¹ ^ seidelH0Dim χ.1 χ.2
    else 1

/-- The split index is the character-lattice product of its lifted inverse Euler factors. -/
theorem seidelWeightSplitInverseEulerIndex_eq_liftedProduct (F : SmoothProjectiveComplexVariety)
    (V : ℤ → FiniteLocallyFreeSheaf F.scheme) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    seidelWeightSplitInverseEulerIndex F V = seidelLiftedInverseEulerProduct F V := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  rw [seidelWeightSplitInverseEulerIndex_def F V]
  unfold seidelLiftedInverseEulerProduct
  rfl

/-- The cohomology weight space is nonzero only when the character lies in a finite range. -/
theorem seidelLineCohomologyWeightSpace_finrank_zero (α b : ℤ)
    (h : ¬ (α ≤ b ∧ b ≤ 0) ∧ ¬ (1 ≤ b ∧ b < α)) (q : Bool) :
    Module.finrank ℂ (seidelLineCohomologyWeightSpace α b q) = 0 := by
  rw [seidelLineCohomologyWeightSpace_finrank α b q]
  by_cases hq : q = true
  · subst hq
    simp only [ite_true]
    split_ifs with h1
    · exact absurd h1 h.2
    · rfl
  · simp only [hq, Bool.false_eq_true, ite_false]
    split_ifs with h2
    · exact absurd h2 h.1
    · rfl

/-- A nontrivial character of the line cohomology has `α ∈ {-1, 0, 1}`: the two weight ranges
`α ≤ b ≤ 0` and `1 ≤ b < α` are nonempty only for `α ≥ 1` and `α ≤ -1`. -/
theorem seidelLineDim_support (α b : ℤ) (h : ¬ (α ≤ b ∧ b ≤ 0) ∧ ¬ (1 ≤ b ∧ b < α)) :
    seidelH1Dim α b = 0 ∧ seidelH0Dim α b = 0 := by
  constructor
  · exact seidelLineCohomologyWeightSpace_finrank_zero α b h true
  · exact seidelLineCohomologyWeightSpace_finrank_zero α b h false

end Generic

end HodgeAtoms
end
