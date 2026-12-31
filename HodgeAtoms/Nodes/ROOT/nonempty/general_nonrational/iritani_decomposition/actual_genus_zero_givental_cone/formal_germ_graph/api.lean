module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph

public section

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum

namespace HodgeAtoms

variable {A : Type} [Ring A] [SupercommutativeRing A] [TopologicalSpace A]

/-- Unfolding equation for membership in `germDisplacements`: a coefficient family
`τ` lies in the displacement set if and only if each coefficient `τ k i` has the degree
`(2 - deg i - 2k, -deg i)` in the supercommutative grading, is topologically nilpotent, and
only finitely many coefficients lie outside any neighbourhood of zero. -/
theorem mem_germDisplacements_iff {ι : Type*} (deg : ι → ℤ) (τ : ℕ → ι → A) :
    τ ∈ germDisplacements (A := A) deg ↔
      (∀ (k : ℕ) i, τ k i ∈ SupercommutativeRing.grading (A := A)
          (2 - deg i - 2 * (k : ℤ), -(deg i : ZMod 2))) ∧
        (∀ k i, IsTopologicallyNilpotent (τ k i)) ∧
        ∀ U ∈ nhds (0 : A), {j : ℕ × ι | τ j.1 j.2 ∉ U}.Finite :=
  Iff.rfl

/-- Unfolding equation for membership in `formalGermGraph`: a loop `f` lies in the formal
germ graph of a potential `F` in the dilaton-shifted descendant coordinates if and only if it
is the point `germGraphPoint` of the graph at a displacement `τ` of the formal germ. -/
theorem mem_formalGermGraph_iff {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    [SupercommutativeRing A] [TopologicalSpace A]
    {L : ℕ} (degree : Fin L → ℕ) (unitIndex : Fin L) (dual : Fin L → Fin L → K)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (f : ℤ → Fin L → A) :
    f ∈ formalGermGraph degree unitIndex dual F ↔
      ∃ τ ∈ germDisplacements (A := A) (fun i => (degree i : ℤ)),
        germGraphPoint degree unitIndex dual F τ = f :=
  Iff.rfl

/-- On a nonnegative mode `n`, the value of `germGraphPoint` is the input coefficient plus the
dilaton term: `τ n b`, plus `1` when `n = 1` and `b` is the unit index. -/
theorem germGraphPoint_of_nonneg {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    [TopologicalSpace A]
    {L : ℕ} (degree : Fin L → ℕ) (unitIndex : Fin L) (dual : Fin L → Fin L → K)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (τ : ℕ → Fin L → A) {n : ℤ} {b : Fin L} (hn : 0 ≤ n) :
    germGraphPoint degree unitIndex dual F τ n b =
      τ n.toNat b + (if n = 1 ∧ b = unitIndex then 1 else 0) := by
  unfold germGraphPoint
  rw [ite_eq_left hn]

/-- On a negative mode `-q - 1`, the value of `germGraphPoint` is the `b`-coefficient of
`Σ_a φ^a (-1)^(q + deg a) ∂F/∂t_q^a (τ)`: the sum over `a` of `dual a b` times the signed
value of the `t_q^a`-derivative of the potential, evaluated at `τ`. -/
theorem germGraphPoint_of_neg {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    [TopologicalSpace A]
    {L : ℕ} (degree : Fin L → ℕ) (unitIndex : Fin L) (dual : Fin L → Fin L → K)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (τ : ℕ → Fin L → A) {n : ℤ} {b : Fin L} (hn : n < 0) :
    germGraphPoint degree unitIndex dual F τ n b =
      ∑ a, algebraMap K A (dual a b) * (-1 : A) ^ ((-n - 1).toNat + degree a) *
        germEvaluation (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
          (toLex ((-n - 1).toNat, a)) F) τ := by
  unfold germGraphPoint
  rw [ite_eq_right (not_le.mpr hn)]

end HodgeAtoms
