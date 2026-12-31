module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

public noncomputable section

open scoped BigOperators
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

section Germ

variable {K A : Type} [CommRing K] [Ring A] [Algebra K A] [SupercommutativeRing A]
  [TopologicalSpace A] {L : ℕ} (degree : Fin L → ℕ)

/-- The evaluation of a family of coefficients of ordered descendant monomials at the coordinates
`τ`: the sum `Σ_m τ^m f_m`, with the coordinates multiplied in increasing order. -/
def germEvaluation (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (τ : ℕ → Fin L → A) : A :=
  ∑' m, ((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod * f m

/-- The displacements of the formal germ over `A`: families, indexed by an arbitrary label
type `ι` with integer-valued degrees `deg`, of total degree two with coefficients `τ_k^i` of
`φ_i z^k`, `k ≥ 0`, that are topologically nilpotent and of which only finitely many lie outside
any neighbourhood of zero. -/
def germDisplacements {ι : Type*} (deg : ι → ℤ) : Set (ℕ → ι → A) :=
  {τ | (∀ (k : ℕ) i, τ k i ∈ SupercommutativeRing.grading (A := A)
        (2 - deg i - 2 * (k : ℤ), -(deg i : ZMod 2))) ∧
      (∀ k i, IsTopologicallyNilpotent (τ k i)) ∧
      ∀ U ∈ nhds (0 : A), {j : ℕ × ι | τ j.1 j.2 ∉ U}.Finite}

/-- The loop `z · 1 + τ(z) + p(τ)` of the graph of the differential of a formal potential, as the
family of its coefficients of `φ_i z^k`, `k` an integer, written on the left. Here `dual` gives the
coordinates of the dual basis `φ^a` with `B(φ_b, φ^a) = δ_(b,a)`, and
`p(τ) = Σ_(k,a) (-1)^k φ^a z^(-k-1) ∂F/∂t_k^a` with the derivative moved to the left of `φ^a`. -/
def germGraphPoint (unitIndex : Fin L) (dual : Fin L → Fin L → K)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (τ : ℕ → Fin L → A) : ℤ → Fin L → A := fun n b =>
  if 0 ≤ n then τ n.toNat b + (if n = 1 ∧ b = unitIndex then 1 else 0)
  else
    let k := (-n - 1).toNat
    ∑ a, algebraMap K A (dual a b) * (-1 : A) ^ (k + degree a) *
      germEvaluation (coordinateLeftDerivative (fun j => (degree (ofLex j).2 : ℤ))
        (toLex (k, a)) F) τ

/-- The points over `A` of the formal graph of the differential of a potential in the
dilaton-shifted descendant coordinates. -/
@[blueprint "formal_germ_graph"]
def formalGermGraph (unitIndex : Fin L) (dual : Fin L → Fin L → K)
    (F : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) : Set (ℤ → Fin L → A) :=
  germGraphPoint degree unitIndex dual F '' germDisplacements (fun i => (degree i : ℤ))

end Germ

end HodgeAtoms
