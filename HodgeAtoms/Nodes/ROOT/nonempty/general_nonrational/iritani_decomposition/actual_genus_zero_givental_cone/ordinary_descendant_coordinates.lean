module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms.FormalLoop

variable {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- The label of the positive integer `j` among the descendant coordinates `t_k^i` of a basis with
`L` elements, ordered by `k` and then by `i`, with the enumeration beginning at `1`. -/
def coordinateLabel (L : ℕ) [NeZero L] : {a : ℕ // 0 < a} ≃ ℕ × Fin L :=
  Equiv.pnatEquivNat.trans (Nat.divModEquiv L)

/-- The descendant coordinates of an ordered homogeneous basis with `L` elements: the `j`th insertion
is `φ_i z^k` for the `j`th pair `(k, i)`, the pairs being ordered by `k` and then by `i`. -/
@[blueprint "basis_descendant_coordinates"]
def basisDescendantCoordinates {L : ℕ} [NeZero L] (φ : Module.Basis (Fin L) ℂ (⨁ j, V j))
    (degree : Fin L → ℕ) (cls : ∀ i, V (degree i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ V (degree i) (cls i)) : DescendantCoordinates V where
  deg a := degree (coordinateLabel L a).2
  power a := (coordinateLabel L a).1
  cls a := cls (coordinateLabel L a).2
  basis := (Finsupp.basis fun _ : ℕ => φ).reindex
    ((Equiv.sigmaEquivProd ℕ (Fin L)).trans (coordinateLabel L).symm)
  basis_apply a := by
    rw [Module.Basis.reindex_apply, Finsupp.coe_basis]
    simp [hcls]

end HodgeAtoms.FormalLoop
