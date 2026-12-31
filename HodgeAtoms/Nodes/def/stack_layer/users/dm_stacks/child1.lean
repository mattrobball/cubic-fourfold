module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# Integer dimension indices of integral closed substacks

New-layer restatement (stacks over any base schemes, any universe `u`) of the old
`integerDimensionIndex` (stated there over `Spec ℂ`; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For an integral closed substack `D` and an integer dimension index `k`, if the dimensions of a
codimension-one ambient substack `W` and of `D` are represented in `WithBot ℕ∞` by the
integer-index convention (nonnegative integers map to their natural values and negative integers
map to `⊥`), then the dimension hypotheses force `k` to be nonnegative and agree with the
natural-indexed dimensions. -/
@[blueprint "def.stack_layer.users.dm_stacks.child1"]
theorem integerDimensionIndex {B B' : Scheme.{u}} (X : StackOver B) (Y : StackOver B')
    (W : IntegralClosedSubstack X) (D : IntegralClosedSubstack Y) (k : ℤ)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥) :
    0 ≤ k ∧
      W.dimension = ((k.toNat + 1 : ℕ) : WithBot ℕ∞) ∧
      D.dimension = ((k.toNat : ℕ) : WithBot ℕ∞) := by
  have hne : D.dimension ≠ ⊥ := by
    obtain ⟨U, p, hEt, hSurj⟩ := D.etaleAtlas_exists
    have hpt : Nonempty (StackPoints D.W.toStack) := by
      let := dmFiniteTypeProperStacks.pointsTopology D.W.toStack
      have h := D.irreducible
      exact h.toNonempty
    have hgeo : Nonempty (GeometricPoint D.W.toStack) := by
      by_contra hNo
      exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNo).false hpt.some
    obtain ⟨⟨K, t⟩⟩ := hgeo
    obtain ⟨R, π, hπ⟩ := hSurj.2.2 (Spec (CommRingCat.of K)) t
    have hK : Nonempty (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K))
    obtain ⟨v, -⟩ := hπ.surj hK.some
    let r := (R.equiv (Opposite.op π.U)).obj
      ⟨⟨π.a.app (Opposite.op π.U) (CategoryTheory.CategoryStruct.id π.U)⟩⟩
    let g : π.U ⟶ U := r.fst.down.as
    have hU : Nonempty U := ⟨g v⟩
    rw [← D.dimension_eq_atlas U p hEt hSurj]
    intro h
    obtain ⟨x⟩ := hU
    exact (Order.krullDim_eq_bot_iff.mp h).false
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hk : 0 ≤ k := by
    by_contra hk
    exact hne (by rw [hD, ite_eq_right hk])
  refine ⟨hk, ?_, ?_⟩
  · rw [hW, ite_eq_left (by omega)]
    have h : (k + 1).toNat = k.toNat + 1 := by omega
    rw [h]
  · rw [hD, ite_eq_left hk]

end HodgeAtoms.Stack.IntegralSubstack
