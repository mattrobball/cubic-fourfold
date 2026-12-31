module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- In the signed series ring data, the product of an element of homogeneous degree
`w` with an element of homogeneous degree `0` again lies in degree `w`, and the
homogeneous subgroups span the whole ring. -/
theorem signedSeriesRingData_mul_mem_zero_right_and_span_eq_top
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (pieces : ℤ → Submodule k R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J] (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j) :
    (∀ (w : ℤ) (c s : (signedSeriesRingData pieces d ε hEven hParity).1),
      c ∈ (signedSeriesRingData pieces d ε hEven hParity).2.2 w →
      s ∈ (signedSeriesRingData pieces d ε hEven hParity).2.2 0 →
      c * s ∈ (signedSeriesRingData pieces d ε hEven hParity).2.2 w) ∧
    (⨆ v, (signedSeriesRingData pieces d ε hEven hParity).2.2 v) = ⊤ := by
  have generic : ∀ (family : ℤ → Type _) (inst : ∀ w, AddCommGroup (family w))
      (g : @DirectSum.GRing ℤ family _ inst),
      letI : ∀ w, AddCommGroup (family w) := inst
      letI : DirectSum.GRing family := g
      (∀ (w : ℤ) (c s : DirectSum ℤ family),
        c ∈ (DirectSum.of family w).range → s ∈ (DirectSum.of family 0).range →
        c * s ∈ (DirectSum.of family w).range) ∧
      (⨆ v, (DirectSum.of family v).range) = ⊤ := by
    intro family inst g
    letI : ∀ w, AddCommGroup (family w) := inst
    letI : DirectSum.GRing family := g
    constructor
    · intro w c s hc hs
      obtain ⟨u, hu⟩ := hc
      obtain ⟨v, hv⟩ := hs
      rw [← hu, ← hv, DirectSum.of_mul_of]
      have hrange : (DirectSum.of family (w + 0)).range =
          (DirectSum.of family w).range := by rw [add_zero]
      rw [← hrange]
      exact ⟨GradedMonoid.GMul.mul u v, rfl⟩
    · erw [AddSubgroup.eq_top_iff']
      intro x
      induction x using DirectSum.induction_on with
      | zero => exact AddSubgroup.zero_mem _
      | of v u => exact AddSubgroup.mem_iSup_of_mem v ⟨u, rfl⟩
      | add x y hx hy => exact AddSubgroup.add_mem _ hx hy
  dsimp only [signedSeriesRingData]
  exact generic _ _ _

end HodgeAtoms
