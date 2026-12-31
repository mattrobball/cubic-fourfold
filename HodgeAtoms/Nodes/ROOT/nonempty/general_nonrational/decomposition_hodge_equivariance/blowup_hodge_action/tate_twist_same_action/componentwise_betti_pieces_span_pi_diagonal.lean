module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Pi

@[expose] public noncomputable section

namespace HodgeAtoms.TwistInvariance

/-- A finite product of families of submodules spans if each coordinate family spans. -/
@[blueprint "componentwise_betti_pieces_span_pi_diagonal"]
theorem componentwiseBettiPiecesSpanPiDiagonal
    {R : Type*} [Semiring R] {I : Type*} [Finite I] {J : Type*}
    {V : Type*} [AddCommMonoid V] [Module R V]
    {W : I → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (e : V ≃ₗ[R] ∀ i, W i)
    (M : J → Submodule R V)
    (S : ∀ i, J → Submodule R (W i))
    (hmap : ∀ j : J,
      Submodule.map e.toLinearMap (M j) =
        Submodule.pi Set.univ (fun i => S i j))
    (hspan : ∀ i, iSup (S i) = ⊤) :
    iSup M = ⊤ := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  apply Submodule.eq_top_iff'.mpr
  intro v
  have hw : e v ∈ ⨆ j, Submodule.pi Set.univ fun i => S i j := by
    have hcoord : ∀ i, Pi.single i ((e v) i) ∈
        ⨆ j, Submodule.pi Set.univ fun i' => S i' j := by
      intro i
      refine Submodule.iSup_induction (fun j => S i j)
        (motive := fun y => Pi.single i y ∈ ⨆ j, Submodule.pi Set.univ fun i' => S i' j)
        (x := (e v) i) ?_ ?_ ?_ ?_
      · have hx : (e v) i ∈ ⨆ j, S i j := by
          rw [hspan i]
          exact Submodule.mem_top
        exact hx
      · intro j y hy
        apply Submodule.mem_iSup_of_mem j
        rw [Submodule.mem_pi]
        intro i' _
        by_cases h : i' = i
        · subst h
          rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _
      · rw [Pi.single_zero]
        exact zero_mem _
      · intro x y hx hy
        rw [Pi.single_add]
        exact add_mem hx hy
    have hwsum : e v = ∑ i, Pi.single i ((e v) i) := by
      funext i
      rw [Finset.sum_apply]
      exact (Fintype.sum_pi_single i (e v)).symm
    rw [hwsum]
    exact Submodule.sum_mem _ fun i _ => hcoord i
  have hmap' : e v ∈ Submodule.map e.toLinearMap (iSup M) := by
    rw [Submodule.map_iSup]
    simpa only [hmap] using hw
  obtain ⟨u, hu, h_eq⟩ := Submodule.mem_map.mp hmap'
  have h_eq2 : u = v := e.injective h_eq
  rwa [h_eq2] at hu

end HodgeAtoms.TwistInvariance
