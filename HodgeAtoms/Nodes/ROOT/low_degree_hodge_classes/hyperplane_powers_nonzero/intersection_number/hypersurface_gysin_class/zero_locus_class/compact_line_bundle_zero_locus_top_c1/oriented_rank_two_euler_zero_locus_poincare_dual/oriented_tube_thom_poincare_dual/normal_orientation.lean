module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
import TauCeti.GroupTheory.Perm.Inversion

public section

namespace HodgeAtoms

/-- **Rank-two block swap in an exact sequence.** Let `0 → A → B → C → 0` be a short exact
sequence of finite-dimensional real vector spaces, with `A` of dimension `m` (any `m`,
including `0`) and `C` of dimension `2`. For orientations `q` of `B` indexed by `Fin (2 + m)`
and `p` of `C`, let `o` be the kernel orientation of `A` obtained by first reindexing `q`
along the block swap exchanging the first `2` indices with the last `m` indices, then applying
`Orientation.kerOfExact` with `p`. Then the cokernel orientation of `C` determined by `o` and
by `q` reindexed along `finCongr (Nat.add_comm 2 m)` is `p` itself: the block swap changes
the middle orientation only by the sign `(-1) ^ (2 * m)`, which is `1`. -/
@[blueprint "oriented_tube_thom_poincare_dual_normal_orientation"]
theorem orientedTubeThomPoincareDual_normalOrientation_cokerOfExact_blockSwap_rankTwo
    {m : ℕ} {A B C : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    {f : A →ₗ[ℝ] B} {g : B →ₗ[ℝ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hm : Module.finrank ℝ A = m) (hn : Module.finrank ℝ C = 2)
    (q : Orientation ℝ B (Fin (2 + m))) (p : Orientation ℝ C (Fin 2)) :
    Orientation.cokerOfExact hf hfg hg
        (Orientation.kerOfExact hf hfg hg
          (Orientation.reindex ℝ B
            (finSumFinEquiv.symm.trans
              ((Equiv.sumComm (Fin 2) (Fin m)).trans finSumFinEquiv)) q) p hm hn)
        (Orientation.reindex ℝ B (finCongr (Nat.add_comm 2 m)) q) hm hn = p := by
  -- The permutation comparing the block swap with the plain `finCongr` reindexing is
  -- `finAddFlip` followed by `finCongr (Nat.add_comm m 2)`; its sign is `1`, since the
  -- exponent `2 * m` is even.
  have hsign : Equiv.Perm.sign
      (finAddFlip.trans (finCongr (Nat.add_comm m 2))) = 1 := by
    rw [TauCeti.sign_finAddFlip_trans_finCongr 2 m]
    simp [pow_mul]
  have hreindex_sign : Orientation.reindex ℝ B
      (finAddFlip.trans (finCongr (Nat.add_comm m 2))) q = q := by
    rw [Orientation.reindex_perm, hsign]
    simp
  -- The two `finCongr` maps in that permutation cancel, so composing the permutation with
  -- `finCongr (Nat.add_comm 2 m)` gives back `finAddFlip`.
  have hcongr_cancel : (finCongr (Nat.add_comm m 2)).trans
      (finCongr (Nat.add_comm 2 m)) = Equiv.refl (Fin (m + 2)) := by
    ext i
    simp
  have hflip : (finAddFlip.trans (finCongr (Nat.add_comm m 2))).trans
      (finCongr (Nat.add_comm 2 m)) = finAddFlip := by
    rw [Equiv.trans_assoc, hcongr_cancel, Equiv.trans_refl]
  -- The block swap in the statement is `finAddFlip`, up to associativity of `Equiv.trans`.
  have hblock : (finSumFinEquiv.symm.trans
      ((Equiv.sumComm (Fin 2) (Fin m)).trans finSumFinEquiv)) =
      (finAddFlip.trans (finCongr (Nat.add_comm m 2))).trans
        (finCongr (Nat.add_comm 2 m)) := by
    rw [hflip]
    exact (Equiv.trans_assoc _ _ _).symm
  have hreindex_block : Orientation.reindex ℝ B
      (finSumFinEquiv.symm.trans
        ((Equiv.sumComm (Fin 2) (Fin m)).trans finSumFinEquiv)) q =
      Orientation.reindex ℝ B (finCongr (Nat.add_comm 2 m)) q := by
    rw [hblock, Orientation.reindex_trans, hreindex_sign]
  -- Both orientations are now read off through `Orientation.ofExact`.
  rw [Orientation.cokerOfExact_eq_iff hf hfg hg]
  rw [Orientation.ofExact_kerOfExact hf hfg hg]
  exact hreindex_block

end HodgeAtoms
