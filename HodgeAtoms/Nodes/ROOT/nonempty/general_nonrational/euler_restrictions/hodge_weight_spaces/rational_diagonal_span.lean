module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

open scoped DirectSum

namespace HodgeAtoms

/-- An element of the sum of submodules placed in even degrees has its degree `2p` coordinate in
the `p`th submodule and vanishes in odd degrees. -/
theorem mem_iSup_map_lof_even {R : Type*} [Semiring R]
    {M : ℕ → Type*} [∀ n, AddCommMonoid (M n)] [∀ n, Module R (M n)]
    (N : ∀ p : ℕ, Submodule R (M (2 * p))) {z : ⨁ n, M n}
    (hz : z ∈ ⨆ p : ℕ, (N p).map (DirectSum.lof R ℕ M (2 * p))) :
    (∀ p, z (2 * p) ∈ N p) ∧ ∀ n, Odd n → z n = 0 := by
  classical
  induction hz using Submodule.iSup_induction' with
  | mem p₀ y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      constructor
      · intro p
        by_cases hp : p = p₀
        · subst hp
          simpa [DirectSum.lof_eq_of] using hc
        · have hne : 2 * p₀ ≠ 2 * p := by omega
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
          exact Submodule.zero_mem _
      · intro n hn
        have hne : 2 * p₀ ≠ n := by
          rintro rfl
          exact (Nat.not_odd_iff_even.2 (even_two_mul p₀)) hn
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
  | zero => exact ⟨fun _ => by simp, fun _ _ => by simp⟩
  | add a b _ _ ha hb =>
      refine ⟨fun p => ?_, fun n hn => ?_⟩
      · rw [DirectSum.add_apply]
        exact Submodule.add_mem _ (ha.1 p) (hb.1 p)
      · rw [DirectSum.add_apply, ha.2 n hn, hb.2 n hn, add_zero]

/-- Let `j` be degreewise `K`-linear maps between `ℕ`-graded modules where the target also carries
an `L`-module structure, `diag p` `L`-submodules in degree `2p`, and `Hdg p` the `K`-submodules of
elements whose image lies in `diag p`. If `F = (⊕ j) ∘ E` for a `K`-linear equivalence `E`, the
`L`-span of the values of `F` lying in the sum of the `diag p` is the sum over `p` of the `L`-spans
of `j (Hdg p)` in degree `2p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.rational_diagonal_span"]
theorem rationalDiagonalSpan_eq
    {K L : Type*} [Semiring K] [Semiring L]
    {HQ HC : ℕ → Type*} [∀ n, AddCommMonoid (HQ n)] [∀ n, Module K (HQ n)]
    [∀ n, AddCommMonoid (HC n)] [∀ n, Module L (HC n)] [∀ n, Module K (HC n)]
    (j : ∀ n, HQ n →ₗ[K] HC n) (diag : ∀ p : ℕ, Submodule L (HC (2 * p)))
    (Hdg : ∀ p : ℕ, Submodule K (HQ (2 * p)))
    (hHdg : ∀ (p : ℕ) (y : HQ (2 * p)), y ∈ Hdg p ↔ j (2 * p) y ∈ diag p)
    {H : Type*} [AddCommMonoid H] [Module K H] (E : H ≃ₗ[K] ⨁ n, HQ n)
    (F : H → ⨁ n, HC n) (hF : ∀ x, F x = DirectSum.lmap j (E x)) :
    Submodule.span L (Set.range fun x : {x : H // F x ∈ ⨆ p : ℕ,
        (diag p).map (DirectSum.lof L ℕ HC (2 * p))} => F x) =
      ⨆ p : ℕ, (Submodule.span L (Set.range fun x : Hdg p => j (2 * p) x)).map
        (DirectSum.lof L ℕ HC (2 * p)) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨hdiag, hodd⟩ := mem_iSup_map_lof_even diag hx
    have hcoord : ∀ n, (F x) n = j n ((E x) n) := by
      intro n
      rw [hF]
      simp [DirectSum.lmap_apply]
    have hsum : F x = ∑ n ∈ DFinsupp.support (E x),
        DirectSum.lof L ℕ HC n (j n ((E x) n)) := by
      ext m
      rw [DirectSum.sum_apply, hcoord m]
      by_cases hm : m ∈ DFinsupp.support (E x)
      · rw [Finset.sum_eq_single m]
        · simp [DirectSum.lof_eq_of]
        · intro b _ hb
          simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hb.symm]
        · exact fun h => (h hm).elim
      · have hzero : (E x) m = 0 := by simpa using hm
        rw [hzero, map_zero, Finset.sum_eq_zero]
        intro b hb
        have hbm : b ≠ m := fun h => hm (h ▸ hb)
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hbm.symm]
    change F x ∈ _
    rw [hsum]
    refine Submodule.sum_mem _ fun n _ => ?_
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨p, rfl⟩ := hn
      rw [← two_mul]
      have hy : (E x) (2 * p) ∈ Hdg p := (hHdg p _).2 (by
        rw [← hcoord]
        exact hdiag p)
      exact Submodule.mem_iSup_of_mem p
        ⟨_, Submodule.subset_span ⟨⟨_, hy⟩, rfl⟩, rfl⟩
    · have h0 : j n ((E x) n) = 0 := by
        rw [← hcoord]
        exact hodd n hn
      rw [h0, map_zero]
      exact Submodule.zero_mem _
  · refine iSup_le fun p => ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    let x : H := E.symm (DirectSum.lof K ℕ HQ (2 * p) y)
    have hFx : F x = DirectSum.lof L ℕ HC (2 * p) (j (2 * p) y) := by
      rw [hF]
      simp only [x, LinearEquiv.apply_symm_apply]
      ext m
      by_cases hm : m = 2 * p
      · subst hm
        simp [DirectSum.lof_eq_of]
      · have hne : 2 * p ≠ m := fun h => hm h.symm
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
    have hmem : F x ∈ ⨆ p : ℕ, (diag p).map (DirectSum.lof L ℕ HC (2 * p)) := by
      rw [hFx]
      exact Submodule.mem_iSup_of_mem p ⟨_, (hHdg p y).1 y.2, rfl⟩
    exact Submodule.subset_span ⟨⟨x, hmem⟩, hFx⟩

end HodgeAtoms
