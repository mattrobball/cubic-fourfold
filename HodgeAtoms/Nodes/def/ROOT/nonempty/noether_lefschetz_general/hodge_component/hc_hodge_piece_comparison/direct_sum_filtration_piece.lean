module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Recovering bigraded summands from a filtration and conjugation

Let `M` be a finite-dimensional vector space over a field `K` decomposed as an internal direct sum
`M = ⨁_{a + b = n} W(a, b)`, equipped with an involutive `σ`-semilinear map `c` exchanging
`W(a, b)` and `W(b, a)`. If a filtration `F r` contains `W(a, b)` for `r ≤ a` and has dimension at
most `∑_{a + b = n, r ≤ a} dim W(a, b)`, then `F r = ⨆_{a ≥ r} W(a, b)` and every summand is
recovered as `W(a, b) = F a ⊓ (F b).comap c`.
-/

@[expose] public section

namespace HodgeAtoms

/-- For an internal direct sum `M = ⨁_{a + b = n} W(a, b)` with an involutive `σ`-semilinear map
`c` exchanging `W(a, b)` and `W(b, a)`, any family of subspaces `F r` containing `W(a, b)` for
`r ≤ a` and satisfying `finrank (F r) ≤ ∑_{a + b = n, r ≤ a} dims a b` (where
`finrank W(a, b) = dims a b`) recovers every summand as `W(a, b) = F a ⊓ (F b).comap c`. -/
@[blueprint "direct_sum_filtration_piece"]
theorem directSum_filtration_piece
    {K : Type*} [Field K] {σ : K →+* K} [RingHomSurjective σ]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (n : ℕ)
    (W : ↥(Finset.antidiagonal n) → Submodule K M)
    (hW : DirectSum.IsInternal W)
    (c : M →ₛₗ[σ] M)
    (hc_inv : Function.Involutive c)
    (hW_conj : ∀ i : ↥(Finset.antidiagonal n),
      (W i).map c =
        W ⟨(i.1.2, i.1.1),
          Finset.mem_antidiagonal.mpr (by rw [Nat.add_comm]; exact Finset.mem_antidiagonal.mp i.2)⟩)
    (F : ℕ → Submodule K M)
    (dims : ℕ → ℕ → ℕ)
    (hdims : ∀ i : ↥(Finset.antidiagonal n), Module.finrank K (W i) = dims i.1.1 i.1.2)
    (hLe : ∀ (r : ℕ) (i : ↥(Finset.antidiagonal n)), r ≤ i.1.1 → W i ≤ F r)
    (hDim : ∀ r : ℕ,
      Module.finrank K (F r) ≤
        ∑ ij ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1), dims ij.1 ij.2)
    (i₀ : ↥(Finset.antidiagonal n)) :
    W i₀ = F i₀.1.1 ⊓ (F i₀.1.2).comap c := by
  let eDS : (DirectSum ↥(Finset.antidiagonal n) (fun i => W i)) ≃ₗ[K] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW
  have hPartial : ∀ (P : ↥(Finset.antidiagonal n) → Prop),
      let SP : Submodule K M := ⨆ i : {i : ↥(Finset.antidiagonal n) // P i}, W i.1
      (Nonempty ((DirectSum {i : ↥(Finset.antidiagonal n) // P i} (fun i => W i.1)) ≃ₗ[K] SP)) ∧
      (∀ x : M, x ∈ SP ↔ ∀ i, ¬ P i → eDS.symm x i = 0) := by
    intro P SP
    classical
    let embed :
        (DirectSum {i : ↥(Finset.antidiagonal n) // P i} (fun i => W i.1)) →ₗ[K]
          (DirectSum ↥(Finset.antidiagonal n) (fun i => W i)) :=
      DirectSum.toModule K _ _ (fun i => DirectSum.lof K _ (fun j => W j) i.1)
    have hembed_of : ∀ (i : {i : ↥(Finset.antidiagonal n) // P i}) (v : W i.1),
        embed (DirectSum.of (fun k : {k : ↥(Finset.antidiagonal n) // P k} => W k.1) i v) =
          DirectSum.of (fun k : ↥(Finset.antidiagonal n) => W k) i.1 v := by
      intro i v
      dsimp only [embed]
      rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof, DirectSum.lof_eq_of]
    have hembed_apply :
        ∀ (y : DirectSum {i : ↥(Finset.antidiagonal n) // P i} (fun i => W i.1))
          (j : ↥(Finset.antidiagonal n)),
          embed y j = if h : P j then y ⟨j, h⟩ else 0 := by
      intro y j
      induction y using DirectSum.induction_on with
      | zero =>
        rw [map_zero, DirectSum.zero_apply]
        split_ifs <;> rfl
      | of i v =>
        rw [hembed_of]
        by_cases hj : i.1 = j
        · subst hj
          simp only [i.2, ↓reduceDIte, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
          by_cases hp : P j
          · simp only [hp, ↓reduceDIte]
            have hne : ⟨j, hp⟩ ≠ i := fun h => hj (congrArg Subtype.val h).symm
            rw [DirectSum.of_eq_of_ne _ _ _ hne]
          · simp only [hp, ↓reduceDIte]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, DirectSum.add_apply, hy₁, hy₂]
        split_ifs
        · rw [DirectSum.add_apply]
        · rw [add_zero]
    have hembed_inj : Function.Injective embed := by
      intro y₁ y₂ h
      refine DFinsupp.ext fun i => ?_
      have hi := congrArg (fun z => z i.1) h
      rw [hembed_apply, hembed_apply] at hi
      simp only [i.2, ↓reduceDIte] at hi
      exact hi
    let f : (DirectSum {i : ↥(Finset.antidiagonal n) // P i} (fun i => W i.1)) →ₗ[K] M :=
      eDS.toLinearMap.comp embed
    have hf_inj : Function.Injective f := eDS.injective.comp hembed_inj
    have hf_range : LinearMap.range f = SP := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        induction y using DirectSum.induction_on with
        | zero =>
          rw [map_zero]
          exact SP.zero_mem
        | of i v =>
          have hstep :
              f (DirectSum.of (fun k : {k : ↥(Finset.antidiagonal n) // P k} => W k.1) i v) =
                (v : M) := by
            change DirectSum.coeLinearMap W
              (embed (DirectSum.of (fun k : {k : ↥(Finset.antidiagonal n) // P k} => W k.1) i v)) =
              (v : M)
            rw [hembed_of]
            exact DirectSum.coeLinearMap_of W i.1 v
          rw [hstep]
          exact Submodule.mem_iSup_of_mem i v.2
        | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add]
          exact Submodule.add_mem _ hy₁ hy₂
      · refine iSup_le fun i => ?_
        intro x hx
        refine ⟨DirectSum.of (fun k : {k : ↥(Finset.antidiagonal n) // P k} => W k.1) i ⟨x, hx⟩, ?_⟩
        change DirectSum.coeLinearMap W
          (embed (DirectSum.of (fun k : {k : ↥(Finset.antidiagonal n) // P k} => W k.1) i ⟨x, hx⟩)) = x
        rw [hembed_of]
        exact DirectSum.coeLinearMap_of W i.1 ⟨x, hx⟩
    refine ⟨⟨(LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hf_range)⟩, ?_⟩
    intro x
    rw [← hf_range]
    constructor
    · rintro ⟨y, rfl⟩ i hi
      change eDS.symm (eDS (embed y)) i = 0
      rw [LinearEquiv.symm_apply_apply, hembed_apply]
      simp only [hi, ↓reduceDIte]
    · intro hx
      let y : DirectSum {i : ↥(Finset.antidiagonal n) // P i} (fun i => W i.1) :=
        (DirectSum.linearEquivFunOnFintype K _ _).symm (fun i => eDS.symm x i.1)
      refine ⟨y, ?_⟩
      change eDS (embed y) = x
      apply eDS.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      refine DFinsupp.ext fun j => ?_
      rw [hembed_apply]
      by_cases hj : P j
      · simp only [hj, ↓reduceDIte]
        have hy : ((DirectSum.linearEquivFunOnFintype K _ _) y) ⟨j, hj⟩ = eDS.symm x j := by
          dsimp only [y]
          rw [LinearEquiv.apply_symm_apply]
        exact hy
      · simp only [hj, ↓reduceDIte]
        exact (hx j hj).symm
  have hFiltEq : ∀ r : ℕ,
      (⨆ i : {i : ↥(Finset.antidiagonal n) // r ≤ i.1.1}, W i.1) = F r := by
    intro r
    let P : ↥(Finset.antidiagonal n) → Prop := fun i => r ≤ i.1.1
    let Sr : Submodule K M := ⨆ i : {i : ↥(Finset.antidiagonal n) // P i}, W i.1
    have hle : Sr ≤ F r := iSup_le fun i => hLe r i.1 i.2
    obtain ⟨⟨eSr⟩, -⟩ := hPartial P
    have hfinSr : Module.finrank K Sr =
        ∑ ij ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1), dims ij.1 ij.2 := by
      have h1 : Module.finrank K Sr =
          Module.finrank K (∀ i : {i : ↥(Finset.antidiagonal n) // P i}, W i.1) := by
        rw [← eSr.finrank_eq]
        exact (DirectSum.linearEquivFunOnFintype K _ _).finrank_eq
      rw [h1, Module.finrank_pi_fintype]
      simp_rw [hdims]
      refine Finset.sum_bij (fun (i : {i : ↥(Finset.antidiagonal n) // P i}) _ => i.1.1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨i.1.2, i.2⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext (Subtype.ext h)
      · intro ij hij
        rw [Finset.mem_filter] at hij
        exact ⟨⟨⟨ij, hij.1⟩, hij.2⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        rfl
    have hdimle : Module.finrank K (F r) ≤ Module.finrank K Sr := by
      rw [hfinSr]
      exact hDim r
    exact Submodule.eq_of_le_of_finrank_le hle hdimle
  let swap : ↥(Finset.antidiagonal n) → ↥(Finset.antidiagonal n) := fun i =>
    ⟨(i.1.2, i.1.1), Finset.mem_antidiagonal.mpr (by rw [Nat.add_comm]; exact Finset.mem_antidiagonal.mp i.2)⟩
  have hConjFiltEq : ∀ q : ℕ,
      (⨆ i : {i : ↥(Finset.antidiagonal n) // q ≤ i.1.2}, W i.1) = (F q).comap c := by
    intro q
    have hcomap : (F q).comap c = (F q).map c := by
      ext x
      simp only [Submodule.mem_comap, Submodule.mem_map]
      constructor
      · intro hx
        exact ⟨c x, hx, hc_inv x⟩
      · rintro ⟨y, hy, rfl⟩
        rw [hc_inv y]
        exact hy
    rw [hcomap, ← hFiltEq q, Submodule.map_iSup]
    simp_rw [hW_conj]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      refine le_iSup_of_le ⟨swap i.1, i.2⟩ ?_
      exact le_rfl
    · refine iSup_le fun i => ?_
      exact le_iSup_of_le ⟨swap i.1, i.2⟩ le_rfl
  rw [← hFiltEq i₀.1.1, ← hConjFiltEq i₀.1.2]
  obtain ⟨-, hmemP⟩ := hPartial (fun i => i₀.1.1 ≤ i.1.1)
  obtain ⟨-, hmemQ⟩ := hPartial (fun i => i₀.1.2 ≤ i.1.2)
  obtain ⟨-, hmem0⟩ := hPartial (fun i => i = i₀)
  have hWi₀ : (⨆ i : {i : ↥(Finset.antidiagonal n) // i = i₀}, W i.1) = W i₀ := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rw [i.2]
    · exact le_iSup_of_le ⟨i₀, rfl⟩ le_rfl
  rw [← hWi₀]
  ext x
  rw [Submodule.mem_inf, hmem0, hmemP, hmemQ]
  constructor
  · intro hx
    refine ⟨fun i hi => hx i (fun h => hi (by subst h; exact le_rfl)),
            fun i hi => hx i (fun h => hi (by subst h; exact le_rfl))⟩
  · rintro ⟨hp, hq⟩ i hi
    by_cases h1 : i₀.1.1 ≤ i.1.1
    · apply hq i
      intro h2
      apply hi
      have hsum : i.1.1 + i.1.2 = n := Finset.mem_antidiagonal.mp i.2
      have hsum₀ : i₀.1.1 + i₀.1.2 = n := Finset.mem_antidiagonal.mp i₀.2
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · exact hp i h1

end HodgeAtoms
