module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

namespace HodgeAtoms

/-- Pairs of exponents `(i, j)` with `i, j ≤ n` and `2i + 2j ≤ k`. -/
abbrev stageIndex (n k : ℕ) : Type :=
  {p : ℕ × ℕ // p.1 ≤ n ∧ p.2 ≤ n ∧ 2 * p.1 + 2 * p.2 ≤ k}

/-- Reindexing a direct sum over `stageIndex n k` (pairs `(a, b)` with `a, b ≤ n` and
`2a + 2b ≤ k`), with summand `M (k - 2a - 2b)` at `(a, b)`, as an iterated direct sum
over `a` with `a ≤ n` and `2a ≤ k` and then `b` with `b ≤ n` and `2b ≤ k - 2a`: the
`ℂ`-linear equivalence sends `DirectSum.of _ (a, b) x` to the element supported on the
`a` summand and then the `b` summand with the same value `x`. -/
theorem stageIndexDirectSumEquiv {M : ℕ → Type*} [∀ d, AddCommMonoid (M d)]
    [∀ d, Module ℂ (M d)] (n k : ℕ) :
    ∃ σ : DirectSum (stageIndex n k) (fun p => M (k - 2 * p.1.1 - 2 * p.1.2)) ≃ₗ[ℂ]
        DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
          (fun i => DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}
            (fun j => M (k - 2 * i.1 - 2 * j.1))),
      ∀ (p : stageIndex n k) (a : M (k - 2 * p.1.1 - 2 * p.1.2)),
        σ (DirectSum.of _ p a) =
          DirectSum.of _ (⟨p.1.1, p.2.1, by have := p.2.2; omega⟩ :
              {j : ℕ // j ≤ n ∧ 2 * j ≤ k})
            (DirectSum.of _ (⟨p.1.2, p.2.2.1, by have := p.2.2; omega⟩ :
              {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * p.1.1}) a) := by
  classical
  let eIdx : stageIndex n k ≃
      Σ i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k}, {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1, by have := p.2.2; omega⟩,
        ⟨p.1.2, p.2.2.1, by show 2 * p.1.2 ≤ k - 2 * p.1.1; have := p.2.2; omega⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2.1, q.2.2.1,
        by have h1 := q.1.2.2; have h2 := q.2.2.2; omega⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun q => by
        obtain ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩ := q
        rfl }
  have hcomp : ∀ (f : DirectSum (Σ i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k},
        {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1})
        (fun q => M (k - 2 * q.1.1 - 2 * q.2.1)))
      (i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k})
      (j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}),
      (DirectSum.sigmaLcurryEquiv ℂ
        (δ := fun (i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k}) (j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) => M (k - 2 * i.1 - 2 * j.1)) f) i j = f ⟨i, j⟩ :=
    fun f i j => rfl
  have step1 : ∀ (p : stageIndex n k) (a : M (k - 2 * p.1.1 - 2 * p.1.2)),
      DirectSum.lequivCongrLeft ℂ
        (M := fun p : stageIndex n k => M (k - 2 * p.1.1 - 2 * p.1.2)) eIdx
        (DirectSum.of _ p a) =
        DirectSum.of (fun q => M (k - 2 * q.1.1 - 2 * q.2.1)) (eIdx p) a := by
    intro p a
    ext q
    rw [DirectSum.lequivCongrLeft_apply]
    by_cases hq : eIdx.symm q = p
    · subst hq
      have hsigma : (⟨eIdx (eIdx.symm q), a⟩ :
            Sigma (fun q => M (k - 2 * q.1.1 - 2 * q.2.1))) = ⟨q, a⟩ :=
        Sigma.ext (eIdx.apply_symm_apply q) HEq.rfl
      rw [DirectSum.of_eq_same]
      exact ((congrArg (fun f => f q)
        (DFinsupp.single_eq_of_sigma_eq hsigma)).trans
        (DirectSum.of_eq_same _ _)).symm
    · have hq2 : q ≠ eIdx p := fun h => hq (by rw [h]; exact eIdx.left_inv p)
      rw [DirectSum.of_eq_of_ne _ _ _ hq, DirectSum.of_eq_of_ne _ _ _ hq2]
  have step2 : ∀ (q : Σ i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k},
        {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) (a : M (k - 2 * q.1.1 - 2 * q.2.1)),
      DirectSum.sigmaLcurryEquiv ℂ
        (δ := fun (i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k}) (j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) => M (k - 2 * i.1 - 2 * j.1))
        (DirectSum.of _ q a) =
        DirectSum.of _ q.1 (DirectSum.of _ q.2 a) := by
    rintro ⟨i₀, j₀⟩ a
    ext i j
    rw [hcomp]
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = j₀
      · subst hj
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hne : (⟨i, j⟩ : Σ i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k},
            {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) ≠ ⟨i, j₀⟩ := by
          intro h
          exact hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ hj]
    · have hne : (⟨i, j⟩ : Σ i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k},
          {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) ≠ ⟨i₀, j₀⟩ :=
        fun h => hi (congrArg Sigma.fst h)
      rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ hi,
        DFinsupp.zero_apply]
  refine ⟨(DirectSum.lequivCongrLeft ℂ
    (M := fun p : stageIndex n k => M (k - 2 * p.1.1 - 2 * p.1.2)) eIdx).trans
    (DirectSum.sigmaLcurryEquiv ℂ (δ := fun (i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k}) (j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}) => M (k - 2 * i.1 - 2 * j.1))), fun p a => ?_⟩
  rw [LinearEquiv.trans_apply, step1 p a, step2 (eIdx p) a]
  rfl

end HodgeAtoms
