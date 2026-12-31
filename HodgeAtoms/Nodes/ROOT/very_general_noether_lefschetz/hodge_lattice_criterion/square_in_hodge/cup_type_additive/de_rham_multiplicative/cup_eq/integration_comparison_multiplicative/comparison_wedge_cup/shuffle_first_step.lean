module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_first_step.api

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- First step of a shuffle path: an `(n+1)`-simplex of `Δ[p+1] ⊗ Δ[q+1]` whose coordinates sum
to the index is the cone on the zeroth face in the first factor of an `n`-simplex of
`Δ[p] ⊗ Δ[q+1]`, or the cone on the zeroth face in the second factor of an `n`-simplex of
`Δ[p+1] ⊗ Δ[q]`. -/
@[blueprint "HodgeAtoms.shufflePath_firstStep"]
theorem shufflePath_firstStep (p q n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    let P : ℕ → ℕ → ℕ → Type := fun a b m =>
      {x : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌ // ∀ i, (x.1 i).val + (x.2 i).val = i.val}
    ∃ e : P p (q + 1) n ⊕ P (p + 1) q n ≃ P (p + 1) (q + 1) (n + 1),
      (∀ x : P p (q + 1) n,
        (e (Sum.inl x)).1 =
          SSet.stdSimplex.prodCone
            (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _ x.1)) ∧
      (∀ x : P (p + 1) q n,
        (e (Sum.inr x)).1 =
          SSet.stdSimplex.prodCone
            ((((Δ[p + 1] : SSet.{0}) ◁ (SSet.stdSimplex.δ (0 : Fin (q + 2)))).app _ x.1))) := by
  intro P
  have prodCone_fst_succ : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌) (j : Fin (m + 1)),
      (SSet.stdSimplex.prodCone z).1 j.succ = z.1 j := by
    intro a b m z j
    have h0 : (Δ[a]).δ 0 (SSet.stdSimplex.prodCone z).1 = z.1 :=
      congrArg Prod.fst (SSet.stdSimplex.δ_zero_prodCone z)
    have hj := congrArg (fun s => s j) h0
    rw [SSet.stdSimplex.δ_apply, Fin.succAbove_zero] at hj
    exact hj
  have prodCone_snd_succ : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌) (j : Fin (m + 1)),
      (SSet.stdSimplex.prodCone z).2 j.succ = z.2 j := by
    intro a b m z j
    have h0 : (Δ[b]).δ 0 (SSet.stdSimplex.prodCone z).2 = z.2 :=
      congrArg Prod.snd (SSet.stdSimplex.δ_zero_prodCone z)
    have hj := congrArg (fun s => s j) h0
    rw [SSet.stdSimplex.δ_apply, Fin.succAbove_zero] at hj
    exact hj
  have prodCone_fst_zero : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌),
      (SSet.stdSimplex.prodCone z).1 0 = 0 :=
    fun z => (prodCone_zero z).1
  have prodCone_snd_zero : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌),
      (SSet.stdSimplex.prodCone z).2 0 = 0 :=
    fun z => (prodCone_zero z).2
  have succ_mono : ∀ {m : ℕ} {x y : Fin m}, x ≤ y → x.succ ≤ y.succ := by
    intro m x y hxy
    rw [Fin.le_def] at hxy ⊢
    simp only [Fin.val_succ]
    omega
  have hL : ∀ x : P p (q + 1) n, ∀ i : Fin (n + 2),
      ((SSet.stdSimplex.prodCone
        (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _ x.1)).1 i).val +
      ((SSet.stdSimplex.prodCone
        (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _ x.1)).2 i).val =
        i.val := by
    intro x i
    cases i using Fin.cases with
    | zero =>
      rw [prodCone_fst_zero, prodCone_snd_zero]
      simp
    | succ j =>
      rw [prodCone_fst_succ, prodCone_snd_succ]
      show ((x.1.1 j).succ).val + (x.1.2 j).val = j.succ.val
      simp only [Fin.val_succ]
      have hx := x.2 j
      omega
  have hR : ∀ x : P (p + 1) q n, ∀ i : Fin (n + 2),
      ((SSet.stdSimplex.prodCone
        (((Δ[p + 1] : SSet.{0}) ◁ (SSet.stdSimplex.δ (0 : Fin (q + 2)))).app _ x.1)).1 i).val +
      ((SSet.stdSimplex.prodCone
        (((Δ[p + 1] : SSet.{0}) ◁ (SSet.stdSimplex.δ (0 : Fin (q + 2)))).app _ x.1)).2 i).val =
        i.val := by
    intro x i
    cases i using Fin.cases with
    | zero =>
      rw [prodCone_fst_zero, prodCone_snd_zero]
      simp
    | succ j =>
      rw [prodCone_fst_succ, prodCone_snd_succ]
      show (x.1.1 j).val + ((x.1.2 j).succ).val = j.succ.val
      simp only [Fin.val_succ]
      have hx := x.2 j
      omega
  let f : P p (q + 1) n ⊕ P (p + 1) q n → P (p + 1) (q + 1) (n + 1) := fun s =>
    match s with
    | Sum.inl x =>
      ⟨SSet.stdSimplex.prodCone
        (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _ x.1), hL x⟩
    | Sum.inr x =>
      ⟨SSet.stdSimplex.prodCone
        (((Δ[p + 1] : SSet.{0}) ◁ (SSet.stdSimplex.δ (0 : Fin (q + 2)))).app _ x.1), hR x⟩
  have hfL : ∀ x : P p (q + 1) n, (f (Sum.inl x)).1 =
      SSet.stdSimplex.prodCone
        (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _ x.1) :=
    fun x => rfl
  have hfR : ∀ x : P (p + 1) q n, (f (Sum.inr x)).1 =
      SSet.stdSimplex.prodCone
        (((Δ[p + 1] : SSet.{0}) ◁ (SSet.stdSimplex.δ (0 : Fin (q + 2)))).app _ x.1) :=
    fun x => rfl
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        rw [hfL x, hfL y] at hval
        have hxy : x = y := by
          apply Subtype.ext
          apply Prod.ext
          · apply SSet.stdSimplex.ext
            intro j
            have hj : (x.1.1 j).succ = (y.1.1 j).succ := by
              have h1 := congrArg (fun w => w.1 j.succ) hval
              rw [prodCone_fst_succ, prodCone_fst_succ] at h1
              exact h1
            exact Fin.ext (by
              have hv := congrArg Fin.val hj
              simp only [Fin.val_succ] at hv
              omega)
          · apply SSet.stdSimplex.ext
            intro j
            have h1 := congrArg (fun w => w.2 j.succ) hval
            rw [prodCone_snd_succ, prodCone_snd_succ] at h1
            exact h1
        rw [hxy]
      | inr y =>
        rw [hfL x, hfR y] at hval
        exfalso
        have h1 := congrArg (fun w => w.1 (Fin.succ (0 : Fin (n + 1)))) hval
        rw [prodCone_fst_succ, prodCone_fst_succ] at h1
        have h1' : (x.1.1 (0 : Fin (n + 1))).succ = y.1.1 (0 : Fin (n + 1)) := h1
        have hv : (x.1.1 (0 : Fin (n + 1))).val + 1 = (y.1.1 (0 : Fin (n + 1))).val := by
          have hvv := congrArg Fin.val h1'
          simpa [Fin.val_succ] using hvv
        have hx0 : (x.1.1 (0 : Fin (n + 1))).val + (x.1.2 (0 : Fin (n + 1))).val = 0 := by
          have hxx := x.2 (0 : Fin (n + 1))
          simpa using hxx
        have hy0 : (y.1.1 (0 : Fin (n + 1))).val + (y.1.2 (0 : Fin (n + 1))).val = 0 := by
          have hyy := y.2 (0 : Fin (n + 1))
          simpa using hyy
        omega
    | inr x =>
      cases b with
      | inl y =>
        rw [hfR x, hfL y] at hval
        exfalso
        have h1 := congrArg (fun w => w.1 (Fin.succ (0 : Fin (n + 1)))) hval
        rw [prodCone_fst_succ, prodCone_fst_succ] at h1
        have h1' : x.1.1 (0 : Fin (n + 1)) = (y.1.1 (0 : Fin (n + 1))).succ := h1
        have hv : (x.1.1 (0 : Fin (n + 1))).val = (y.1.1 (0 : Fin (n + 1))).val + 1 := by
          have hvv := congrArg Fin.val h1'
          simpa [Fin.val_succ] using hvv
        have hx0 : (x.1.1 (0 : Fin (n + 1))).val + (x.1.2 (0 : Fin (n + 1))).val = 0 := by
          have hxx := x.2 (0 : Fin (n + 1))
          simpa using hxx
        have hy0 : (y.1.1 (0 : Fin (n + 1))).val + (y.1.2 (0 : Fin (n + 1))).val = 0 := by
          have hyy := y.2 (0 : Fin (n + 1))
          simpa using hyy
        omega
      | inr y =>
        rw [hfR x, hfR y] at hval
        have hxy : x = y := by
          apply Subtype.ext
          apply Prod.ext
          · apply SSet.stdSimplex.ext
            intro j
            have h1 := congrArg (fun w => w.1 j.succ) hval
            rw [prodCone_fst_succ, prodCone_fst_succ] at h1
            exact h1
          · apply SSet.stdSimplex.ext
            intro j
            have hj : (x.1.2 j).succ = (y.1.2 j).succ := by
              have h1 := congrArg (fun w => w.2 j.succ) hval
              rw [prodCone_snd_succ, prodCone_snd_succ] at h1
              exact h1
            exact Fin.ext (by
              have hv := congrArg Fin.val hj
              simp only [Fin.val_succ] at hv
              omega)
        rw [hxy]
  have hsurj : Function.Surjective f := by
    intro y
    have hy1 := y.2 (Fin.succ (0 : Fin (n + 1)))
    simp only [Fin.val_succ, Fin.val_zero] at hy1
    by_cases hcase : (y.1.1 (Fin.succ (0 : Fin (n + 1)))).val = 0
    · have hne2 : ∀ j : Fin (n + 1), y.1.2 j.succ ≠ 0 := by
        intro j hj
        have hle := SSet.stdSimplex.monotone_apply y.1.2 (succ_mono (Fin.zero_le j))
        dsimp only at hle
        rw [hj] at hle
        have hv : (y.1.2 (Fin.succ (0 : Fin (n + 1)))).val ≤ 0 := hle
        have hpos : (y.1.2 (Fin.succ (0 : Fin (n + 1)))).val ≠ 0 := by omega
        exact hpos (Nat.eq_zero_of_le_zero hv)
      let x : P (p + 1) q n :=
        ⟨(SSet.stdSimplex.objMk ⟨fun j => y.1.1 j.succ, by
              intro a b hab
              exact SSet.stdSimplex.monotone_apply _ (succ_mono hab)⟩,
            SSet.stdSimplex.objMk ⟨fun j => (y.1.2 j.succ).pred (hne2 j), by
              intro a b hab
              show (y.1.2 a.succ).pred (hne2 a) ≤ (y.1.2 b.succ).pred (hne2 b)
              simp only [Fin.le_def, Fin.val_pred]
              have hmono : (y.1.2 a.succ).val ≤ (y.1.2 b.succ).val :=
                SSet.stdSimplex.monotone_apply y.1.2 (succ_mono hab)
              omega⟩), by
          intro j
          show (y.1.1 j.succ).val + ((y.1.2 j.succ).pred (hne2 j)).val = j.val
          rw [Fin.val_pred]
          have hyj := y.2 j.succ
          simp only [Fin.val_succ] at hyj
          have hpos : 0 < (y.1.2 j.succ).val := by
            have hlt : (0 : Fin (q + 2)) < y.1.2 j.succ :=
              Fin.pos_iff_ne_zero.mpr (hne2 j)
            exact Fin.lt_def.mp hlt
          omega⟩
      refine ⟨Sum.inr x, ?_⟩
      apply Subtype.ext
      rw [hfR x]
      apply Prod.ext
      · apply SSet.stdSimplex.ext
        intro i
        cases i using Fin.cases with
        | zero =>
          rw [prodCone_fst_zero]
          exact Fin.ext (by
            have hy0 := y.2 (0 : Fin (n + 2))
            simp only [Fin.val_zero] at hy0 ⊢
            omega)
        | succ j =>
          rw [prodCone_fst_succ]
          show y.1.1 j.succ = y.1.1 j.succ
          rfl
      · apply SSet.stdSimplex.ext
        intro i
        cases i using Fin.cases with
        | zero =>
          rw [prodCone_snd_zero]
          exact Fin.ext (by
            have hy0 := y.2 (0 : Fin (n + 2))
            simp only [Fin.val_zero] at hy0 ⊢
            omega)
        | succ j =>
          rw [prodCone_snd_succ]
          show ((y.1.2 j.succ).pred (hne2 j)).succ = y.1.2 j.succ
          exact Fin.succ_pred _ _
    · have hne1 : ∀ j : Fin (n + 1), y.1.1 j.succ ≠ 0 := by
        intro j hj
        have hle := SSet.stdSimplex.monotone_apply y.1.1 (succ_mono (Fin.zero_le j))
        dsimp only at hle
        rw [hj] at hle
        have hv : (y.1.1 (Fin.succ (0 : Fin (n + 1)))).val ≤ 0 := hle
        exact hcase (Nat.eq_zero_of_le_zero hv)
      let x : P p (q + 1) n :=
        ⟨(SSet.stdSimplex.objMk ⟨fun j => (y.1.1 j.succ).pred (hne1 j), by
              intro a b hab
              show (y.1.1 a.succ).pred (hne1 a) ≤ (y.1.1 b.succ).pred (hne1 b)
              simp only [Fin.le_def, Fin.val_pred]
              have hmono : (y.1.1 a.succ).val ≤ (y.1.1 b.succ).val :=
                SSet.stdSimplex.monotone_apply y.1.1 (succ_mono hab)
              omega⟩,
            SSet.stdSimplex.objMk ⟨fun j => y.1.2 j.succ, by
              intro a b hab
              exact SSet.stdSimplex.monotone_apply _ (succ_mono hab)⟩), by
          intro j
          show ((y.1.1 j.succ).pred (hne1 j)).val + (y.1.2 j.succ).val = j.val
          rw [Fin.val_pred]
          have hyj := y.2 j.succ
          simp only [Fin.val_succ] at hyj
          have hpos : 0 < (y.1.1 j.succ).val := by
            have hlt : (0 : Fin (p + 2)) < y.1.1 j.succ :=
              Fin.pos_iff_ne_zero.mpr (hne1 j)
            exact Fin.lt_def.mp hlt
          omega⟩
      refine ⟨Sum.inl x, ?_⟩
      apply Subtype.ext
      rw [hfL x]
      apply Prod.ext
      · apply SSet.stdSimplex.ext
        intro i
        cases i using Fin.cases with
        | zero =>
          rw [prodCone_fst_zero]
          exact Fin.ext (by
            have hy0 := y.2 (0 : Fin (n + 2))
            simp only [Fin.val_zero] at hy0 ⊢
            omega)
        | succ j =>
          rw [prodCone_fst_succ]
          show ((y.1.1 j.succ).pred (hne1 j)).succ = y.1.1 j.succ
          exact Fin.succ_pred _ _
      · apply SSet.stdSimplex.ext
        intro i
        cases i using Fin.cases with
        | zero =>
          rw [prodCone_snd_zero]
          exact Fin.ext (by
            have hy0 := y.2 (0 : Fin (n + 2))
            simp only [Fin.val_zero] at hy0 ⊢
            omega)
        | succ j =>
          rw [prodCone_snd_succ]
          show y.1.2 j.succ = y.1.2 j.succ
          rfl
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro x
    exact hfL x
  · intro x
    exact hfR x

end HodgeAtoms
