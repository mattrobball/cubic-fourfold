module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_first_step
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_sign_step
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_first_step.api

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- The shuffle chain is the signed sum over lattice paths: for `p + q = n`, the shuffle chain
of `Δ[p] ⊗ Δ[q]` with coefficients in `ℂ`-modules is the sum, over the `n`-simplices of the
product whose two coordinates at every vertex `i` sum to `i`, of `(-1)` raised to the sum of
the second coordinates plus `q * (q + 1) / 2`, times the corresponding summand. -/
@[blueprint "HodgeAtoms.shuffleChain_eq_signed_sum"]
theorem shuffleChain_eq_signed_sum {p q n : ℕ} (h : p + q = n) (R : ModuleCat ℂ) :
    let : Fintype {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
    SSet.shuffleChain R p q n h =
      ∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌ // ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + q * (q + 1) / 2) •
          (((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (R := R) x.val) := by
  have lift_fst_val : ∀ {a : ℕ} (f : (Δ[a] : SSet.{0}) ⟶ Δ[0]) (i : Fin (a + 1)),
      ((SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f)).1 i).val = i.val := by
    intro a f i
    have h1 : (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f)).1 =
        (SemiCartesianMonoidalCategory.fst (Δ[a] : SSet.{0}) Δ[0]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f)) := rfl
    have hsymm : CartesianMonoidalCategory.lift (𝟙 (Δ[a] : SSet.{0})) f ≫
          SemiCartesianMonoidalCategory.fst (Δ[a] : SSet.{0}) Δ[0] =
        SSet.yonedaEquiv.symm
          ((SemiCartesianMonoidalCategory.fst (Δ[a] : SSet.{0}) Δ[0]).app _
            (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f))) := by
      rw [← SSet.yonedaEquiv_symm_comp]; simp
    have happ : (SemiCartesianMonoidalCategory.fst (Δ[a] : SSet.{0}) Δ[0]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f)) =
        SSet.yonedaEquiv (𝟙 (Δ[a] : SSet.{0})) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        ((SemiCartesianMonoidalCategory.fst (Δ[a] : SSet.{0}) Δ[0]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) f))), ← hsymm,
        CartesianMonoidalCategory.lift_fst]
    rw [h1, happ]
    rfl
  have lift_snd_val : ∀ {a : ℕ} (f : (Δ[a] : SSet.{0}) ⟶ Δ[0]) (i : Fin (a + 1)),
      ((SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))).2 i).val = i.val := by
    intro a f i
    have h1 : (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))).2 =
        (SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[a]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))) := rfl
    have hsymm : CartesianMonoidalCategory.lift f (𝟙 (Δ[a] : SSet.{0})) ≫
          SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[a] =
        SSet.yonedaEquiv.symm
          ((SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[a]).app _
            (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _)))) := by
      rw [← SSet.yonedaEquiv_symm_comp]; simp
    have happ : (SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[a]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _))) =
        SSet.yonedaEquiv (𝟙 (Δ[a] : SSet.{0})) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        ((SemiCartesianMonoidalCategory.snd (Δ[0] : SSet.{0}) Δ[a]).app _
          (SSet.yonedaEquiv (CartesianMonoidalCategory.lift f (𝟙 _)))), ← hsymm,
        CartesianMonoidalCategory.lift_snd]
    rw [h1, happ]
    rfl
  have prodCone_fst_succ : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌)
      (j : Fin (m + 1)), (SSet.stdSimplex.prodCone z).1 j.succ = z.1 j := by
    intro a b m z j
    have h0 : (Δ[a]).δ 0 (SSet.stdSimplex.prodCone z).1 = z.1 :=
      congrArg Prod.fst (SSet.stdSimplex.δ_zero_prodCone z)
    have hj := congrArg (fun s => s j) h0
    rw [SSet.stdSimplex.δ_apply, Fin.succAbove_zero] at hj
    exact hj
  have prodCone_snd_succ : ∀ {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌)
      (j : Fin (m + 1)), (SSet.stdSimplex.prodCone z).2 j.succ = z.2 j := by
    intro a b m z j
    have h0 : (Δ[b]).δ 0 (SSet.stdSimplex.prodCone z).2 = z.2 :=
      congrArg Prod.snd (SSet.stdSimplex.δ_zero_prodCone z)
    have hj := congrArg (fun s => s j) h0
    rw [SSet.stdSimplex.δ_apply, Fin.succAbove_zero] at hj
    exact hj
  have sum_fin_val : ∀ q : ℕ, (∑ i : Fin (q + 1), i.val) = q * (q + 1) / 2 := by
    intro q
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (q + 1), Finset.sum_range_id]
    congr 1
    rw [Nat.add_sub_cancel, Nat.mul_comm]
  have zero_right_case : ∀ {a : ℕ} (h : a + 0 = a),
      let : Fintype {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
      SSet.shuffleChain R a 0 a h =
        ∑ x : {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
            ∀ i, (y.1 i).val + (y.2 i).val = i.val},
          (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + 0 * (0 + 1) / 2) •
            (((Δ[a] : SSet.{0}) ⊗ Δ[0]).ιChainComplex (R := R) x.val) := by
    intro a h
    let fdef : (Δ[a] : SSet.{0}) ⟶ Δ[0] :=
      SSet.yonedaEquiv.symm (SSet.stdSimplex.const 0 0 (Opposite.op { len := a }))
    let z : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ :=
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) fdef)
    have hz1 : ∀ i, (z.1 i).val = i.val := fun i => lift_fst_val fdef i
    have hz2 : ∀ i, (z.2 i).val = 0 := by
      intro i
      show ((SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) fdef)).2 i).val = 0
      simp
    have hzP : ∀ i, (z.1 i).val + (z.2 i).val = i.val := by
      intro i
      rw [hz1 i, hz2 i, add_zero]
    let u : {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := ⟨z, hzP⟩
    have huniq : ∀ x : {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}, x = u := by
      intro x
      apply Subtype.ext
      apply Prod.ext
      · apply SSet.stdSimplex.ext
        intro i
        apply Fin.ext
        have hx := x.property i
        have hx2 : (x.val.2 i).val = 0 := by
          have h0 : x.val.2 i = 0 := Subsingleton.elim (α := Fin 1) _ _
          rw [h0]
          rfl
        show (x.val.1 i).val = (z.1 i).val
        rw [hz1 i]
        omega
      · apply SSet.stdSimplex.ext
        intro i
        exact Subsingleton.elim (α := Fin 1) _ _
    let : Fintype {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
    let : Unique {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := ⟨⟨u⟩, huniq⟩
    show SSet.shuffleChain R a 0 a h =
      ∑ x : {y : ((Δ[a] : SSet.{0}) ⊗ Δ[0]) _⦋a⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + 0 * (0 + 1) / 2) •
          (((Δ[a] : SSet.{0}) ⊗ Δ[0]).ιChainComplex (R := R) x.val)
    rw [SSet.shuffleChain_zero_right R a h fdef, Fintype.sum_unique, ← Unique.eq_default u]
    have hsignsum : (∑ i, (u.val.2 i).val) = 0 :=
      Finset.sum_eq_zero fun i _ => hz2 i
    have hsign : (-1 : ℤ) ^ ((∑ i, (u.val.2 i).val) + 0 * (0 + 1) / 2) = 1 := by
      rw [hsignsum]
      norm_num
    rw [hsign, one_smul]
  have zero_left_case : ∀ {b : ℕ} (h : 0 + b = b),
      let : Fintype {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
      SSet.shuffleChain R 0 b b h =
        ∑ x : {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
            ∀ i, (y.1 i).val + (y.2 i).val = i.val},
          (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + b * (b + 1) / 2) •
            (((Δ[0] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R) x.val) := by
    intro b h
    let fdef : (Δ[b] : SSet.{0}) ⟶ Δ[0] :=
      SSet.yonedaEquiv.symm (SSet.stdSimplex.const 0 0 (Opposite.op { len := b }))
    let z : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ :=
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift fdef (𝟙 _))
    have hz2 : ∀ i, (z.2 i).val = i.val := fun i => lift_snd_val fdef i
    have hz1 : ∀ i, (z.1 i).val = 0 := by
      intro i
      show ((SSet.yonedaEquiv (CartesianMonoidalCategory.lift fdef (𝟙 _))).1 i).val = 0
      simp
    have hzP : ∀ i, (z.1 i).val + (z.2 i).val = i.val := by
      intro i
      rw [hz1 i, hz2 i, zero_add]
    let u : {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := ⟨z, hzP⟩
    have huniq : ∀ x : {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}, x = u := by
      intro x
      apply Subtype.ext
      apply Prod.ext
      · apply SSet.stdSimplex.ext
        intro i
        exact Subsingleton.elim (α := Fin 1) _ _
      · apply SSet.stdSimplex.ext
        intro i
        apply Fin.ext
        have hx := x.property i
        have hx1 : (x.val.1 i).val = 0 := by
          have h0 : x.val.1 i = 0 := Subsingleton.elim (α := Fin 1) _ _
          rw [h0]
          rfl
        show (x.val.2 i).val = (z.2 i).val
        rw [hz2 i]
        omega
    let : Fintype {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
    let : Unique {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := ⟨⟨u⟩, huniq⟩
    show SSet.shuffleChain R 0 b b h =
      ∑ x : {y : ((Δ[0] : SSet.{0}) ⊗ Δ[b]) _⦋b⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + b * (b + 1) / 2) •
          (((Δ[0] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := R) x.val)
    rw [SSet.shuffleChain_zero_left R b h fdef, Fintype.sum_unique, ← Unique.eq_default u]
    have hsignsum : (∑ i, (u.val.2 i).val) = b * (b + 1) / 2 := by
      have hcong : (∑ i, (u.val.2 i).val) = ∑ i : Fin (b + 1), i.val :=
        Finset.sum_congr rfl fun i _ => hz2 i
      rw [hcong]
      exact sum_fin_val b
    have hsign : (-1 : ℤ) ^ ((∑ i, (u.val.2 i).val) + b * (b + 1) / 2) = 1 := by
      rw [hsignsum]
      have hexp : b * (b + 1) / 2 + b * (b + 1) / 2 = 2 * (b * (b + 1) / 2) := by ring
      rw [hexp, pow_mul]
      simp
    rw [hsign, one_smul]
  induction n generalizing p q with
  | zero =>
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp
    subst hq
    exact zero_right_case h
  | succ N ih =>
    rcases p with _ | p <;> rcases q with _ | q
    · exfalso
      omega
    · have hqN : q = N := by omega
      subst hqN
      exact zero_left_case h
    · have hpN : p = N := by omega
      subst hpN
      exact zero_right_case h
    · let : Fintype {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q + 1]) _⦋N⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
      let : Fintype {y : ((Δ[p + 1] : SSet.{0}) ⊗ Δ[q]) _⦋N⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
      let : Fintype {y : ((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]) _⦋N + 1⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
      show SSet.shuffleChain R (p + 1) (q + 1) (N + 1) h =
        ∑ x : {y : ((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]) _⦋N + 1⦌ //
            ∀ i, (y.1 i).val + (y.2 i).val = i.val},
          (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + (q + 1) * (q + 1 + 1) / 2) •
            (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]).ιChainComplex (R := R) x.val)
      obtain ⟨e, heL, heR⟩ := shufflePath_firstStep p q N h
      have ihL : SSet.shuffleChain R p (q + 1) N (by omega : p + (q + 1) = N) =
          ∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q + 1]) _⦋N⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val},
            (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + (q + 1) * (q + 1 + 1) / 2) •
              (((Δ[p] : SSet.{0}) ⊗ Δ[q + 1]).ιChainComplex (R := R) x.val) :=
        ih (by omega)
      have ihR : SSet.shuffleChain R (p + 1) q N (by omega : (p + 1) + q = N) =
          ∑ x : {y : ((Δ[p + 1] : SSet.{0}) ⊗ Δ[q]) _⦋N⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val},
            (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + q * (q + 1) / 2) •
              (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (R := R) x.val) :=
        ih (by omega)
      have hLsum : SSet.shuffleChain R p (q + 1) N (by omega : p + (q + 1) = N) ≫
            ((SSet.chainComplexMap
              (SSet.stdSimplex.δ (0 : Fin (p + 2)) ▷ (Δ[q + 1] : SSet.{0})) R).f N ≫
              SSet.stdSimplex.prodConeChain (p + 1) (q + 1) R N) =
          ∑ x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q + 1]) _⦋N⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val},
            (-1 : ℤ) ^ ((∑ i, ((e (Sum.inl x)).val.2 i).val) + (q + 1) * (q + 1 + 1) / 2) •
              (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]).ιChainComplex (R := R)
                (e (Sum.inl x)).val) := by
        rw [ihL]
        simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
          SSet.ι_chainComplexMap_f_assoc, SSet.stdSimplex.ιChainComplex_prodConeChain]
        apply Finset.sum_congr rfl
        intro x _
        rw [heL x]
        congr 1
        have hc0 : ((SSet.stdSimplex.prodCone
            (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _
              x.val)).2 0).val = 0 := by
          rw [(prodCone_zero _).2]
          rfl
        have hc : ∀ i : Fin (N + 1),
            ((SSet.stdSimplex.prodCone
              (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _
                x.val)).2 i.succ).val = (x.val.2 i).val + 0 := by
          intro i
          rw [prodCone_snd_succ]
          simp
        have hsign := shufflePath_sign_step (p := p) (q := q + 1) (n := N) (by omega)
          (fun i => (x.val.2 i).val)
          (fun i => ((SSet.stdSimplex.prodCone
            (((SSet.stdSimplex.δ (0 : Fin (p + 2))) ▷ (Δ[q + 1] : SSet.{0})).app _
              x.val)).2 i).val) hc0 0 (by omega) hc
        simp only [mul_zero, pow_zero, one_mul, add_zero] at hsign
        exact hsign.symm
      have hRsum : (-1 : ℤ) ^ (p + 1) •
            (SSet.shuffleChain R (p + 1) q N (by omega : (p + 1) + q = N) ≫
              ((SSet.chainComplexMap
                ((Δ[p + 1] : SSet.{0}) ◁ SSet.stdSimplex.δ (0 : Fin (q + 2))) R).f N ≫
                SSet.stdSimplex.prodConeChain (p + 1) (q + 1) R N)) =
          ∑ y : {y : ((Δ[p + 1] : SSet.{0}) ⊗ Δ[q]) _⦋N⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val},
            (-1 : ℤ) ^ ((∑ i, ((e (Sum.inr y)).val.2 i).val) + (q + 1) * (q + 1 + 1) / 2) •
              (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]).ιChainComplex (R := R)
                (e (Sum.inr y)).val) := by
        rw [ihR]
        simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Finset.smul_sum,
          SSet.ι_chainComplexMap_f_assoc, SSet.stdSimplex.ιChainComplex_prodConeChain,
          smul_smul]
        apply Finset.sum_congr rfl
        intro y _
        rw [heR y]
        congr 1
        have hc0 : ((SSet.stdSimplex.prodCone
            ((((Δ[p + 1] : SSet.{0}) ◁ SSet.stdSimplex.δ (0 : Fin (q + 2))).app _
              y.val))).2 0).val = 0 := by
          rw [(prodCone_zero _).2]
          rfl
        have hc : ∀ i : Fin (N + 1),
            ((SSet.stdSimplex.prodCone
              ((((Δ[p + 1] : SSet.{0}) ◁ SSet.stdSimplex.δ (0 : Fin (q + 2))).app _
                y.val))).2 i.succ).val = (y.val.2 i).val + 1 := by
          intro i
          rw [prodCone_snd_succ]
          show ((y.val.2 i).succ).val = (y.val.2 i).val + 1
          simp [Fin.val_succ]
        have hsign := shufflePath_sign_step (p := p + 1) (q := q) (n := N) (by omega)
          (fun i => (y.val.2 i).val)
          (fun i => ((SSet.stdSimplex.prodCone
            ((((Δ[p + 1] : SSet.{0}) ◁ SSet.stdSimplex.δ (0 : Fin (q + 2))).app _
              y.val))).2 i).val) hc0 1 (by omega) hc
        simp only [mul_one] at hsign
        exact hsign.symm
      rw [SSet.shuffleChain_succ_succ R p q N h, hLsum, hRsum,
        ← Equiv.sum_comp e
          (fun z => (-1 : ℤ) ^ ((∑ i, (z.val.2 i).val) + (q + 1) * (q + 1 + 1) / 2) •
            (((Δ[p + 1] : SSet.{0}) ⊗ Δ[q + 1]).ιChainComplex (R := R) z.val)),
        Fintype.sum_sum_type]

end HodgeAtoms
