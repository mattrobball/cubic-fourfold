module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Int.Parity

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- A family of additive subgroups of even and odd elements making a ring supercommutative. -/
structure IsSuperParity {S : Type*} [Ring S] (P : ZMod 2 → AddSubgroup S) : Prop where
  one_mem : 1 ∈ P 0
  mul_mem : ∀ a b x y, x ∈ P a → y ∈ P b → x * y ∈ P (a + b)
  comm : ∀ (a b : ℤ) (x y : S), x ∈ P a → y ∈ P b → SuperCommute a b x y

section Sums

variable {S : Type*} [Ring S] {Λ : Type*} [Fintype Λ] (dg : Λ → ℤ)

/-- The sum over the words of length `m` of the word product of the values of `t` times `f`. -/
def wordSum (m : ℕ) (f : (Fin m → Λ) → S) (t : Λ → S) : S :=
  ∑ w, wordProd (dg ∘ w) (t ∘ w) * f w

theorem wordSum_def (m : ℕ) (f : (Fin m → Λ) → S) (t : Λ → S) :
    wordSum dg m f t = ∑ w, wordProd (dg ∘ w) (t ∘ w) * f w := by rfl

/-- The sum over the words of length `m + 1` with `v` inserted in the first slot. -/
def wordSumInsert (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t v : Λ → S) : S :=
  ∑ l, ∑ w : Fin m → Λ, wordProd (Fin.cons (dg l) (dg ∘ w) : Fin (m + 1) → ℤ)
    (Fin.cons (v l) (t ∘ w) : Fin (m + 1) → S) * f (Fin.cons l w)

theorem wordSumInsert_def (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t v : Λ → S) :
    wordSumInsert dg m f t v = ∑ l, ∑ w : Fin m → Λ,
      wordProd (Fin.cons (dg l) (dg ∘ w) : Fin (m + 1) → ℤ)
        (Fin.cons (v l) (t ∘ w) : Fin (m + 1) → S) * f (Fin.cons l w) := by rfl

/-- The insertion is additive in the inserted vector. -/
theorem wordSumInsert_eq (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t v : Λ → S) :
    wordSumInsert dg m f t v = ∑ l, ∑ w : Fin m → Λ,
      (if Odd (dg l) then (-1 : ℤ) ^ oddCount (dg ∘ w) else 1) •
        (v l * wordProd (dg ∘ w) (t ∘ w)) * f (Fin.cons l w) := by
  rw [wordSumInsert_def]
  simp only [wordProd_cons]

theorem wordSumInsert_add (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t v v' : Λ → S) :
    wordSumInsert dg m f t (v + v') = wordSumInsert dg m f t v + wordSumInsert dg m f t v' := by
  simp only [wordSumInsert_eq, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

theorem wordSumInsert_neg (m : ℕ) (f : (Fin (m + 1) → Λ) → S) (t v : Λ → S) :
    wordSumInsert dg m f t (-v) = -wordSumInsert dg m f t v := by
  simp only [wordSumInsert_eq, Pi.neg_apply, neg_mul, smul_neg, Finset.sum_neg_distrib]

/-- Values on words that change by the Koszul sign under permutations. -/
def IsSuperSymmetric {m : ℕ} (f : (Fin m → Λ) → S) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → Λ), f (w ∘ σ) = bulkKoszulSign (dg ∘ w) σ • f w

omit [Fintype Λ] in
theorem isSuperSymmetric_iff {m : ℕ} (f : (Fin m → Λ) → S) :
    IsSuperSymmetric dg f ↔ ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → Λ),
      f (w ∘ σ) = bulkKoszulSign (dg ∘ w) σ • f w := Iff.rfl

variable {dg} {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)

include hP in
/-- Replacing the value in any slot gives the insertion in the first slot. -/
theorem sum_slot {m : ℕ} (f : (Fin (m + 1) → Λ) → S) (hf : IsSuperSymmetric dg f) (t v : Λ → S)
    (ht : ∀ l, t l ∈ P (dg l)) (hv : ∀ l, v l ∈ P (dg l)) (r : Fin (m + 1)) :
    ∑ w, wordProd (dg ∘ w) (Function.update (t ∘ w) r (v (w r))) * f w =
      wordSumInsert dg m f t v := by
  classical
  have h0 : ∑ w, wordProd (dg ∘ w) (Function.update (t ∘ w) r (v (w r))) * f w =
      ∑ w, wordProd (dg ∘ w) (Function.update (t ∘ w) 0 (v (w 0))) * f w := by
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 r
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Λ)) _ _ fun w => ?_
    have hw : (Equiv.arrowCongr σ (Equiv.refl Λ)) w = w ∘ σ := by
      funext i
      simp [σ, Equiv.arrowCongr]
    rw [hw]
    have hσ : σ 0 = r := Equiv.swap_apply_left _ _
    have hu : Function.update (t ∘ (w ∘ σ)) 0 (v ((w ∘ σ) 0)) =
        Function.update (t ∘ w) r (v (w r)) ∘ σ := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [hσ]
      · have : σ i ≠ r := fun h => hi (σ.injective (h.trans hσ.symm))
        simp [Function.update_of_ne hi, Function.update_of_ne this]
    have hmem : ∀ i, Function.update (t ∘ w) r (v (w r)) i ∈ P ((dg ∘ w) i) := fun i => by
      by_cases hi : i = r
      · subst hi
        simpa using hv (w i)
      · simpa [Function.update_of_ne hi] using ht (w i)
    rw [hu, ← Function.comp_assoc, wordProd_perm (dg ∘ w) _
      (fun x y => hP.comm _ _ _ _ (hmem x) (hmem y)) σ, (isSuperSymmetric_iff dg f).mp hf σ w,
      smul_mul_smul_comm, bulkKoszulSign_mul_self, one_smul]
  rw [h0, wordSumInsert_def, ← Fintype.sum_prod_type',
    ← (Fin.consEquiv fun _ : Fin (m + 1) => Λ).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Fin.consEquiv fun _ : Fin (m + 1) => Λ) p = (Fin.cons p.1 p.2 : Fin (m + 1) → Λ) := rfl
  rw [h1, Fin.comp_cons, Fin.comp_cons, Fin.cons_zero, Fin.update_cons_zero]

include hP in
/-- Leibniz rule for a word sum. -/
theorem derivation_wordSum_succ (D : S →+ S) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {m : ℕ} (f : (Fin (m + 1) → Λ) → S) (hf : IsSuperSymmetric dg f) (t : Λ → S)
    (ht : ∀ l, t l ∈ P (dg l)) (hDt : ∀ l, D (t l) ∈ P (dg l)) :
    D (wordSum dg (m + 1) f t) = wordSum dg (m + 1) (fun w => D (f w)) t +
      (m + 1) • wordSumInsert dg m f t (fun l => D (t l)) := by
  have h : ∀ r : Fin (m + 1), _ := fun r => sum_slot hP f hf t (fun l => D (t l)) ht hDt r
  simp only [wordSum_def, map_sum, hD, derivation_wordProd D hD, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => h r).trans ?_
  simp

theorem derivation_wordSum_zero (D : S →+ S)
    (f : (Fin 0 → Λ) → S) (t : Λ → S) :
    D (wordSum dg 0 f t) = wordSum dg 0 (fun w => D (f w)) t := by
  simp only [wordSum_def, wordProd_zero, one_mul, map_sum]

include hP in
/-- Applying a central parity-preserving matrix to the letter in one slot is inserting the image of
`t` under the matrix. -/
theorem sum_slot_matrix {m : ℕ} (f : (Fin (m + 1) → Λ) → S) (hf : IsSuperSymmetric dg f)
    (t : Λ → S) (ht : ∀ l, t l ∈ P (dg l)) (M : Λ → Λ → S) (hM : ∀ a b s, M a b * s = s * M a b)
    (hMp : ∀ a b, M a b ≠ 0 → (Odd (dg a) ↔ Odd (dg b)))
    (hMt : ∀ a, ∑ b, M a b * t b ∈ P (dg a)) [DecidableEq Λ] (r : Fin (m + 1)) :
    ∑ w, wordProd (dg ∘ w) (t ∘ w) * ∑ a, M a (w r) * f (Function.update w r a) =
      wordSumInsert dg m f t (fun a => ∑ b, M a b * t b) := by
  rw [← sum_slot hP f hf t _ ht hMt r]
  have hR : ∀ w : Fin (m + 1) → Λ,
      wordProd (dg ∘ w) (Function.update (t ∘ w) r (∑ b, M (w r) b * t b)) * f w =
        ∑ b, M (w r) b * wordProd (dg ∘ w) (Function.update (t ∘ w) r (t b)) * f w := fun w => by
    rw [← wordProdSlot_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wordProdSlot_apply, wordProd_update_mul _ (hM _ _)]
  simp only [hR, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Fin (m + 1) → Λ) × Λ ≃ (Fin (m + 1) → Λ) × Λ :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 r p.2, p.1 r)) fun p => by
      ext <;> simp
  refine Fintype.sum_equiv e _ _ fun p => ?_
  obtain ⟨w, a⟩ := p
  have he : e (w, a) = (Function.update w r a, w r) := rfl
  rw [he]
  simp only [Function.update_self]
  by_cases h0 : M a (w r) = 0
  · simp [h0]
  · have h1 : Function.update (t ∘ Function.update w r a) r (t (w r)) = t ∘ w := by
      funext i
      by_cases hi : i = r
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have h2 : wordProd (dg ∘ Function.update w r a) (t ∘ w) = wordProd (dg ∘ w) (t ∘ w) := by
      refine wordProd_congr_parity _ _ _ fun i => ?_
      by_cases hi : i = r
      · subst hi
        simpa using hMp _ _ h0
      · simp [Function.update_of_ne hi]
    rw [h1, h2, hM a (w r) (wordProd (dg ∘ w) (t ∘ w)), mul_assoc]

include hP in
/-- The sum over the splittings of a word into two parts, one of which is contracted with the other
through a central matrix. -/
theorem sum_split (A : ∀ i, (Fin i → Λ) → Λ → S) (hA : ∀ i w l s, A i w l * s = s * A i w l)
    (hAp : ∀ i w l, A i w l ≠ 0 → (Odd (oddCount (dg ∘ w)) ↔ Odd (dg l)))
    (h : ∀ j, (Fin (j + 1) → Λ) → S) (t : Λ → S) (ht : ∀ l, t l ∈ P (dg l)) (m : ℕ) :
    ∑ w : Fin m → Λ, wordProd (dg ∘ w) (t ∘ w) * ∑ I : Finset (Fin m),
        ((-1 : ℤ) ^ inversionCount (dg ∘ w) I Iᶜ) • ∑ l,
          A I.card (fun i => w (I.orderEmbOfFin rfl i)) l *
            h Iᶜ.card (Fin.cons l fun i => w (Iᶜ.orderEmbOfFin rfl i)) =
      ∑ i ∈ Finset.range (m + 1), m.choose i •
        wordSumInsert dg (m - i) (h (m - i)) t (fun l => wordSum dg i (fun w => A i w l) t) := by
  classical
  have key : ∀ I : Finset (Fin m), ∑ w : Fin m → Λ, wordProd (dg ∘ w) (t ∘ w) *
        ((-1 : ℤ) ^ inversionCount (dg ∘ w) I Iᶜ) • ∑ l,
          A I.card (fun i => w (I.orderEmbOfFin rfl i)) l *
            h Iᶜ.card (Fin.cons l fun i => w (Iᶜ.orderEmbOfFin rfl i)) =
      wordSumInsert dg Iᶜ.card (h Iᶜ.card) t
        (fun l => wordSum dg I.card (fun w => A I.card w l) t) := by
    intro I
    let ρ : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin m := finSumEquivOfFinset rfl rfl
    let e : (Fin m → Λ) ≃ (Fin I.card → Λ) × (Fin Iᶜ.card → Λ) :=
      (Equiv.arrowCongr ρ.symm (Equiv.refl Λ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    have he : ∀ w, e w = (fun i => w (I.orderEmbOfFin rfl i), fun i => w (Iᶜ.orderEmbOfFin rfl i)) :=
      fun w => rfl
    rw [wordSumInsert_eq, Finset.sum_comm]
    simp only [wordSum_def, Finset.sum_mul, Finset.smul_sum]
    have hswap : ∀ F : (Fin Iᶜ.card → Λ) → Λ → (Fin I.card → Λ) → S,
        ∑ y, ∑ l, ∑ x, F y l x = ∑ p : (Fin I.card → Λ) × (Fin Iᶜ.card → Λ), ∑ l, F p.2 l p.1 := by
      intro F
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hswap]
    refine Fintype.sum_equiv e _ _ fun w => ?_
    rw [he, wordProd_split (dg ∘ w) (t ∘ w) (fun x y => hP.comm _ _ _ _ (ht _) (ht _)) I,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    set a := A I.card (fun i => w (I.orderEmbOfFin rfl i)) l with ha
    by_cases h0 : a = 0
    · simp [h0]
    · have hpar := hAp _ _ _ h0
      have hsq : ((-1 : ℤ) ^ inversionCount (dg ∘ w) I Iᶜ) * (-1) ^ inversionCount (dg ∘ w) I Iᶜ
          = 1 := by rw [← mul_pow]; simp
      have hs : ∀ b : ℕ, (-1 : ℤ) ^ (oddCount (dg ∘ fun i => w (I.orderEmbOfFin rfl i)) * b) =
          if Odd (dg l) then (-1 : ℤ) ^ b else 1 := fun b => by
        rw [pow_mul]
        split_ifs with hl
        · rw [(hpar.mpr hl).neg_one_pow]
        · rw [(Nat.not_odd_iff_even.mp fun h => hl (hpar.mp h)).neg_one_pow, one_pow]
      have hfin : ∀ (ε s : ℤ) (x y z : S), ε * ε = 1 →
          ((ε * s) • (x * y)) * (ε • (a * z)) = (s • (x * a * y)) * z := by
        intro ε s x y z hε
        rw [smul_mul_smul_comm, mul_right_comm, hε, one_mul, smul_mul_assoc, mul_assoc x y,
          ← mul_assoc y, ← hA, mul_assoc a, ← mul_assoc x, ← mul_assoc (x * a)]
      refine (hfin _ _ _ _ _ hsq).trans ?_
      rw [show (fun i => (dg ∘ w) (I.orderEmbOfFin rfl i)) =
        dg ∘ fun i => w (I.orderEmbOfFin rfl i) from rfl, hs]
      rfl
  simp only [Finset.mul_sum (s := (Finset.univ : Finset (Finset (Fin m))))]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun I _ => key I]
  have hc : ∀ I : Finset (Fin m), Iᶜ.card = m - I.card := fun I => by
    rw [Finset.card_compl, Fintype.card_fin]
  have h2 := Finset.sum_powerset_apply_card (fun i => wordSumInsert dg (m - i) (h (m - i)) t
    (fun l => wordSum dg i (fun w => A i w l) t)) (x := (Finset.univ : Finset (Fin m)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun I _ => by rw [hc]

end Sums

end HodgeAtoms.QRR
