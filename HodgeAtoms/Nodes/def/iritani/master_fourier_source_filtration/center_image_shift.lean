module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Group.Int

public section

namespace HodgeAtoms

/-- A sum over an index set in which at most one index satisfies the condition. -/
private theorem finsum_ite_of_unique {ι H : Type} [AddCommMonoid H] {q : ι → Prop}
    [DecidablePred q]
    (hq : ∀ i j, q i → q j → i = j) (f : ι → H) :
    (Function.support fun i => if q i then f i else 0).Finite ∧
      (∀ i, q i → ∑ᶠ i, (if q i then f i else 0) = f i) ∧
      ((∀ i, ¬ q i) → ∑ᶠ i, (if q i then f i else 0) = 0) := by
  refine ⟨Set.Subsingleton.finite fun i hi j hj => ?_, fun i hi => ?_, fun h => ?_⟩
  · refine hq i j ?_ ?_
    · by_contra h
      exact hi (if_neg h)
    · by_contra h
      exact hj (if_neg h)
  · refine (finsum_eq_single _ i fun j hj => if_neg fun h => hj (hq j i h hi)).trans (if_pos hi)
  · exact (finsum_congr fun i => if_neg (h i)).trans finsum_zero

/-- Images defined by expansions and a coefficient rule, for a family that is extended by zero from
the curve classes `D` to a larger index group `L`, translated by `δ`, and changed by an operation
that moves the second index of the coefficients by `s`. All data are arbitrary. -/
@[blueprint "expansion_image_shift_extend"]
theorem expansionImage_shift_extend {D L Λ M B Ser H : Type} [AddCommGroup Λ] [DecidableEq Λ] [AddCommMonoid H]
    [Zero B] [Zero Ser] {c : D → Λ} (hc : Function.Injective c) {val : L → Λ}
    (hval : Function.Injective val) (lift : D → L) (hlift : ∀ d, val (lift d) = c d)
    (Exp : B → Ser → Prop) (gauss : Ser → ℤ → ℤ → H) (h0 : Exp 0 0)
    (hg0 : ∀ p z, gauss 0 p z = 0) (f : D → M → B) (E : L → M → B)
    (hE : ∀ d m, E (lift d) m = f d m) (hE0 : ∀ l, l ∉ Set.range lift → ∀ m, E l m = 0)
    (tr : B → B) (s : ℤ)
    (htr : ∀ y e, Exp y e → ∃ e', Exp (tr y) e' ∧ ∀ p z, gauss e' (p + s) z = gauss e p z)
    (v : L → M → B) (sub : L → L) (δ : Λ) (hsub : ∀ l, val (sub l) = val l - δ)
    (hadd : ∀ d, ∃ l, val l = c d + δ) (hv : ∀ l m, v l m = tr (E (sub l) m))
    (cz : Λ × ℤ → M → ℤ → H)
    (h : ∃ ser : D → M → Ser, (∀ d m, Exp (f d m) (ser d m)) ∧
      ∀ (l : Λ × ℤ) m z,
        (Function.support fun d => if c d = l.1 then gauss (ser d m) l.2 z else 0).Finite ∧
          cz l m z = ∑ᶠ d, if c d = l.1 then gauss (ser d m) l.2 z else 0) :
    ∃ ser : L → M → Ser, (∀ l m, Exp (v l m) (ser l m)) ∧
      ∀ (l : Λ × ℤ) m z,
        (Function.support fun l' => if val l' = l.1 then gauss (ser l' m) l.2 z else 0).Finite ∧
          cz (l.1 - δ, l.2 - s) m z =
            ∑ᶠ l', if val l' = l.1 then gauss (ser l' m) l.2 z else 0 := by
  obtain ⟨ser, hser, hcz⟩ := h
  have key : ∀ (l : L) (m : M), ∃ e, Exp (v l m) e ∧
      (∀ d, lift d = sub l → ∀ p z, gauss e (p + s) z = gauss (ser d m) p z) ∧
      (sub l ∉ Set.range lift → ∀ p z, gauss e (p + s) z = 0) := by
    intro l m
    by_cases hl : sub l ∈ Set.range lift
    · obtain ⟨d, hd⟩ := hl
      obtain ⟨e, he, hg⟩ := htr (E (sub l) m) (ser d m) (by rw [← hd, hE]; exact hser d m)
      refine ⟨e, by rw [hv]; exact he, fun d' hd' p z => ?_, fun h => absurd ⟨d, hd⟩ h⟩
      have hdd : d' = d := hc (by rw [← hlift, ← hlift, hd', hd])
      rw [hdd]
      exact hg p z
    · obtain ⟨e, he, hg⟩ := htr (E (sub l) m) 0 (by rw [hE0 _ hl]; exact h0)
      exact ⟨e, by rw [hv]; exact he, fun d hd => absurd ⟨d, hd⟩ hl,
        fun _ p z => (hg p z).trans (hg0 p z)⟩
  choose ser' hser' hin hout using key
  refine ⟨ser', hser', fun l m z => ?_⟩
  have hL := finsum_ite_of_unique (q := fun l' : L => val l' = l.1)
    (fun a b ha hb => hval (ha.trans hb.symm)) (fun l' => gauss (ser' l' m) l.2 z)
  have hD := finsum_ite_of_unique (q := fun d : D => c d = l.1 - δ)
    (fun a b ha hb => hc (ha.trans hb.symm)) (fun d => gauss (ser d m) (l.2 - s) z)
  refine ⟨hL.1, ((hcz (l.1 - δ, l.2 - s) m z).2).trans ?_⟩
  by_cases h1 : ∃ l', val l' = l.1
  · obtain ⟨l', hl'⟩ := h1
    refine Eq.trans ?_ (hL.2.1 l' hl').symm
    by_cases h2 : ∃ d, c d = l.1 - δ
    · obtain ⟨d, hd⟩ := h2
      refine (hD.2.1 d hd).trans ?_
      have h3 := hin l' m d (hval (by rw [hlift, hsub, hd, hl'])) (l.2 - s) z
      rw [sub_add_cancel] at h3
      exact h3.symm
    · refine (hD.2.2 fun d hd => h2 ⟨d, hd⟩).trans ?_
      have h3 := hout l' m (by
        rintro ⟨d, hd⟩
        exact h2 ⟨d, by rw [← hlift, hd, hsub, hl']⟩) (l.2 - s) z
      rw [sub_add_cancel] at h3
      exact h3.symm
  · refine (hD.2.2 fun d hd => h1 ?_).trans (hL.2.2 fun l' hl' => h1 ⟨l', hl'⟩).symm
    obtain ⟨l', hl'⟩ := hadd d
    exact ⟨l', by rw [hl', hd, sub_add_cancel]⟩

end HodgeAtoms
