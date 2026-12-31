module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Module.Basic

public section

namespace HodgeAtoms

/-- Slot additivity extends a transposition rule from homogeneous inputs to arbitrary
surrounding inputs. Only the two exchanged entries have prescribed degrees. -/
theorem borelAdjacent_linear_extension {n : ℕ} (U : ℕ → Type) [∀ t, AddCommMonoid (U t)]
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (F : (Fin n → DirectSum ℕ U) → M)
    (i j : Fin n) (hi : i ≠ j) (a b : ℕ) (s : ℂ)
    (add : ∀ v k x y, F (Function.update v k (x + y)) =
      F (Function.update v k x) + F (Function.update v k y))
    (pure : ∀ (r : Fin n → ℕ) (u : ∀ t, U (r t)), r i = a → r j = b →
      F (fun t => DirectSum.of U (r (Equiv.swap i j t)) (u (Equiv.swap i j t))) =
        s • F (fun t => DirectSum.of U (r t) (u t)))
    (v : Fin n → DirectSum ℕ U)
    (ha : ∃ u, v i = DirectSum.of U a u)
    (hb : ∃ u, v j = DirectSum.of U b u) :
    F (fun t => v (Equiv.swap i j t)) = s • F v := by
  have key : ∀ S : Finset (Fin n), i ∉ S → j ∉ S → ∀ v : Fin n → DirectSum ℕ U,
      (∃ u, v i = DirectSum.of U a u) → (∃ u, v j = DirectSum.of U b u) →
      (∀ k, k ∉ S → ∃ d u, v k = DirectSum.of U d u) →
      F (fun t => v (Equiv.swap i j t)) = s • F v := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _ _ v ha hb hS
      have hex : ∀ k : Fin n, ∃ d : ℕ, ∃ u : U d,
          v k = DirectSum.of U d u ∧ (k = i → d = a) ∧ (k = j → d = b) := by
        intro k
        by_cases hki : k = i
        · obtain ⟨u, hu⟩ := ha
          refine ⟨a, u, ?_, fun _ => rfl, fun h => absurd (hki.symm.trans h) hi⟩
          rw [hki]; exact hu
        · by_cases hkj : k = j
          · obtain ⟨u, hu⟩ := hb
            refine ⟨b, u, ?_, fun h => absurd (h.symm.trans hkj) hi, fun _ => rfl⟩
            rw [hkj]; exact hu
          · obtain ⟨d, u, hu⟩ := hS k (by simp)
            exact ⟨d, u, hu, fun h => absurd h hki, fun h => absurd h hkj⟩
      choose d u hd using hex
      have hdi : d i = a := (hd i).2.1 rfl
      have hdj : d j = b := (hd j).2.2 rfl
      have hv : v = fun t => DirectSum.of U (d t) (u t) := funext fun t => (hd t).1
      have hvswap : (fun t => v (Equiv.swap i j t))
          = fun t => DirectSum.of U (d (Equiv.swap i j t)) (u (Equiv.swap i j t)) :=
        funext fun t => (hd (Equiv.swap i j t)).1
      rw [hvswap, hv]
      exact pure d u hdi hdj
    · intro k S hk ih hiS hjS v ha hb hS
      have hik : i ≠ k := fun h => hiS (Finset.mem_insert.mpr (Or.inl h))
      have hjk : j ≠ k := fun h => hjS (Finset.mem_insert.mpr (Or.inl h))
      have hσk : Equiv.swap i j k = k :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)
      have hmem : ∀ l : Fin n, l ≠ k → l ∉ S → l ∉ insert k S := by
        intro l hlk hlS
        simp only [Finset.mem_insert, not_or]
        exact ⟨hlk, hlS⟩
      have step : ∀ w : DirectSum ℕ U, (∃ d u, w = DirectSum.of U d u) →
          F (fun t => (Function.update v k w) (Equiv.swap i j t)) =
            s • F (Function.update v k w) := by
        intro w hw
        have ha' : ∃ u, (Function.update v k w) i = DirectSum.of U a u := by
          obtain ⟨u, hu⟩ := ha
          exact ⟨u, by rw [Function.update_of_ne hik]; exact hu⟩
        have hb' : ∃ u, (Function.update v k w) j = DirectSum.of U b u := by
          obtain ⟨u, hu⟩ := hb
          exact ⟨u, by rw [Function.update_of_ne hjk]; exact hu⟩
        have hhom' : ∀ l : Fin n, l ∉ S →
            ∃ d u, (Function.update v k w) l = DirectSum.of U d u := by
          intro l hlS
          by_cases hlk : l = k
          · obtain ⟨d, u, hu⟩ := hw
            refine ⟨d, u, ?_⟩
            rw [hlk, Function.update_self]
            exact hu
          · obtain ⟨d, u, hu⟩ := hS l (hmem l hlk hlS)
            exact ⟨d, u, by rw [Function.update_of_ne hlk]; exact hu⟩
        have hiS' : i ∉ S := fun h => hiS (Finset.mem_insert.mpr (Or.inr h))
        have hjS' : j ∉ S := fun h => hjS (Finset.mem_insert.mpr (Or.inr h))
        exact ih hiS' hjS' (Function.update v k w) ha' hb' hhom'
      have hw : ∀ w : DirectSum ℕ U,
          F (fun t => (Function.update v k w) (Equiv.swap i j t)) =
            s • F (Function.update v k w) := by
        intro w
        refine DirectSum.induction_on w ?_ ?_ ?_
        · exact step 0 ⟨0, 0, (map_zero (DirectSum.of U 0)).symm⟩
        · intro d u
          exact step _ ⟨d, u, rfl⟩
        · intro x y hx hy
          have hσt : ∀ t : Fin n, t ≠ k → Equiv.swap i j t ≠ k :=
            fun t ht h => ht ((Equiv.swap i j).injective (h.trans hσk.symm))
          have e1 : Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k (x + y)
              = (fun t => (Function.update v k (x + y)) (Equiv.swap i j t)) := by
            funext t
            by_cases ht : t = k
            · subst ht
              simp only [hσk, Function.update_self]
            · simp only [Function.update_of_ne ht, Function.update_of_ne (hσt t ht)]
          have e2 : Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k x
              = (fun t => (Function.update v k x) (Equiv.swap i j t)) := by
            funext t
            by_cases ht : t = k
            · subst ht
              simp only [hσk, Function.update_self]
            · simp only [Function.update_of_ne ht]
          have e3 : Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k y
              = (fun t => (Function.update v k y) (Equiv.swap i j t)) := by
            funext t
            by_cases ht : t = k
            · subst ht
              simp only [hσk, Function.update_self]
            · simp only [Function.update_of_ne ht, Function.update_of_ne (hσt t ht)]
          calc F (fun t => (Function.update v k (x + y)) (Equiv.swap i j t))
              = F (Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k (x + y)) := by
                  rw [e1]
            _ = F (Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k x)
                + F (Function.update (fun t => (Function.update v k x) (Equiv.swap i j t)) k y) :=
                  add _ k x y
            _ = F (fun t => (Function.update v k x) (Equiv.swap i j t))
                + F (fun t => (Function.update v k y) (Equiv.swap i j t)) := by rw [e2, e3]
            _ = s • F (Function.update v k x) + s • F (Function.update v k y) := by rw [hx, hy]
            _ = s • (F (Function.update v k x) + F (Function.update v k y)) :=
                  (smul_add s _ _).symm
            _ = s • F (Function.update v k (x + y)) := by rw [add v k x y]
      have hfinal := hw (v k)
      rw [Function.update_eq_self] at hfinal
      exact hfinal
  refine key ((Finset.univ.erase i).erase j) ?_ ?_ v ha hb ?_
  · exact fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  · exact fun h => (Finset.mem_erase.mp h).1 rfl
  · intro k hk
    by_cases hki : k = i
    · obtain ⟨u, hu⟩ := ha
      exact ⟨a, u, by rw [hki]; exact hu⟩
    · by_cases hkj : k = j
      · obtain ⟨u, hu⟩ := hb
        exact ⟨b, u, by rw [hkj]; exact hu⟩
      · exfalso
        exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)

end HodgeAtoms
