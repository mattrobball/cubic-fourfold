module
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack

/-- Forgetting one target summand of a mapping cone gives a degreewise
split exact sequence, with that summand as kernel. -/
theorem exists_coneBiprodProjection {E : Type*} [Category* E] [Abelian E]
    {X G Y : CochainComplex E ℤ} (p : X ⟶ G) (u : X ⟶ Y) :
    let φ := biprod.lift p u
    let l := (biprod.inl : G ⟶ G ⊞ Y) ≫ inr φ
    ∃ q : mappingCone φ ⟶ mappingCone u,
      (inl φ).v 0 (-1) rfl ≫ q.f (-1) = (inl u).v 0 (-1) rfl ∧
      ∀ i, (IsZero (G.X i) → IsIso (q.f i)) ∧
        ∃ w : l.f i ≫ q.f i = 0, (ShortComplex.mk _ _ w).ShortExact := by
  intro φ l
  let q := mappingCone.map φ u (𝟙 X) biprod.snd (by simp [φ])
  refine ⟨q, by simp [q], ?_⟩
  intro i
  let a := (biprod.inl : G ⟶ G ⊞ Y).f i
  let b := (biprod.inr : Y ⟶ G ⊞ Y).f i
  let c := (biprod.fst : G ⊞ Y ⟶ G).f i
  let e := (biprod.snd : G ⊞ Y ⟶ Y).f i
  have ac : a ≫ c = 𝟙 _ := by simp [a, c, ← comp_f]
  have ae : a ≫ e = 0 := by simp [a, e, ← comp_f]
  have be : b ≫ e = 𝟙 _ := by simp [b, e, ← comp_f]
  have h : c ≫ a + e ≫ b = 𝟙 _ := by
    exact congrArg (fun t : G ⊞ Y ⟶ G ⊞ Y => t.f i) biprod.total
  let r := (snd φ).v i i (add_zero i) ≫ c
  let s := (fst u).val.v i (i+1) rfl ≫ (inl φ).v (i+1) i (by omega) +
    (snd u).v i i (add_zero i) ≫ b ≫ (inr φ).f i
  have w : l.f i ≫ q.f i = 0 := by
    change (a ≫ _) ≫ _ = _
    simp only [q, Category.assoc, inr_f_map_f]
    exact (Category.assoc a e _).symm.trans (by rw [ae, zero_comp])
  have hr : l.f i ≫ r = 𝟙 _ := by simp [l, r, ← ac, a]
  have hs : s ≫ q.f i = 𝟙 _ := by
    simpa [s, q, Preadditive.add_comp, reassoc_of% be, e] using id_X u i (i+1) rfl
  have hh : r ≫ l.f i + q.f i ≫ s = 𝟙 _ := by
    apply ext_from φ (i+1) i rfl
    · simp [s, r, q, Preadditive.comp_add]
    · simpa [r, l, s, q, a, e, Preadditive.comp_add, Preadditive.add_comp] using
        congrArg (fun t => t ≫ (inr φ).f i) h
  refine ⟨fun hz => ⟨s, ?_, hs⟩, w, ?_⟩
  · rwa [hz.eq_of_tgt r 0, zero_comp, zero_add] at hh
  · exact (ShortComplex.Splitting.mk (S := ShortComplex.mk _ _ w) r s hr hs hh).shortExact
end HodgeAtoms.Stack
