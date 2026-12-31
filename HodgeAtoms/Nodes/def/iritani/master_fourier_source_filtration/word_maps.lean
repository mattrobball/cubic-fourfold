module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.linear_map_of_relation
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Linear maps from a graded family of spans of words. The words `word j k R` are indexed by an
offset `j`, a shift `k` and an input `R`; raising the shift by one is the same as replacing the input
by one whose weight is larger by `a`. If a relation between words and targets is linear, determines
the target, respects the target weights and holds for every word with a value, then the values are
given by one linear map in each weight. -/
@[blueprint "graded_word_maps_of_relation"]
theorem exists_gradedWordMaps_of_relation {V W rat B U : Type}
    {iV : AddCommGroup V} {mV : Module ℂ V} {iW : AddCommGroup W} {mW : Module ℂ W}
    (G : ℤ → Submodule ℂ V) (target : ℤ → Submodule ℂ W)
    (input : ℤ → rat → Prop) (good : ℤ → rat → B → U → Prop)
    (word : ℕ → ℤ → rat → V) (a c : ℤ) (wtd : ℕ → ℕ → ℤ)
    (hwtd : ∀ i j : ℕ, wtd i j = a * (i : ℤ) + c * (j : ℤ))
    (hG : ∀ w v, v ∈ G w ↔
      v ∈ Submodule.span ℂ {x | ∃ (j : ℕ) (R : rat), input (w - c * (j : ℤ)) R ∧
        x = word j (-(j : ℤ)) R})
    (hshift : ∀ w R, input w R → ∃ R', input (w + a) R' ∧
      ∀ (j : ℕ) (k : ℤ), word j (k + 1) R = word j k R')
    (Rel : ℤ → V → W → Prop)
    (hadd : ∀ w v v' t t', Rel w v t → Rel w v' t' → Rel w (v + v') (t + t'))
    (hsmul : ∀ w (z : ℂ) v t, Rel w v t → Rel w (z • v) (z • t))
    (huniq : ∀ w v t t', Rel w v t → Rel w v t' → t = t')
    (htarget : ∀ w v t, Rel w v t → t ∈ target w)
    (reindex : ℕ → ℕ → U → W → Prop)
    (hgood : ∀ w R, input w R → ∃ b u, good w R b u)
    (hword : ∀ w R b u, input w R → good w R b u → ∀ i j : ℕ,
      ∃ t, Rel (w + wtd i j) (word j ((i : ℤ) - (j : ℤ)) R) t ∧ reindex i j u t) :
    ∃ φ : ∀ w, G w →ₗ[ℂ] target w,
      ∀ w R b u, input w R → good w R b u → ∀ i j : ℕ,
        ∃ hv : word j ((i : ℤ) - (j : ℤ)) R ∈ G (w + wtd i j),
          reindex i j u (φ (w + wtd i j) ⟨word j ((i : ℤ) - (j : ℤ)) R, hv⟩).val := by
  have hstep : ∀ (n : ℕ) (w : ℤ) (R : rat), input w R → ∃ R', input (w + a * (n : ℤ)) R' ∧
      ∀ (j : ℕ) (k : ℤ), word j (k + (n : ℤ)) R = word j k R' := by
    intro n
    induction n with
    | zero =>
      intro w R h
      exact ⟨R, by simpa using h, fun j k => by simp⟩
    | succ n ih =>
      intro w R h
      obtain ⟨R₁, h₁, hw₁⟩ := ih w R h
      obtain ⟨R₂, h₂, hw₂⟩ := hshift _ R₁ h₁
      refine ⟨R₂, ?_, fun j k => ?_⟩
      · have he : w + a * ((n + 1 : ℕ) : ℤ) = w + a * (n : ℤ) + a := by push_cast; ring
        rw [he]
        exact h₂
      · have he : k + ((n + 1 : ℕ) : ℤ) = (k + 1) + (n : ℤ) := by push_cast; ring
        rw [he, hw₁, hw₂]
  have hmem : ∀ (w : ℤ) (R : rat), input w R → ∀ i j : ℕ,
      word j ((i : ℤ) - (j : ℤ)) R ∈ G (w + wtd i j) := by
    intro w R h i j
    obtain ⟨R', h', hw'⟩ := hstep i w R h
    refine (hG _ _).mpr (Submodule.subset_span ⟨j, R', ?_, ?_⟩)
    · have he : w + wtd i j - c * (j : ℤ) = w + a * (i : ℤ) := by rw [hwtd]; ring
      rw [he]
      exact h'
    · have he : (i : ℤ) - (j : ℤ) = -(j : ℤ) + (i : ℤ) := by ring
      rw [he, hw']
  have hgen : ∀ (w : ℤ) (x : V), x ∈ {x | ∃ (j : ℕ) (R : rat), input (w - c * (j : ℤ)) R ∧
      x = word j (-(j : ℤ)) R} → ∃ t, Rel w x t := by
    rintro w x ⟨j, R, h, rfl⟩
    obtain ⟨b, u, hu⟩ := hgood _ R h
    obtain ⟨t, ht, -⟩ := hword _ R b u h hu 0 j
    have he : w - c * (j : ℤ) + wtd 0 j = w := by rw [hwtd]; push_cast; ring
    have he' : ((0 : ℕ) : ℤ) - (j : ℤ) = -(j : ℤ) := by push_cast; ring
    rw [he, he'] at ht
    exact ⟨t, ht⟩
  have hφ : ∀ w : ℤ, ∃ φ : G w →ₗ[ℂ] target w, ∀ (v : G w) (t : W), Rel w v.val t →
      (φ v).val = t := by
    intro w
    obtain ⟨φ', hφ', hφ'N⟩ := exists_linearMap_of_relation (Rel w)
      (fun {v v' t t'} h1 h2 => hadd w v v' t t' h1 h2) (fun z {v t} h => hsmul w z v t h)
      (fun {v t t'} h1 h2 => huniq w v t t' h1 h2) _ (hgen w)
    have hspan := Submodule.ext (hG w)
    refine ⟨(φ'.codRestrict _ (fun v => hφ'N _ (htarget w) v)).comp
      (LinearEquiv.ofEq _ _ hspan).toLinearMap, fun v t ht => ?_⟩
    exact hφ' _ t ht
  choose φ hφ using hφ
  refine ⟨φ, fun w R b u h hu i j => ⟨hmem w R h i j, ?_⟩⟩
  obtain ⟨t, ht, hr⟩ := hword w R b u h hu i j
  rw [hφ _ ⟨_, hmem w R h i j⟩ t ht]
  exact hr

end HodgeAtoms
