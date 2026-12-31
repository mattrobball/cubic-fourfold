module

public import Mathlib.Algebra.TrivSqZeroExt.Basic

public section
namespace HodgeAtoms

/-- A semilinear coefficient change acts on split first-order thickenings
over the given map of rings. -/
theorem bigJFixed_vector_map {R S L M : Type} [CommRing R] [CommRing S]
    [AddCommGroup L] [Module R L] [Module (MulOpposite R) L] [IsCentralScalar R L]
    [AddCommGroup M] [Module S M] [Module (MulOpposite S) M] [IsCentralScalar S M]
    (f : R →+* S) (g : L → M) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ r x, g (r • x) = f r • g x) :
    ∃ F : TrivSqZeroExt R L →+* TrivSqZeroExt S M,
      (∀ x, (F x).fst = f x.fst) ∧ (∀ x, (F x).snd = g x.snd) ∧
      (∀ r, F (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) ∧
      (∀ x, F (TrivSqZeroExt.inr x) = TrivSqZeroExt.inr (g x)) := by
  have h0 : g 0 = 0 := by simpa using hsmul 0 0
  let φ : TrivSqZeroExt R L → TrivSqZeroExt S M := fun x => (f x.fst, g x.snd)
  have hφ (x) : (φ x).fst = f x.fst := rfl
  have hψ (x) : (φ x).snd = g x.snd := rfl
  let F : TrivSqZeroExt R L →+* TrivSqZeroExt S M :=
    { toFun := φ
      map_one' := by ext <;> simp [hφ,hψ,h0]
      map_mul' := by
        intro x y
        ext <;> simp [hφ,hψ,TrivSqZeroExt.snd_mul, op_smul_eq_smul, hadd, hsmul]
      map_zero' := by ext <;> simp [hφ,hψ,h0]
      map_add' := by intro x y; ext <;> simp [hφ,hψ,hadd] }
  refine ⟨F,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro r
    change φ _ = _
    ext <;> simp [hφ,hψ,h0]
  · intro x
    change φ _ = _
    ext <;> simp [hφ,hψ]
end HodgeAtoms
