module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- The algebra of the generation argument, for modules and linear maps only:
an element whose image under `e` has components on the three supports is the
leading term of a sum of two shifted constants and one included element
related to a third constant by `Rel`, when each shift of a constant has the
leading term prescribed by the support maps composed with the surjective
restrictions and translations, and the third family exists in existential
form. -/
@[blueprint "master_fourier_homogeneous_input_shift_generation_rel"]
theorem shiftGeneration_of_components_rel {R : Type*} [CommRing R]
    {L LX LXt LZ L2 Q V : Type*}
    [AddCommGroup L] [AddCommGroup LX] [AddCommGroup LXt] [AddCommGroup LZ]
    [AddCommGroup L2] [AddCommGroup Q] [AddCommGroup V]
    [Module R L] [Module R LX] [Module R LXt] [Module R LZ] [Module R L2]
    [Module R Q] [Module R V]
    (co : Q →ₗ[R] L) (con : Q → Prop) (hcon : ∀ u, ∃ x, con x ∧ co x = u)
    (P₁ : LXt →ₗ[R] L2) (P₂ : LX →ₗ[R] L2) (P₃ : LZ →ₗ[R] L2)
    (P₂L : LX →ₗ[R] L) (P₃L : LZ →ₗ[R] L) (e : L →ₗ[R] L2)
    (he₂ : ∀ a, e (P₂L a) = P₂ a) (he₃ : ∀ a, e (P₃L a) = P₃ a)
    (R₁ : L →ₗ[R] LXt) (hR₁ : Function.Surjective R₁)
    (R₂ : L →ₗ[R] LX) (hR₂ : Function.Surjective R₂)
    (t₁ : LXt →ₗ[R] LXt) (ht₁ : Function.Surjective t₁)
    (t₂ : LX →ₗ[R] LX) (ht₂ : Function.Surjective t₂)
    (t₃ : LZ →ₗ[R] LZ) (ht₃ : Function.Surjective t₃)
    (i : Q →ₗ[R] V) (Sh B : Q →ₗ[R] V) (LT : V →ₗ[R] L2)
    (hLTi : ∀ s, LT (i s) = e (co s))
    (Rel : Q → Q → Prop)
    (hS : ∀ c, con c → LT (Sh c) = P₁ (t₁ (R₁ (co c))) ∧ LT (B c) = P₂ (t₂ (R₂ (co c))))
    (hE : ∀ u, ∃ c, con c ∧ ∃ s α, Rel c s ∧ co s = P₃L (t₃ u) + P₂L α)
    (f : L) (hf : ∃ q a c, e f = P₁ q + P₂ a + P₃ c) :
    ∃ c₁ c₂ c₃, con c₁ ∧ con c₂ ∧ con c₃ ∧ ∃ s₃, Rel c₃ s₃ ∧
      e f = LT (Sh c₁ + B c₂ + i s₃) := by
  obtain ⟨q, a, c, hf⟩ := hf
  obtain ⟨u, rfl⟩ := ht₃ c
  obtain ⟨c₃, hc₃, s₃, α, hrel, hs₃⟩ := hE u
  obtain ⟨q', rfl⟩ := ht₁ q
  obtain ⟨p₁, rfl⟩ := hR₁ q'
  obtain ⟨c₁, hc₁, rfl⟩ := hcon p₁
  obtain ⟨d', hd'⟩ := ht₂ (a - α)
  obtain ⟨p₂, hp₂⟩ := hR₂ d'
  obtain ⟨c₂, hc₂, hc₂eq⟩ := hcon p₂
  have haα : P₂ a = P₂ (t₂ (R₂ (co c₂))) + P₂ α := by
    rw [hc₂eq, hp₂, hd', map_sub]
    abel
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, s₃, hrel, ?_⟩
  rw [map_add, map_add, (hS c₁ hc₁).1, (hS c₂ hc₂).2, hLTi, hs₃, map_add e, he₃, he₂, hf, haα]
  abel

end HodgeAtoms
