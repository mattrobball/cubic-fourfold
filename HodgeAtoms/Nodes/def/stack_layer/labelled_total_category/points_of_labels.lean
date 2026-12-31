module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Points of the square of a quotient functor, from labelled arrows
-/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

set_option autoImplicit false

/-- Let `T` be a functor, let `m` be a family of invertible arrows `T (pr z) ⟶ T (act z)`, and let the
labelled arrows `I x ⟶ I y` act on the images under `T`, such that every arrow `T x ⟶ T y` comes from
exactly one vertical labelled arrow. If the labelled arrows `act z ⟶ pr z` are inverse to `m` and give all
labels, then the square of `T` with `pr` and `act` satisfies the two lifting conditions of a fibre
product. -/
theorem exists_points_of_labels {𝔅 𝔎 W ℒ 𝒯 : Type*} [Category* 𝔅] [Category* 𝔎] [Category* W]
    [Category* ℒ] [Category* 𝒯] (T : 𝔅 ⥤ 𝔎) (pr act : W ⥤ 𝔅)
    (m : ∀ z, T.obj (pr.obj z) ⟶ T.obj (act.obj z)) [∀ z, IsIso (m z)]
    (I : 𝔅 ⥤ ℒ) [I.Faithful] (Q : 𝔎 ⥤ 𝒯) [Q.Faithful]
    (Λ : ∀ x y : 𝔅, (I.obj x ⟶ I.obj y) → (Q.obj (T.obj x) ⟶ Q.obj (T.obj y)))
    (Λ_comp : ∀ (x y z : 𝔅) (ψ : I.obj x ⟶ I.obj y) (ψ' : I.obj y ⟶ I.obj z),
      Λ x y ψ ≫ Λ y z ψ' = Λ x z (ψ ≫ ψ'))
    (Λ_map : ∀ (x y : 𝔅) (k : x ⟶ y), Λ x y (I.map k) = Q.map (T.map k))
    (vert : ∀ x y : 𝔅, (I.obj x ⟶ I.obj y) → Prop)
    (vert_comp : ∀ (x y z : 𝔅) (ψ : I.obj x ⟶ I.obj y) (ψ' : I.obj y ⟶ I.obj z),
      vert x y ψ → vert y z ψ' → vert x z (ψ ≫ ψ'))
    (vert_map : ∀ (x y : 𝔅) (k : x ⟶ y), vert x y (I.map k))
    (lift : ∀ (x y : 𝔅) (θ : T.obj x ⟶ T.obj y), ∃! ψ, vert x y ψ ∧ Λ x y ψ = Q.map θ)
    (tr : ∀ z, I.obj (act.obj z) ⟶ I.obj (pr.obj z)) [∀ z, Mono (tr z)]
    (tr_vert : ∀ z, vert _ _ (tr z))
    (tr_nat : ∀ (z z' : W) (f : z ⟶ z'),
      I.map (act.map f) ≫ tr z' = tr z ≫ I.map (pr.map f))
    (hm : ∀ z, Q.map (m z) ≫ Λ _ _ (tr z) = 𝟙 _)
    (L₁ : ∀ (x y : 𝔅) (ψ : I.obj x ⟶ I.obj y), vert x y ψ →
      ∃ (z : W) (f : pr.obj z ⟶ x) (k : act.obj z ⟶ y), tr z ≫ I.map f ≫ ψ = I.map k)
    (L₂ : ∀ (z z' : W) (a : pr.obj z ⟶ pr.obj z') (b : act.obj z ⟶ act.obj z'),
      tr z ≫ I.map a = I.map b ≫ tr z' → ∃ f : z ⟶ z', pr.map f = a) :
    (∀ (x y : W) (a : pr.obj x ⟶ pr.obj y) (b : act.obj x ⟶ act.obj y),
      T.map a ≫ m y = m x ≫ T.map b → ∃ f : x ⟶ y, pr.map f = a ∧ act.map f = b) ∧
    (∀ (a b : 𝔅) (θ : T.obj a ⟶ T.obj b), ∃ (x : W) (f : pr.obj x ⟶ a) (g : act.obj x ⟶ b),
      T.map f ≫ θ = m x ≫ T.map g) := by
  have hinv : ∀ z, Λ _ _ (tr z) = Q.map (inv (m z)) := fun z => by
    rw [Functor.map_inv]
    exact IsIso.eq_inv_of_hom_inv_id (hm z)
  constructor
  · intro x y a b h
    have h' : inv (m x) ≫ T.map a = T.map b ≫ inv (m y) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h]
    have key : tr x ≫ I.map a = I.map b ≫ tr y := by
      obtain ⟨ψ, -, hψ⟩ := lift _ _ (T.map b ≫ inv (m y))
      refine (hψ _ ⟨vert_comp _ _ _ _ _ (tr_vert x) (vert_map _ _ a), ?_⟩).trans
        (hψ _ ⟨vert_comp _ _ _ _ _ (vert_map _ _ b) (tr_vert y), ?_⟩).symm
      · rw [← Λ_comp, Λ_map, hinv, ← Q.map_comp, h']
      · rw [← Λ_comp, Λ_map, hinv, ← Q.map_comp]
    obtain ⟨f, hf⟩ := L₂ x y a b key
    refine ⟨f, hf, I.map_injective ((cancel_mono (tr y)).mp ?_)⟩
    rw [tr_nat, hf, key]
  · intro a b θ
    obtain ⟨ψ, ⟨h₁, h₂⟩, -⟩ := lift a b θ
    obtain ⟨z, f, k, h⟩ := L₁ a b ψ h₁
    refine ⟨z, f, k, Q.map_injective ?_⟩
    rw [Q.map_comp, Q.map_comp, ← Λ_map _ _ k, ← h, ← Λ_comp, ← Λ_comp, h₂, Λ_map,
      ← Category.assoc, hm, Category.id_comp]

end HodgeAtoms.Stack
