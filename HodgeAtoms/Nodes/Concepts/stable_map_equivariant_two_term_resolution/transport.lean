module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A fully faithful additive comparison transports independence and, when available,
finite expansion of maps in a family of natural scalar operators. -/
theorem dmOrbitTransport {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] (P : C ⥤ D) (K : D ⥤ E) (A : C ⥤ E)
    [K.Additive] [K.Full] [K.Faithful] (e : P ⋙ K ≅ A) {B F : C} {I : Type}
    (t : I → (P.obj F ⟶ P.obj F)) (c : I → (𝟭 E ≅ 𝟭 E))
    (hc : ∀ i, K.map (t i) = (c i).hom.app (K.obj (P.obj F)))
    (Q : Prop)
    (h : (∀ (s : Finset I) (w : I → (B ⟶ F)),
      (∑ i ∈ s, P.map (w i) ≫ t i) = 0 → ∀ i ∈ s, w i = 0) ∧
      (Q → ∀ x : P.obj B ⟶ P.obj F, ∃ (s : Finset I) (w : I → (B ⟶ F)),
        x = ∑ i ∈ s, P.map (w i) ≫ t i)) :
    (∀ (s : Finset I) (w : I → (B ⟶ F)),
      (∑ i ∈ s, A.map (w i) ≫ (c i).hom.app (A.obj F)) = 0 → ∀ i ∈ s, w i = 0) ∧
      (Q → ∀ x : A.obj B ⟶ A.obj F, ∃ (s : Finset I) (w : I → (B ⟶ F)),
        x = ∑ i ∈ s, A.map (w i) ≫ (c i).hom.app (A.obj F)) := by
  have key (s : Finset I) (w : I → (B ⟶ F)) :
      K.map (∑ i ∈ s, P.map (w i) ≫ t i) ≫ e.hom.app F =
      e.hom.app B ≫ ∑ i ∈ s, A.map (w i) ≫ (c i).hom.app (A.obj F) := by
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : K.map (P.map (w i)) ≫ e.hom.app F = e.hom.app B ≫ A.map (w i) :=
      e.hom.naturality (w i)
    have hs : (c i).hom.app (K.obj (P.obj F)) ≫ e.hom.app F =
        e.hom.app F ≫ (c i).hom.app (A.obj F) := ((c i).hom.naturality (e.hom.app F)).symm
    rw [K.map_comp, hc, Category.assoc, hs, ← Category.assoc, hn, Category.assoc]
  constructor
  · intro s w hw
    apply h.1 s w
    apply K.map_injective
    rw [← cancel_mono (e.hom.app F), key, hw, K.map_zero, zero_comp, comp_zero]
  · intro hQ x
    obtain ⟨s,w,hw⟩ := h.2 hQ (K.preimage (e.hom.app B ≫ x ≫ e.inv.app F))
    refine ⟨s,w,?_⟩
    rw [← cancel_epi (e.hom.app B), ← key, ← hw, K.map_preimage, Category.assoc,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end HodgeAtoms
