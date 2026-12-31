module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Evaluation at the unit recovers the sum. Independence in the target of the
differential forces each coefficient to land in its kernel. -/
theorem dmOrbitRecover {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (P A : C ⥤ E) (U : E ⥤ C)
    [P.Additive] [A.Additive] [U.Additive]
    {B F H : C} (b : P.obj B ≅ A.obj B) (l : P.obj F ≅ A.obj F) (r : P.obj H ≅ A.obj H)
    (d : F ⟶ H) (hd : P.map d ≫ r.hom = l.hom ≫ A.map d)
    (v : B ⟶ F) (hv : v ≫ d = 0)
    (he : ∀ w : B ⟶ F, U.map (b.hom ≫ A.map v ≫ l.inv) = U.map (P.map w) ↔ v = w)
    {I : Type} (c : I → (𝟭 E ≅ 𝟭 E))
    (hu : ∀ i N, U.map ((c i).hom.app N) = 𝟙 (U.obj N))
    (s : Finset I) (w : I → (B ⟶ F))
    (hw : b.hom ≫ A.map v ≫ l.inv = ∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj F))
    (hin : ∀ u : I → (B ⟶ H),
      (∑ i ∈ s, P.map (u i) ≫ (c i).hom.app (P.obj H)) = 0 → ∀ i ∈ s, u i = 0) :
    v = ∑ i ∈ s, w i ∧ ∀ i ∈ s, w i ≫ d = 0 := by
  constructor
  · apply (he _).mp
    rw [hw]
    simp only [Functor.map_sum, Functor.map_comp, hu, Category.comp_id]
  · apply hin (fun i => w i ≫ d)
    have hx : (b.hom ≫ A.map v ≫ l.inv) ≫ P.map d = 0 := by
      have h : l.inv ≫ P.map d = A.map d ≫ r.inv := by
        rw [← cancel_mono r.hom, Category.assoc, hd, l.inv_hom_id_assoc,
          Category.assoc, r.inv_hom_id, Category.comp_id]
      rw [Category.assoc, Category.assoc, h, ← Category.assoc (A.map v), ← A.map_comp,
        hv, A.map_zero, zero_comp, comp_zero]
    rw [hw, Preadditive.sum_comp] at hx
    refine Eq.trans (Finset.sum_congr rfl ?_) hx
    intro i _
    rw [P.map_comp, Category.assoc, Category.assoc]
    exact congrArg (P.map (w i) ≫ ·) ((c i).hom.naturality (P.map d))

end HodgeAtoms
