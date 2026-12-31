module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

variable {C : Type*} [Category C]

/-- If two maps into an object present it as a direct sum, one of them is the first map of a
short exact sequence whose last term is the source of the other. -/
theorem exists_shortExact_of_isIso_biprodDesc [Preadditive C] [HasZeroObject C]
    {A B D : C} [HasBinaryBiproduct D A] (u : D ⟶ B) (v : A ⟶ B) [IsIso (biprod.desc u v)] :
    ∃ (g : B ⟶ D) (h : v ≫ g = 0), (ShortComplex.mk v g h).ShortExact := by
  have hv : v ≫ inv (biprod.desc u v) = biprod.inr := by
    rw [IsIso.comp_inv_eq, biprod.inr_desc]
  have hu : u ≫ inv (biprod.desc u v) = biprod.inl := by
    rw [IsIso.comp_inv_eq, biprod.inl_desc]
  have h0 : v ≫ inv (biprod.desc u v) ≫ (biprod.fst : D ⊞ A ⟶ D) = 0 := by
    rw [← Category.assoc, hv, biprod.inr_fst]
  refine ⟨inv (biprod.desc u v) ≫ biprod.fst, h0, ShortComplex.Splitting.shortExact
    { r := inv (biprod.desc u v) ≫ biprod.snd
      s := u
      f_r := ?_
      s_g := ?_
      id := ?_ }⟩
  · change v ≫ inv (biprod.desc u v) ≫ biprod.snd = 𝟙 _
    rw [← Category.assoc, hv, biprod.inr_snd]
  · change u ≫ inv (biprod.desc u v) ≫ biprod.fst = 𝟙 _
    rw [← Category.assoc, hu, biprod.inl_fst]
  · change (inv (biprod.desc u v) ≫ biprod.snd) ≫ v +
      (inv (biprod.desc u v) ≫ biprod.fst) ≫ u = 𝟙 _
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, add_comm, ← biprod.desc_eq,
      IsIso.inv_hom_id]

/-- A short exact sequence carries over along isomorphisms of its three terms. -/
theorem exists_shortExact_of_iso [HasZeroMorphisms C] {T : ShortComplex C} (hT : T.ShortExact)
    {Y₁ Y₂ Y₃ : C} (i₁ : Y₁ ≅ T.X₁) (i₂ : Y₂ ≅ T.X₂) (i₃ : Y₃ ≅ T.X₃) :
    ∃ (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (hfg : f ≫ g = 0), (ShortComplex.mk f g hfg).ShortExact := by
  refine ⟨i₁.hom ≫ T.f ≫ i₂.inv, i₂.hom ≫ T.g ≫ i₃.inv, by simp [T.zero_assoc], ?_⟩
  have eT : ShortComplex.mk (i₁.hom ≫ T.f ≫ i₂.inv) (i₂.hom ≫ T.g ≫ i₃.inv)
      (by simp [T.zero_assoc]) ≅ T :=
    ShortComplex.isoMk i₁ i₂ i₃ (by simp) (by simp)
  exact ShortComplex.shortExact_of_iso eT.symm hT

end HodgeAtoms
