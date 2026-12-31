module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D]

/-- The lift of a differential, pulled back, is the lift on the pullback. All the squares needed for
this are assumed. -/
theorem pulled_lift_eq (L : C ⥤ D) {A B P P' E E' : C} (s : A ≅ B) (p : A ⟶ P) (v : P ⟶ P')
    (θ : E ≅ P') (m : E ⟶ E') {K K' A' V X Z : D} (s₂ : L.obj B ⟶ K) (τ : K ⟶ K') (s₃ : A' ≅ K')
    (p₃ : A' ⟶ V) (v₃ : V ⟶ X) (i : L.obj P' ≅ X) (dz : L.obj P ⟶ Z) (ez : V ⟶ Z) (ez' : Z ⟶ V)
    (e : L.obj A ⟶ A') (h₀ : ez ≫ ez' = 𝟙 V) (h₁ : L.map s.hom ≫ s₂ ≫ τ = e ≫ s₃.hom)
    (h₂ : L.map p ≫ dz = e ≫ p₃ ≫ ez) (h₃ : L.map v ≫ i.hom = dz ≫ ez' ≫ v₃) :
    s₂ ≫ τ ≫ (s₃.inv ≫ p₃) ≫ v₃ ≫ (L.mapIso θ ≪≫ i).inv ≫ L.map m =
      L.map ((s.inv ≫ p ≫ v ≫ θ.inv) ≫ m) := by
  have h : L.map p ≫ L.map v = e ≫ p₃ ≫ v₃ ≫ i.inv := by
    rw [← cancel_mono i.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₃, reassoc_of% h₂, reassoc_of% h₀]
  rw [← cancel_epi (L.map s.hom), reassoc_of% h₁, ← L.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [L.map_comp, reassoc_of% h, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]

variable [Preadditive C] [HasBinaryBiproducts C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasBinaryBiproducts D]

/-- The distinguished triangle transported along the biproduct comparison retains the prescribed second component of the outgoing arrow. -/
theorem exists_difference_triangle_inr (L : C ⥤ D) [L.Additive] {E₁ E₂ E : C} (i : E₁ ⊞ E₂ ≅ E)
    {Ω G : D} (a : Ω ⟶ L.obj E₁) (b : Ω ⟶ L.obj E₂) (y : L.obj E₁ ⊞ L.obj E₂ ⟶ G)
    (h : ∃ δ, Triangle.mk (biprod.lift a (-b)) y δ ∈ distTriang D) :
    ∃ (j : L.obj E ⟶ G) (δ : G ⟶ Ω⟦(1 : ℤ)⟧),
      Triangle.mk (a ≫ L.map (biprod.inl ≫ i.hom) - b ≫ L.map (biprod.inr ≫ i.hom)) j δ ∈
      distTriang D ∧ L.map (biprod.inr ≫ i.hom) ≫ j = biprod.inr ≫ y := by
  obtain ⟨δ, h⟩ := h
  let e : L.obj E₁ ⊞ L.obj E₂ ≅ L.obj E :=
    { hom := biprod.desc (L.map (biprod.inl ≫ i.hom)) (L.map (biprod.inr ≫ i.hom))
      inv := biprod.lift (L.map (i.inv ≫ biprod.fst)) (L.map (i.inv ≫ biprod.snd))
      hom_inv_id := by
        ext <;> simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
          biprod.lift_fst, biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd,
          biprod.inr_fst, biprod.inr_snd, ← L.map_comp, Iso.hom_inv_id_assoc, L.map_id, L.map_zero]
      inv_hom_id := by
        rw [biprod.lift_desc, ← L.map_comp, ← L.map_comp, ← L.map_add]
        have : (i.inv ≫ biprod.fst) ≫ biprod.inl ≫ i.hom + (i.inv ≫ biprod.snd) ≫ biprod.inr ≫ i.hom =
            𝟙 E := by
          rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
            ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp,
            Iso.inv_hom_id]
        rw [this, L.map_id] }
  have hr : L.map (biprod.inr ≫ i.hom) ≫ e.inv ≫ y = biprod.inr ≫ y := by
    have hr' : biprod.inr ≫ e.hom = L.map (biprod.inr ≫ i.hom) := biprod.inr_desc _ _
    rw [← hr', Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨e.inv ≫ y, δ, isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_), hr⟩
  · dsimp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_mor₁, Iso.refl_hom, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.id_comp]
    change _ = biprod.lift a (-b) ≫ biprod.desc _ _
    rw [biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg]
  · simp
  · simp

/-- A triangle whose middle term is the image of a sum, with the first map written as a difference. -/
theorem exists_difference_triangle (L : C ⥤ D) [L.Additive] {E₁ E₂ E : C} (i : E₁ ⊞ E₂ ≅ E)
    {Ω G : D} (a : Ω ⟶ L.obj E₁) (b : Ω ⟶ L.obj E₂) (y : L.obj E₁ ⊞ L.obj E₂ ⟶ G)
    (h : ∃ δ, Triangle.mk (biprod.lift a (-b)) y δ ∈ distTriang D) :
    ∃ (j : L.obj E ⟶ G) (δ : G ⟶ Ω⟦(1 : ℤ)⟧),
      Triangle.mk (a ≫ L.map (biprod.inl ≫ i.hom) - b ≫ L.map (biprod.inr ≫ i.hom)) j δ ∈
      distTriang D := by
  obtain ⟨j, δ, hδ, -⟩ := exists_difference_triangle_inr L i a b y h
  exact ⟨j, δ, hδ⟩

end HodgeAtoms
