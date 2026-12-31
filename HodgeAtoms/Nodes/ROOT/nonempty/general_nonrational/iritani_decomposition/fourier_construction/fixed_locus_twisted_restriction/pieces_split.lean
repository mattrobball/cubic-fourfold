module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract

public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- **Splitting a sum along splittings of its members.** Let `Y i` be retracts of `X i`, the first
of them the whole of `X 0`, and let every other `X i` be the sum of `Y i` and a complement. Then the
sum of the `X i` is the sum of the sum of the `Y i` and of any object isomorphic to the sum of the
complements, and the first summand is included by the sum of the inclusions. -/
theorem bigJFixed_pieces_split {n : ℕ} {X Y : Fin (n+1) → C} {N : Fin n → C} (T : ∀ i, Retract (Y i) (X i))
    (h₀ : (T 0).r ≫ (T 0).i = 𝟙 (X 0)) (k : ∀ j : Fin n, Y j.succ ⊞ N j ≅ X j.succ)
    (hk : ∀ j, biprod.inl ≫ (k j).hom = (T j.succ).i) {M : C} (e : M ≅ ⨁ N) :
    ∃ j : (⨁ Y) ⊞ M ≅ ⨁ X, biprod.inl ≫ j.hom = biproduct.map fun i => (T i).i := by
  classical
  let p : ∀ i, X i ⟶ Y i := Fin.cases (T 0).r fun j => (k j).inv ≫ biprod.fst
  let q : (⨁ X) ⟶ ⨁ N := biproduct.lift fun j => biproduct.π X j.succ ≫ (k j).inv ≫ biprod.snd
  let s : (⨁ N) ⟶ ⨁ X := biproduct.desc fun j => biprod.inr ≫ (k j).hom ≫ biproduct.ι X j.succ
  let ii : (⨁ Y) ⟶ ⨁ X := biproduct.map fun i => (T i).i
  have ip : ∀ i, (T i).i ≫ p i = 𝟙 _ := Fin.cases (T 0).retract fun j => by
    change (T j.succ).i ≫ (k j).inv ≫ biprod.fst = _
    rw [← hk,Category.assoc,Iso.hom_inv_id_assoc,biprod.inl_fst]
  have q0 : biproduct.ι X 0 ≫ q = 0 := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Category.assoc,biproduct.lift_π,biproduct.ι_π_ne_assoc X (Fin.succ_ne_zero j).symm,
      zero_comp,zero_comp]
  have qs : ∀ j, biproduct.ι X j.succ ≫ q = ((k j).inv ≫ biprod.snd) ≫ biproduct.ι N j := fun j => by
    refine biproduct.hom_ext _ _ fun l => ?_
    rw [Category.assoc,biproduct.lift_π,Category.assoc]
    by_cases h : j = l
    · subst h
      rw [biproduct.ι_π_self_assoc,biproduct.ι_π_self,Category.comp_id]
    · rw [biproduct.ι_π_ne_assoc X fun a => h (Fin.succ_injective _ a),biproduct.ι_π_ne N h,
        zero_comp,comp_zero]
  have sq : s ≫ q = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_desc_assoc,Category.assoc,Category.assoc,qs]
    simp
  have iq : ii ≫ q = 0 := by
    refine biproduct.hom_ext' _ _ (Fin.cases ?_ fun j => ?_)
    · rw [biproduct.ι_map_assoc,q0,comp_zero,comp_zero]
    · rw [biproduct.ι_map_assoc,qs,← hk]; simp
  have sp : s ≫ biproduct.map p = 0 := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    rw [biproduct.ι_desc_assoc,Category.assoc,Category.assoc,biproduct.ι_map]
    simp [p]
  have tot : biproduct.map p ≫ ii + q ≫ s = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ (Fin.cases ?_ fun j => ?_)
    · rw [Preadditive.comp_add,← Category.assoc _ q,q0,zero_comp,add_zero,biproduct.ι_map_assoc,
        biproduct.ι_map,Category.comp_id,← Category.assoc]
      exact (congrArg (fun z => z ≫ biproduct.ι X 0) h₀).trans (Category.id_comp _)
    · rw [Preadditive.comp_add,← Category.assoc _ q,qs,biproduct.ι_map_assoc,biproduct.ι_map,
        Category.assoc,biproduct.ι_desc,Category.comp_id,← hk]
      change ((k j).inv ≫ biprod.fst) ≫ _ + _ = _
      have t : (k j).inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          (k j).hom ≫ biproduct.ι X j.succ = biproduct.ι X j.succ := by
        rw [biprod.total,Category.id_comp,Iso.inv_hom_id_assoc]
      simpa only [Preadditive.comp_add,Preadditive.add_comp,Category.assoc] using t
  refine ⟨⟨biprod.desc ii (e.hom ≫ s),biprod.lift (biproduct.map p) (q ≫ e.inv),?_,?_⟩,
    biprod.inl_desc _ _⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inl_fst]
      refine biproduct.hom_ext' _ _ fun i => ?_
      rw [biproduct.ι_map_assoc,biproduct.ι_map,← Category.assoc,ip,Category.id_comp,Category.comp_id]
    · simp only [Category.assoc,biprod.inl_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inl_snd]
      rw [← Category.assoc,iq,zero_comp]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_fst,Category.comp_id,biprod.inr_fst]
      rw [sp,comp_zero]
    · simp only [Category.assoc,biprod.inr_desc_assoc,biprod.lift_snd,Category.comp_id,biprod.inr_snd]
      rw [← Category.assoc s,sq,Category.id_comp,Iso.hom_inv_id]
  · rw [biprod.lift_desc,Category.assoc,Iso.inv_hom_id_assoc,tot]

end HodgeAtoms.Stack
