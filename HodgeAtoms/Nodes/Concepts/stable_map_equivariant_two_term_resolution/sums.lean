module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Combine a finite family of intertwiners on a common source with different structures
into one intertwiner through which their sum factors, preserving annihilation by d. -/
theorem linearizedSumFactor {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C]
    (P A : C ⥤ D) [P.Additive] [A.Additive]
    (Q : C → Prop) (hQ : ∀ {X Y}, Q X → Q Y → Q (X ⊞ Y))
    (L : C → Type*) (u : ∀ {M}, L M → (P.obj M ⟶ A.obj M)) :
    (∀ (M N : C) (m : L M) (n : L N),
      ∃ z : L (M ⊞ N),
        P.map biprod.fst ≫ (u m) = (u z) ≫ A.map biprod.fst ∧
        P.map biprod.snd ≫ (u n) = (u z) ≫ A.map biprod.snd) →
    ∀ (B F H : C)
      (_ : Q B) (_ : L B) (l : L F)
      (d : F ⟶ H) {ι : Type} (v : ι → (B ⟶ F)) (s : Finset ι),
      (∀ i ∈ s, v i ≫ d = 0 ∧ ∃ b : L B, P.map (v i) ≫ (u l) = (u b) ≫ A.map (v i)) →
      ∀ a : B ⟶ F, a = ∑ i ∈ s, v i →
      ∃ (E : C) (_ : Q E)
        (e : L E) (j : B ⟶ E) (w : E ⟶ F),
        j ≫ w = a ∧ w ≫ d = 0 ∧ P.map w ≫ (u l) = (u e) ≫ A.map w := by
  classical
  intro join B F H hB b l d ι v s
  suffices (∀ i ∈ s, v i ≫ d = 0 ∧ ∃ b : L B, P.map (v i) ≫ (u l) = (u b) ≫ A.map (v i)) →
      ∃ (E : C) (_ : Q E) (e : L E) (j : B ⟶ E) (w : E ⟶ F),
        j ≫ w = ∑ i ∈ s, v i ∧ w ≫ d = 0 ∧ P.map w ≫ (u l) = (u e) ≫ A.map w by
    rintro h _ rfl
    exact this h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨B,hB,b,𝟙 _,0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    intro hv
    obtain ⟨hd,t,he⟩ := hv i (Finset.mem_insert_self _ _)
    obtain ⟨E,hE,e,j,w,hj,hw,he'⟩ := ih fun k hk => hv k (Finset.mem_insert_of_mem hk)
    obtain ⟨z,hf,hs⟩ := join B E t e
    refine ⟨B ⊞ E,hQ hB hE,z,biprod.lift (𝟙 _) j,
      biprod.desc (v i) w,?_,?_,?_⟩
    · rw [biprod.lift_desc, Category.id_comp, hj, Finset.sum_insert hi]
    · rw [biprod.desc_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
        hd,hw,comp_zero,comp_zero,add_zero]
    · rw [biprod.desc_eq, P.map_add, A.map_add, P.map_comp, P.map_comp, A.map_comp,
        A.map_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        Category.assoc, he, he', ← Category.assoc _ (u t), ← Category.assoc _ (u e),
        hf, hs, Category.assoc, Category.assoc]

end HodgeAtoms
