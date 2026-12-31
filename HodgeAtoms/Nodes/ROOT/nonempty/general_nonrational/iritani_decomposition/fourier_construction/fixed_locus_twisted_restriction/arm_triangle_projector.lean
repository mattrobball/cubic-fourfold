module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- Compatible retracts of the first two objects of a distinguished triangle extend to a retract
of the third object whose projector commutes with the other two maps. -/
theorem bigJFixed_arm_triangle_projector {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C] {E G U V S : C} {a : U ⟶ V} {b : V ⟶ S} {d : S ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b d ∈ distTriang C) (A : Retract E U) (L : Retract G V)
    (ha : a ≫ L.r ≫ L.i = A.r ≫ A.i ≫ a) :
    ∃ (Z : C) (N : Retract Z S),
      b ≫ N.r ≫ N.i = L.r ≫ L.i ≫ b ∧
      d ≫ A.r⟦(1 : ℤ)⟧' ≫ A.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ d := by
  obtain ⟨Z, b₁, d₁, h₁⟩ := distinguished_cocone_triangle (A.i ≫ a ≫ L.r)
  have hin : (A.i ≫ a ≫ L.r) ≫ L.i = A.i ≫ a := by
    rw [Category.assoc, Category.assoc, ha, A.retract_assoc]
  have hout : a ≫ L.r = A.r ≫ A.i ≫ a ≫ L.r := by
    have h := congrArg (· ≫ L.r) ha
    simpa only [Category.assoc, L.retract, Category.comp_id] using h
  obtain ⟨n, hn₁, hn₂⟩ : ∃ n : Z ⟶ S, b₁ ≫ n = L.i ≫ b ∧ d₁ ≫ A.i⟦(1 : ℤ)⟧' = n ≫ d :=
    complete_distinguished_triangle_morphism _ _ h₁ full A.i L.i hin
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : S ⟶ Z, b ≫ m = L.r ≫ b₁ ∧ d ≫ A.r⟦(1 : ℤ)⟧' = m ≫ d₁ :=
    complete_distinguished_triangle_morphism _ _ full h₁ A.r L.r hout
  have hb : b₁ ≫ n ≫ m = b₁ := by
    rw [reassoc_of% hn₁, hm₁, L.retract_assoc]
  have hd : (n ≫ m) ≫ d₁ = d₁ := by
    rw [Category.assoc, ← hm₂, ← reassoc_of% hn₂, ← Functor.map_comp,
      A.retract, CategoryTheory.Functor.map_id, Category.comp_id]
  let φ : Triangle.mk (A.i ≫ a ≫ L.r) b₁ d₁ ⟶ Triangle.mk (A.i ≫ a ≫ L.r) b₁ d₁ :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := n ≫ m
      comm₁ := by simp
      comm₂ := by simpa using hb
      comm₃ := by simpa using hd.symm }
  have hu : IsIso (n ≫ m) := isIso₃_of_isIso₁₂ φ h₁ h₁
    (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  have hb' : b₁ ≫ inv (n ≫ m) = b₁ := by rw [IsIso.comp_inv_eq, hb]
  have hd' : inv (n ≫ m) ≫ d₁ = d₁ := by rw [IsIso.inv_comp_eq, hd]
  refine ⟨Z, ⟨n, m ≫ inv (n ≫ m), by rw [← Category.assoc, IsIso.hom_inv_id]⟩, ?_, ?_⟩
  · change b ≫ (m ≫ inv (n ≫ m)) ≫ n = _
    rw [Category.assoc, reassoc_of% hm₁, reassoc_of% hb', hn₁]
  · change _ = (m ≫ inv (n ≫ m)) ≫ n ≫ d
    rw [← hn₂, Category.assoc, reassoc_of% hd', reassoc_of% hm₂]

end HodgeAtoms.Stack
