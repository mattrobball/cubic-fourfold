module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public noncomputable section

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- A distinguished fibre square gives the fibre of the composite, with matching third maps. -/
theorem exists_fibre_out_of_distinguished_square
    {W E L B Z : C} (i : W ⟶ E) (a : W ⟶ L) (φ : E ⟶ B) (r : L ⟶ B)
    (t : B ⟶ Z) (m : Z ⟶ L⟦(1 : ℤ)⟧) (δ : B ⟶ W⟦(1 : ℤ)⟧)
    (hT : Triangle.mk t m (-(r⟦(1 : ℤ)⟧')) ∈ distTriang C)
    (hS : Triangle.mk (biprod.lift i a) (biprod.desc φ (-r)) δ ∈ distTriang C) :
    ∃ out : Z ⟶ W⟦(1 : ℤ)⟧,
      Triangle.mk i (φ ≫ t) out ∈ distTriang C ∧ out ≫ a⟦(1 : ℤ)⟧' = m := by
  have h1 : Triangle.mk r t m ∈ distTriang C := (rotate_distinguished_triangle _).2 hT
  have h13 : Triangle.mk (-r) t (-m) ∈ distTriang C := by
    refine isomorphic_distinguished _ h1 _ ?_
    refine Triangle.isoMk _ _ (-(Iso.refl L)) (Iso.refl B) (Iso.refl Z) ?_ ?_ ?_ <;> simp
  have h12 : Triangle.mk (biprod.inr : L ⟶ E ⊞ L) biprod.fst (0 : E ⟶ L⟦(1 : ℤ)⟧)
      ∈ distTriang C := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished L E) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl L) (biprod.braiding E L) (Iso.refl E) ?_ ?_ ?_
    · change (biprod.inr : L ⟶ E ⊞ L) ≫ (biprod.braiding E L).hom =
        𝟙 L ≫ (biprod.inl : L ⟶ L ⊞ E)
      apply biprod.hom_ext <;> simp
    · simp [binaryBiproductTriangle]
    · simp [binaryBiproductTriangle]
  have h23 := rot_of_distTriang _ hS
  let O := Triangulated.someOctahedron (u₁₂ := (biprod.inr : L ⟶ E ⊞ L))
    (u₂₃ := biprod.desc φ (-r)) (u₁₃ := -r) (by simp) h12 h23 h13
  have hm1 : O.m₁ = φ ≫ t := by
    have := O.comm₁
    have h := congrArg (fun f => (biprod.inl : E ⟶ E ⊞ L) ≫ f) this
    simpa using h
  refine ⟨O.m₃, ?_, ?_⟩
  · refine (rotate_distinguished_triangle _).2 ?_
    have hmem := O.mem
    rw [hm1] at hmem
    have e : (-(biprod.lift i a)⟦(1 : ℤ)⟧') ≫ (biprod.fst : E ⊞ L ⟶ E)⟦(1 : ℤ)⟧' =
        -(i⟦(1 : ℤ)⟧') := by
      rw [Preadditive.neg_comp, ← Functor.map_comp, biprod.lift_fst]
    change Triangle.mk (φ ≫ t) O.m₃ (-(i⟦(1 : ℤ)⟧')) ∈ distTriang C
    rw [← e]
    exact hmem
  · have h4 := congrArg (fun f => f ≫ (biprod.snd : E ⊞ L ⟶ L)⟦(1 : ℤ)⟧') O.comm₄
    simp only [Category.assoc, ← Functor.map_comp, Triangle.mk_mor₁] at h4
    simpa [← Functor.map_comp] using h4.symm

end HodgeAtoms.Stack
