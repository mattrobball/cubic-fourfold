module
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public section
open CategoryTheory Limits Pretriangulated
namespace HodgeAtoms.Stack

/-- The inclusion of the first summand in the two boundary terms yields
an extension by the second with the specified connecting morphism. -/
theorem bigJFixed_product_octahedron
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    {X A B P Q : D} [HasBinaryBiproduct P Q]
    {p : X ⟶ A} {t : A ⟶ P} {m : P ⟶ X⟦(1 : ℤ)⟧}
    {q : X ⟶ B} {s : B ⟶ P ⊞ Q} {n : Q ⟶ X⟦(1 : ℤ)⟧}
    (ha : Triangle.mk p t m ∈ distTriang D)
    (hb : Triangle.mk q s (biprod.desc m n) ∈ distTriang D) :
    ∃ i : A ⟶ B, p ≫ i = q ∧ i ≫ s = t ≫ biprod.inl ∧
      Triangle.mk i (s ≫ biprod.snd) (n ≫ p⟦(1 : ℤ)⟧') ∈ distTriang D := by
  have h₁ : Triangle.mk m (-p⟦(1 : ℤ)⟧') (-t⟦(1 : ℤ)⟧') ∈ distTriang D :=
    (rotate_distinguished_triangle _).mp ((rotate_distinguished_triangle _).mp ha)
  have h₂ : Triangle.mk (biprod.desc m n) (-q⟦(1 : ℤ)⟧') (-s⟦(1 : ℤ)⟧') ∈ distTriang D :=
    (rotate_distinguished_triangle _).mp ((rotate_distinguished_triangle _).mp hb)
  let o := Triangulated.someOctahedron (biprod.inl_desc m n)
    (binaryBiproductTriangle_distinguished P Q) h₂ h₁
  let F := shiftFunctor D (1 : ℤ)
  let i := F.preimage o.m₃
  have hi : i⟦(1 : ℤ)⟧' = o.m₃ := F.map_preimage _
  refine ⟨i, F.map_injective ?_, F.map_injective ?_, ?_⟩
  · have e := o.comm₃
    rw [Preadditive.neg_comp, neg_inj] at e
    rw [Functor.map_comp]
    exact (congrArg (p⟦(1 : ℤ)⟧' ≫ ·) hi).trans e
  · have e := o.comm₄
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] at e
    rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (· ≫ s⟦(1 : ℤ)⟧') hi).trans e.symm
  · have h : o.m₁ = -(n ≫ p⟦(1 : ℤ)⟧') := by
      have e := congrArg (fun r => biprod.inr ≫ r) o.comm₁
      simpa using e
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    let ε : A⟦(1 : ℤ)⟧ ≅ A⟦(1 : ℤ)⟧ := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
    refine isomorphic_distinguished _ o.mem _
      (Triangle.isoMk _ _ (Iso.refl _) ε (Iso.refl _) ?_ ?_ ?_)
    all_goals simp [ε,h,hi]
end HodgeAtoms.Stack
