module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Triangulated.Functor

open CategoryTheory Pretriangulated

public noncomputable section

namespace HodgeAtoms.Stack

universe u1 v1 w1 u2 v2 w2

/-- Naturality of the connecting morphism of a short exact sequence under a triangulated
functor between derived categories, determined up to a subsingleton of degree-one
morphisms from the shifted first term. -/
theorem affineObstruction_connecting_naturality
    {A : Type u1} [Category.{v1} A] [Abelian A] [HasDerivedCategory.{w1} A]
    {B : Type u2} [Category.{v2} B] [Abelian B] [HasDerivedCategory.{w2} B]
    (P : DerivedCategory.{w1} A ⥤ DerivedCategory.{w2} B)
    [P.CommShift ℤ] [P.IsTriangulated]
    {E : ShortComplex A} (hE : E.ShortExact)
    {M : ShortComplex B} (hM : M.ShortExact)
    {a : P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁) ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₁}
    {b : P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₂) ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₂}
    {c : P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₃) ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₃}
    (hab : P.map ((DerivedCategory.singleFunctor A 0).map E.f) ≫ b =
      a ≫ (DerivedCategory.singleFunctor B 0).map M.f)
    (hbc : P.map ((DerivedCategory.singleFunctor A 0).map E.g) ≫ c =
      b ≫ (DerivedCategory.singleFunctor B 0).map M.g)
    [Subsingleton (P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁)⟦(1 : ℤ)⟧ ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₃)] :
    P.map hE.singleδ ≫
        (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj E.X₁) ≫
        a⟦(1 : ℤ)⟧' =
      c ≫ hM.singleδ := by
  let T₁ := P.mapTriangle.obj hE.singleTriangle
  let T₂ := hM.singleTriangle
  have hT₁ : T₁ ∈ distTriang (DerivedCategory B) := by
    dsimp only [T₁]
    exact P.map_distinguished hE.singleTriangle hE.singleTriangle_distinguished
  have hT₂ : T₂ ∈ distTriang (DerivedCategory B) := by
    dsimp only [T₂]
    exact hM.singleTriangle_distinguished
  have hT₁obj : T₁.obj₁ = P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁) := by
    change P.obj hE.singleTriangle.obj₁ = _
    rw [ShortComplex.ShortExact.singleTriangle_obj₁]
  have hT₁mor₃ : T₁.mor₃ =
      P.map hE.singleδ ≫
        (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj E.X₁) := by
    change P.map hE.singleTriangle.mor₃ ≫
        (P.commShiftIso (1 : ℤ)).hom.app hE.singleTriangle.obj₁ = _
    rw [ShortComplex.ShortExact.singleTriangle_mor₃]
    rfl
  have hab' : T₁.mor₁ ≫ b = a ≫ T₂.mor₁ := by
    dsimp only [T₁, T₂]
    simpa only [Functor.mapTriangle_obj, Triangle.mk_mor₁,
      ShortComplex.ShortExact.singleTriangle_mor₁] using hab
  obtain ⟨c', hc'₁, hc'₂⟩ :=
    complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b hab'
  let c'' : P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₃) ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₃ := c'
  have hc''₁ : T₁.mor₂ ≫ c'' = b ≫ T₂.mor₂ := hc'₁
  have hc''₂ : T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c'' ≫ T₂.mor₃ := hc'₂
  have hbc' : T₁.mor₂ ≫ c = b ≫ T₂.mor₂ := by
    dsimp only [T₁, T₂]
    simpa only [Functor.mapTriangle_obj, Triangle.mk_mor₂,
      ShortComplex.ShortExact.singleTriangle_mor₂] using hbc
  have hzero : T₁.mor₂ ≫ (c - c'') = 0 := by
    rw [Preadditive.comp_sub, hbc', hc''₁, sub_self]
  have hsubT₁ : Subsingleton (T₁.obj₁⟦(1 : ℤ)⟧ ⟶
      (DerivedCategory.singleFunctor B 0).obj M.X₃) := by
    rw [hT₁obj]
    infer_instance
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T₁ hT₁ (c - c'') hzero
  have hg0 : g = 0 := @Subsingleton.elim _ hsubT₁ g 0
  have hcc' : c - c'' = 0 := by
    rw [hg, hg0]
    simp
  have hc : c = c'' := eq_of_sub_eq_zero hcc'
  have hleft :
      P.map hE.singleδ ≫
          (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj E.X₁) ≫
          a⟦(1 : ℤ)⟧' =
        T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' := by
    rw [hT₁mor₃]
    exact (Category.assoc _ _ _).symm
  rw [hleft, hc''₂]
  dsimp only [T₂]
  rw [ShortComplex.ShortExact.singleTriangle_mor₃, ← hc]

end HodgeAtoms.Stack
