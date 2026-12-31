module

public import Mathlib.CategoryTheory.Triangulated.Functor

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- The boundary is equivariant after pushforward when the third component
of the triangle morphism is unique before pushforward. -/
theorem bigJFixed_boundary_lift {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (H : C ⥤ C) [H.CommShift ℤ] [H.IsTriangulated] (F : C ⥤ D) [F.CommShift ℤ]
    (e : H ⋙ F ≅ F) [NatTrans.CommShift e.hom ℤ]
    {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b δ ∈ distTriang C)
    (x : X ⟶ H.obj X) (y : Y ⟶ H.obj Y) (z : Z ⟶ H.obj Z)
    (ha : a ≫ y = x ≫ H.map a) (hb : b ≫ z = y ≫ H.map b)
    (hz : ∀ f : X⟦(1 : ℤ)⟧ ⟶ H.obj Z, f = 0) :
    (F.map δ ≫ (F.commShiftIso 1).hom.app X) ≫ (F.map x ≫ e.hom.app X)⟦(1 : ℤ)⟧' =
      (F.map z ≫ e.hom.app Z) ≫ F.map δ ≫ (F.commShiftIso 1).hom.app X := by
  let T := Triangle.mk a b δ
  obtain ⟨u,hu,hδ⟩ := complete_distinguished_triangle_morphism T _ h
    (H.map_distinguished T h) x y ha
  change Z ⟶ H.obj Z at u
  change b ≫ u = y ≫ H.map b at hu
  have h₀ : b ≫ (u - z) = 0 := by rw [Preadditive.comp_sub, hu, hb, sub_self]
  obtain ⟨w,hw⟩ := Triangle.yoneda_exact₃ _ h (u - z) h₀
  rw [hz w, comp_zero] at hw
  have : u = z := sub_eq_zero.mp hw
  subst u
  let m : T ⟶ H.mapTriangle.obj T := ⟨x,y,z,ha,hb,hδ⟩
  let n := F.mapTriangle.map m ≫ (H.mapTriangleCompIso F).inv.app T ≫
    (Functor.mapTriangleIso e).hom.app T
  have h₁ : n.hom₁ = F.map x ≫ e.hom.app X :=
    congrArg (F.map x ≫ ·) (Category.id_comp (e.hom.app X))
  have h₃ : n.hom₃ = F.map z ≫ e.hom.app Z :=
    congrArg (F.map z ≫ ·) (Category.id_comp (e.hom.app Z))
  have key := n.comm₃
  rw [h₁,h₃] at key
  exact key

end HodgeAtoms.Stack
