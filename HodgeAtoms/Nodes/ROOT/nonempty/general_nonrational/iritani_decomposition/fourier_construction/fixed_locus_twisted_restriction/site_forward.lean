module
public import Mathlib.CategoryTheory.Triangulated.Adjunction

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Pass the comparison of the two arrows through a shift compatible
natural transformation which is invertible on the smooth term. -/
theorem bigJFixed_site_forward {C F : Type*} [Category* C] [Category* F]
    [HasShift C ℤ] [HasShift F ℤ] (H T : C ⥤ F)
    [H.CommShift ℤ] [T.CommShift ℤ] (θ : H ⟶ T) [NatTrans.CommShift θ ℤ]
    {K L P : C} {K' L' Q : F}
    (a : K ⟶ L) (a' : K' ⟶ L')
    (b : P ⟶ K⟦(1 : ℤ)⟧) (b' : Q ⟶ K'⟦(1 : ℤ)⟧)
    (m : T.obj P ⟶ Q) (n : T.obj L ⟶ L') (t : T.obj K ⟶ K')
    [IsIso (θ.app K)]
    (h : IsIso t ∧ T.map b ≫ (T.commShiftIso 1).hom.app K ≫ t⟦(1 : ℤ)⟧' = m ≫ b' ∧
      t ≫ a' = T.map a ≫ n) :
    IsIso (θ.app K ≫ t) ∧
    H.map b ≫ (H.commShiftIso 1).hom.app K ≫ (θ.app K ≫ t)⟦(1 : ℤ)⟧' = (θ.app P ≫ m) ≫ b' ∧
      (θ.app K ≫ t) ≫ a' = H.map a ≫ θ.app L ≫ n := by
  obtain ⟨ht,hb,ha⟩ := h
  refine ⟨by infer_instance, ?_, ?_⟩
  · rw [Functor.map_comp, NatTrans.shift_app_comm_assoc θ, θ.naturality_assoc, hb, Category.assoc]
  · rw [Category.assoc, ha, θ.naturality_assoc]

end HodgeAtoms.Stack
