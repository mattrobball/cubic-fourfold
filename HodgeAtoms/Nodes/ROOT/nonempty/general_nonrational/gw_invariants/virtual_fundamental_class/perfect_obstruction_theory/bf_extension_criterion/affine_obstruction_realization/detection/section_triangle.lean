module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentConeMapInvertible

open CategoryTheory Limits Pretriangulated

namespace HodgeAtoms.Stack

universe u v w

public section

theorem affineObstruction_section_triangle
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {T S : Triangle C} (hT : T ∈ distTriang C) (hS : S ∈ distTriang C)
    (hzero : IsZero S.obj₂) (e : T.obj₃ ≅ S.obj₃)
    {K L M : C} (e₁ : K ≅ S.obj₁) (e₂ : L ≅ T.obj₁) (e₃ : M ≅ T.obj₂) :
    ∃ i : K ⟶ L, ∃ c : M ⟶ K⟦(1 : ℤ)⟧,
      Triangle.mk i (e₂.hom ≫ T.mor₁ ≫ e₃.inv) c ∈ distTriang C := by
  have : IsIso S.mor₃ := (Triangle.isZero₂_iff_isIso₃ S hS).mp hzero
  let k : K ≅ T.invRotate.obj₁ :=
    e₁ ≪≫ (shiftEquiv C (1 : ℤ)).unitIso.app S.obj₁ ≪≫
      (shiftFunctor C (-1 : ℤ)).mapIso ((asIso S.mor₃).symm ≪≫ e.symm)
  exact ⟨_, _, Stacks.NaiveCotangentConeInvertible.distTriang_mk_of_iso T.invRotate
    (inv_rot_of_distTriang T hT) k e₂ e₃⟩

end
end HodgeAtoms.Stack
