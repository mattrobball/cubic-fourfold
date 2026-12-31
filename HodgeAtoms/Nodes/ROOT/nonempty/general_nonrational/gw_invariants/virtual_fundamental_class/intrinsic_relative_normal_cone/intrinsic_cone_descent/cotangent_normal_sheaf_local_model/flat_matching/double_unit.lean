module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
public import Mathlib.CategoryTheory.Shift.Adjunction

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
universe u w

set_option backward.isDefEq.respectTransparency false in
theorem isIso_unit_cochainDouble {E : Type u} [Category.{w} E] [Abelian E]
    [HasDerivedCategory.{w} E] {D : Type*} [Category* D]
    {L : DerivedCategory E ⥤ D} {R : D ⥤ DerivedCategory E} (adj : L ⊣ R)
    [(L ⋙ R).CommShift ℤ] [(L ⋙ R).IsTriangulated] [NatTrans.CommShift adj.unit ℤ]
    {M G : E} (d : M ⟶ G)
    (hM : IsIso (adj.unit.app ((DerivedCategory.singleFunctor E 0).obj M)))
    (hG : IsIso (adj.unit.app ((DerivedCategory.singleFunctor E 0).obj G))) :
    IsIso (adj.unit.app (DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))) := by
  have rel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let T := Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
    (Stacks.CochainComplex.doubleInclQ d rel) (Stacks.CochainComplex.doubleProjQ d rel)
  have ht : T ∈ distTriang _ := Stacks.CochainComplex.doubleTriangleQ_distinguished d rel
  let a : (𝟭 (DerivedCategory E)).mapTriangle.obj T ⟶ (L ⋙ R).mapTriangle.obj T :=
    { hom₁ := adj.unit.app T.obj₁
      hom₂ := adj.unit.app T.obj₂
      hom₃ := adj.unit.app T.obj₃
      comm₁ := adj.unit.naturality _
      comm₂ := adj.unit.naturality _
      comm₃ := by
        let ε := (𝟭 (DerivedCategory E)).commShiftIso (1 : ℤ)
        let δ := (L ⋙ R).commShiftIso (1 : ℤ)
        exact (Category.assoc ((𝟭 (DerivedCategory E)).map T.mor₃) (ε.hom.app T.obj₁)
          ((adj.unit.app T.obj₁)⟦(1 : ℤ)⟧')).trans
          ((congrArg (((𝟭 (DerivedCategory E)).map T.mor₃) ≫ ·)
            (adj.unit.shift_app_comm (1 : ℤ) T.obj₁)).trans
            (adj.unit.naturality_assoc T.mor₃ (δ.hom.app T.obj₁))) }
  exact isIso₃_of_isIso₁₂ a ((𝟭 _).map_distinguished T ht)
    ((L ⋙ R).map_distinguished T ht) hM hG

end HodgeAtoms.Stack
