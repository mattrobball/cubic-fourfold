module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace HodgeAtoms

/-- The component in degree `n` of the map induced by an arrow morphism on a cochain
double complex. -/
theorem cochainDoubleFunctor_map_f0 {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) {a b : Arrow C} (s : a ⟶ b) :
    ((cochainDoubleFunctor C n).map s).f n =
      (HomologicalComplex.doubleXIso₀ a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
        s.left ≫
      (HomologicalComplex.doubleXIso₀ b.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).inv := by
  dsimp only [cochainDoubleFunctor]
  simp only [HomologicalComplex.mkHomFromDouble_f₀]

/-- The component in degree `n + 1` of the map induced by an arrow morphism on a
cochain double complex. -/
theorem cochainDoubleFunctor_map_f1 {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) {a b : Arrow C} (s : a ⟶ b) :
    ((cochainDoubleFunctor C n).map s).f (n + 1) =
      (HomologicalComplex.doubleXIso₁ a.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)).hom ≫
        s.right ≫
      (HomologicalComplex.doubleXIso₁ b.hom
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)).inv := by
  dsimp only [cochainDoubleFunctor]
  simp only [HomologicalComplex.mkHomFromDouble_f₁]

/-- The component in degree `1` of the map induced by an arrow morphism on the cochain
double complex starting in degree `0`. -/
theorem cochainDoubleFunctor_map_f1_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] {a b : Arrow C} (s : a ⟶ b) :
    ((cochainDoubleFunctor C 0).map s).f 1 =
      (HomologicalComplex.doubleXIso₁ a.hom
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by omega)).hom ≫
        s.right ≫
      (HomologicalComplex.doubleXIso₁ b.hom
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by omega)).inv := by
  simpa using cochainDoubleFunctor_map_f1 0 s

/-- The component in degree `n` of the map induced by an arrow morphism between
explicit arrow markers on a cochain double complex. -/
theorem cochainDoubleFunctor_map_f0_mk {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] (n : ℤ) {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    (s : Arrow.mk f ⟶ Arrow.mk g) :
    ((cochainDoubleFunctor C n).map s).f n =
      (HomologicalComplex.doubleXIso₀ f
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).hom ≫
        s.left ≫
      (HomologicalComplex.doubleXIso₀ g
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)).inv := by
  exact cochainDoubleFunctor_map_f0 n s

/-- The component in degree `1` of the map induced by an arrow morphism between
explicit arrow markers on the cochain double complex starting in degree `0`. -/
theorem cochainDoubleFunctor_map_f1_zero_mk {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    (s : Arrow.mk f ⟶ Arrow.mk g) :
    ((cochainDoubleFunctor C 0).map s).f 1 =
      (HomologicalComplex.doubleXIso₁ f
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by omega)).hom ≫
        s.right ≫
      (HomologicalComplex.doubleXIso₁ g
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by omega)).inv := by
  exact cochainDoubleFunctor_map_f1_zero s

end HodgeAtoms
