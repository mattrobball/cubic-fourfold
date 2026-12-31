module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1.slice_iso"]
theorem sliceIso {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
    {F : C ⥤ D} [F.OplaxMonoidal] {A A' B : C} (e : A ≅ A')
    (hfree : IsIso (Functor.OplaxMonoidal.δ F A' B)) :
    IsIso (Functor.OplaxMonoidal.δ F A B) := by
  haveI : IsIso (Functor.OplaxMonoidal.δ F A' B) := hfree
  have hWhisker : IsIso (MonoidalCategoryStruct.tensorHom e.hom (𝟙 B)) := by
    exact MonoidalCategory.tensor_isIso e.hom (𝟙 B)
  have hFmap : IsIso (F.map e.hom) := by
    infer_instance
  have hWhiskerD : IsIso (MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B))) := by
    exact MonoidalCategory.tensor_isIso (F.map e.hom) (𝟙 (F.obj B))
  have hFWhisker : IsIso (F.map (MonoidalCategoryStruct.tensorHom e.hom (𝟙 B))) := by
    infer_instance
  have hComp : IsIso (Functor.OplaxMonoidal.δ F A B ≫
      MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B))) := by
    have hnat := Functor.OplaxMonoidal.δ_natural F e.hom (𝟙 B)
    haveI : IsIso (F.map (MonoidalCategoryStruct.tensorHom e.hom (𝟙 B))) := hFWhisker
    haveI : IsIso (Functor.OplaxMonoidal.δ F A' B) := hfree
    have hComp' : IsIso (F.map (MonoidalCategoryStruct.tensorHom e.hom (𝟙 B)) ≫
        Functor.OplaxMonoidal.δ F A' B) := by
      infer_instance
    have hnat' : Functor.OplaxMonoidal.δ F A B ≫ MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B)) =
        F.map (MonoidalCategoryStruct.tensorHom e.hom (𝟙 B)) ≫ Functor.OplaxMonoidal.δ F A' B := by
      have := hnat
      simpa [MonoidalCategoryStruct.tensorHom, Functor.map_id] using this
    rw [hnat']
    exact hComp'
  haveI : IsIso (MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B))) := hWhiskerD
  haveI : IsIso (Functor.OplaxMonoidal.δ F A B ≫ MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B))) := hComp
  exact IsIso.of_isIso_comp_right (Functor.OplaxMonoidal.δ F A B) (MonoidalCategoryStruct.tensorHom (F.map e.hom) (𝟙 (F.obj B)))

end HodgeAtoms
end
