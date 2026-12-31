module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.double_projection
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mapped_projection
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The canonical projection of a two-term complex with zero second term
is normalized by the identity on its first term. -/
theorem markedZeroProjection {M P : C} (d : M ⟶ P) (hp : IsZero P) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    (markedDoubleProjection d hp).choose.hom.f (-1) =
      (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv := by
  intro h
  let u := (doubleXIso₀ d h).hom
  have hu : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → (double d h).d i (-1) ≫ u = 0 := by
    intro i hi
    change i + 1 = -1 at hi
    exact (isZero_double_X d h i (by omega) (by omega)).eq_of_src _ _
  have he := (markedDoubleProjection d hp).choose_spec (𝟙 (Arrow.mk d)) rfl
    (mkHomToSingle u hu) (mkHomToSingle_f u hu)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at he
  rw [he]
  exact mkHomToSingle_f u hu

set_option backward.isDefEq.respectTransparency false in
/-- For a chain map on the zero-ambient complexes, projecting commutes
with the comparison for single complexes and the given first component. -/
theorem markedCounitProjection (F : C ⥤ D) [F.Additive] {M P : C} {N Q : D}
    (d : M ⟶ P) (g : N ⟶ Q) (hp : IsZero P) (hq : IsZero Q) (e : F.obj M ⟶ N)
    (q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ⟶
          (cochainDoubleFunctor D (-1)).obj (Arrow.mk g)) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    q.f (-1) ≫ (doubleXIso₀ g h).hom = F.map (doubleXIso₀ d h).hom ≫ e →
    q ≫ (markedDoubleProjection g hq).choose.hom =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (markedDoubleProjection d hp).choose.hom ≫
        (singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).hom.app M ≫
          (single D (ComplexShape.up ℤ) (-1)).map e := by
  intro h he
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = -1
  · subst n
    rw [comp_f, comp_f, comp_f, single_map_f_self, singleMapHomologicalComplex_hom_app_self,
      Functor.mapHomologicalComplex_map_f, markedZeroProjection g hq, markedZeroProjection d hp,
      ← Category.assoc, he, F.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv, Iso.inv_hom_id, F.map_id, Category.id_comp]
  exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) N n hn).eq_of_tgt _ _

end HodgeAtoms.Stack
