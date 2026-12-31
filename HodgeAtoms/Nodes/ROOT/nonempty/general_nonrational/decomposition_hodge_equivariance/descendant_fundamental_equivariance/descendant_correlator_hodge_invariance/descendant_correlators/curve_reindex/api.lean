module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- On objects, `MarkedCurveSections.reindexFibreFunctor` reindexes the underlying marked curve
family by `σ`. -/
theorem MarkedCurveSections.reindexFibreFunctor_obj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : (markedCurveFamilies n).obj ⟨op T⟩) :
    (MarkedCurveSections.reindexFibreFunctor σ T).obj X =
      ⟨⟨X.obj.of.reindex σ⟩, X.property.reindex σ⟩ := by
  rfl

/-- On morphisms, `MarkedCurveSections.reindexFibreFunctor` acts as the identity on underlying
maps of total spaces, up to the object identification `reindexFibreFunctor_obj`. -/
theorem MarkedCurveSections.reindexFibreFunctor_map_left_hom {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) {X Y : (markedCurveFamilies n).obj ⟨op T⟩} (φ : X ⟶ Y) :
    ((MarkedCurveSections.reindexFibreFunctor σ T).map φ).hom.iso.hom.1.left.hom =
      eqToHom (congrArg (fun Z : (markedCurveFamilies n).obj ⟨op T⟩ => Z.obj.of.space.left.obj)
          (MarkedCurveSections.reindexFibreFunctor_obj σ T X)) ≫
        φ.hom.iso.hom.1.left.hom ≫
        eqToHom (congrArg (fun Z : (markedCurveFamilies n).obj ⟨op T⟩ => Z.obj.of.space.left.obj)
          (MarkedCurveSections.reindexFibreFunctor_obj σ T Y)).symm := by
  change φ.hom.iso.hom.1.left.hom = 𝟙 _ ≫ φ.hom.iso.hom.1.left.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Unfolding equation for `MarkedCurveSections.reindexFamilyFunctor`. -/
theorem MarkedCurveSections.reindexFamilyFunctor_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) :
    MarkedCurveSections.reindexFamilyFunctor σ T =
      ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩) ⋙
        MarkedCurveSections.reindexFibreFunctor σ T ⋙
        ShrinkHoms.functor ((markedCurveFamilies n).obj ⟨op T⟩) := by
  rfl

/-- Reindexing a shrunk-hom marked curve family preserves its underlying algebraic space over `T`. -/
theorem MarkedCurveSections.reindexFamilyFunctor_obj_space {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : MarkedCurveSections.Family n T) :
    (MarkedCurveSections.familyOf ((MarkedCurveSections.reindexFamilyFunctor σ T).obj X)).space =
      (MarkedCurveSections.familyOf X).space := by
  rfl

/-- On objects, the underlying family of `MarkedCurveSections.reindexCurveFunctor` is the image
under `MarkedCurveSections.reindexFamilyFunctor`. -/
theorem MarkedCurveSections.reindexCurveFunctor_obj_obj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : MarkedCurveSections.Curve n T) :
    ((MarkedCurveSections.reindexCurveFunctor σ T).obj X).obj =
      (MarkedCurveSections.reindexFamilyFunctor σ T).obj X.obj := by
  rfl

/-- On objects, `MarkedCurveSections.reindexCurveFunctor` preserves the extra section of the
underlying algebraic space. -/
theorem MarkedCurveSections.reindexCurveFunctor_obj_val_section {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : MarkedCurveSections.Curve n T) :
    ((MarkedCurveSections.reindexCurveFunctor σ T).obj X).val.section_.hom ≫
        eqToHom ((congrArg (fun Z : MarkedCurveSections.Family n T =>
            (MarkedCurveSections.familyOf Z).space.left.obj)
          (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T X)).trans
          (congrArg (fun S => S.left.obj)
            (MarkedCurveSections.reindexFamilyFunctor_obj_space σ T X.obj))) =
      X.val.section_.hom := by
  change X.val.section_.hom ≫ 𝟙 _ = X.val.section_.hom
  exact Category.comp_id _

/-- On morphisms, the underlying family morphism of `MarkedCurveSections.reindexCurveFunctor` is the
image under `MarkedCurveSections.reindexFamilyFunctor`, up to `reindexCurveFunctor_obj_obj`. -/
theorem MarkedCurveSections.reindexCurveFunctor_map_hom {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) {X Y : MarkedCurveSections.Curve n T} (φ : X ⟶ Y) :
    ((MarkedCurveSections.reindexCurveFunctor σ T).map φ).hom =
      eqToHom (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T X) ≫
        (MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom ≫
        eqToHom (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T Y).symm := by
  change (MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom =
    𝟙 _ ≫ (MarkedCurveSections.reindexFamilyFunctor σ T).map φ.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
