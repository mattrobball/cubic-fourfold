module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
/-- Two scheme points with the same image in a stack admit representatives over a common field with isomorphic images. -/
theorem coneSpecialization_fieldPair {Z : StackInGroupoids.{u}}
    {U₁ U₂ : Scheme.{u}}
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) Z)
    (a₂ : StackInGroupoids.Hom (schemeStack U₂) Z)
    {z₁ : U₁} {z₂ : U₂}
    (heq : StackPoints.ofScheme a₁ z₁ = StackPoints.ofScheme a₂ z₂) :
    ∃ (K : Type u) (_ : Field K),
      let L := Spec (.of K)
      ∃ (g₁ : L ⟶ U₁) (g₂ : L ⟶ U₂),
      (∀ l : L, g₁ l = z₁) ∧ (∀ l : L, g₂ l = z₂) ∧
      Nonempty ((a₁.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U₁)) from ⟨⟨g₁⟩⟩) ≅
        (a₂.app ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ U₂)) from ⟨⟨g₂⟩⟩)) := by
  have hEqv : Equivalence (StackPoints.Rel (X := Z)) :=
    ⟨fun z => StackPoints.rel_iff.mpr ⟨z.S, z.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
      fun {a b} h => by
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
      fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
  have hmk {W : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack W) Z) (s : W) :
      StackPoints.ofScheme f s = StackPoints.mk
      ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Z.toSchPseudofunctor.map (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((f.app (.mk (op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩ := rfl
  rw [hmk, hmk, StackPoints.mk_eq_mk] at heq
  have hRel := hEqv.eqvGen_iff.mp heq
  obtain ⟨Y, ⟨K, hK, ⟨uK⟩⟩, j₁, j₂, ⟨e₀⟩⟩ := StackPoints.rel_iff.mp hRel
  let _ := hK.toField
  let L := Spec (.of K)
  let w : L ⟶ Y := uK.inv
  let f₁ := w ≫ j₁
  let f₂ := w ≫ j₂
  have e := (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp j₁.op.toLoc w.op.toLoc)).app _ ≪≫
    (Z.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso e₀ ≪≫
    ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp j₂.op.toLoc w.op.toLoc)).app _).symm
  let g₁ : L ⟶ U₁ := f₁ ≫ U₁.fromSpecResidueField z₁
  let g₂ : L ⟶ U₂ := f₂ ≫ U₂.fromSpecResidueField z₂
  refine ⟨K, inferInstance, g₁, g₂,
    fun l => Scheme.fromSpecResidueField_apply z₁ (f₁ l),
    fun l => Scheme.fromSpecResidueField_apply z₂ (f₂ l), ⟨?_⟩⟩
  have e₁ : (a₁.app ⟨op L⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅
      (Z.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((Z.toSchPseudofunctor.map (U₁.fromSpecResidueField z₁).op.toLoc).toFunctor.obj
          ((a₁.app ⟨op U₁⟩).toFunctor.obj ⟨⟨𝟙 U₁⟩⟩)) :=
    (a₁.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g₁⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ U₁))) = ⟨⟨g₁ ≫ 𝟙 U₁⟩⟩
        simp)) ≪≫
      (Cat.Hom.toNatIso (a₁.naturality g₁.op.toLoc)).app ⟨⟨𝟙 U₁⟩⟩ ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp
        (U₁.fromSpecResidueField z₁).op.toLoc f₁.op.toLoc)).app
        ((a₁.app ⟨op U₁⟩).toFunctor.obj ⟨⟨𝟙 U₁⟩⟩)
  have e₂ : (a₂.app ⟨op L⟩).toFunctor.obj ⟨⟨g₂⟩⟩ ≅
      (Z.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
        ((Z.toSchPseudofunctor.map (U₂.fromSpecResidueField z₂).op.toLoc).toFunctor.obj
          ((a₂.app ⟨op U₂⟩).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)) :=
    (a₂.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
        change (⟨⟨g₂⟩⟩ : ULift.{u + 1} (Discrete (L ⟶ U₂))) = ⟨⟨g₂ ≫ 𝟙 U₂⟩⟩
        simp)) ≪≫
      (Cat.Hom.toNatIso (a₂.naturality g₂.op.toLoc)).app ⟨⟨𝟙 U₂⟩⟩ ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp
        (U₂.fromSpecResidueField z₂).op.toLoc f₂.op.toLoc)).app
        ((a₂.app ⟨op U₂⟩).toFunctor.obj ⟨⟨𝟙 U₂⟩⟩)
  exact e₁ ≪≫ e ≪≫ e₂.symm



end HodgeAtoms.Stack
