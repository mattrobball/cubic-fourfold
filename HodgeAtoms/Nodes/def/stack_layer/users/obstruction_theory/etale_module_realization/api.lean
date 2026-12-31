module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Grp.Ulift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale module realization is identified with the universe-lifted chart-realization
presheaf, compatibly with the objectwise module isomorphisms and restriction maps. -/
@[blueprint "HodgeAtoms.Stack.etaleModuleRealizationIdentification"]
theorem etaleModuleRealizationIdentification (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let C := InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)
    let R_presheaf := (chartRealizationStructureRingPresheaf S) ⋙
      forget₂ CommRingCat RingCat
    ∃ (eM : ∀ A : Cᵒᵖ,
        (etaleModuleRealization X Z g N hN).val.obj A ≅
          (ModuleCat.uliftFunctor.{u + 1, u} (R_presheaf.obj A)).obj
            ((chartRealization X Z g N hN).obj A))
      (eM_presheaf : (etaleModuleRealization X Z g N hN).val.presheaf ≅
        (chartRealization X Z g N hN).presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}),
      (∀ (A : Cᵒᵖ) (m : (etaleModuleRealization X Z g N hN).val.obj A),
        eM_presheaf.hom.app A m = (eM A).hom.hom m) ∧
      (∀ (A : Cᵒᵖ) (m : (etaleModuleRealization X Z g N hN).val.obj A),
        (eM A).hom.hom m = m) ∧
      (∀ {A B : Cᵒᵖ} (f : A ⟶ B) (m : (etaleModuleRealization X Z g N hN).val.obj A),
        ((eM B).hom.hom ((etaleModuleRealization X Z g N hN).val.map f m)).down =
          (chartRealization X Z g N hN).map f (((eM A).hom.hom m).down)) := by
  intro S C R_presheaf
  refine ⟨fun A => Iso.refl _, Iso.refl _, ?_⟩
  constructor
  · intro A m
    rfl
  · constructor
    · intro A m
      rfl
    · intro A B f m
      rfl

/-- Restriction in the étale module realization, over a scheme object, is the chart-realization
restriction along the underlying chart arrow. -/
@[blueprint "HodgeAtoms.Stack.etaleModuleRealization_over_map_down"]
theorem etaleModuleRealization_over_map_down (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    {W' W : Over V} (k : W' ⟶ W)
    (m : ((etaleModuleRealization X Z g N hN).over V).val.obj (Opposite.op W)) :
    (((etaleModuleRealization X Z g N hN).over V).val.map k.op m).down =
      (chartRealizationRestriction X Z g N hN (Opposite.op W.left) (Opposite.op W'.left)
        k.left.op).hom m.down := by
  rfl

end HodgeAtoms.Stack
