module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- To prove target invariance it suffices to transport points along the fixed
comparison with the tautological curve, preserving their universal target values. -/
theorem relabelTargetIsoOfSlicePoints
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (he : ∀ W : Scheme.{0}, (eAbs.app ⟨op W⟩).toFunctor.IsEquivalence)
    (r : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p q))
    (transport : ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)),
      let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      let E : (tautologicalCurve Y n β).1.obj t →
          (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩ :=
        fun x => (eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app t).toFunctor.obj x)
      let V := ((universalTargetMorphism Y n β).app t).toFunctor
      ∀ x, ∃ y, Nonempty ((r.app ⟨op W⟩).toFunctor.obj (E x) ≅ E y) ∧
        universalTargetCodomainPoint Y (V.obj y) = universalTargetCodomainPoint Y (V.obj x)) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack p q).toSchPseudofunctor)
      (G := (schemeStack Y.scheme).toSchPseudofunctor)) (r ≫ F) F) := by
  refine ⟨strongTransIsoSchemeStackOfObjEq ?_⟩
  intro W u
  let A := (eAbs.app ⟨op W⟩).toFunctor
  letI : A.IsEquivalence := he W
  let z := A.objPreimage u
  obtain ⟨k, x, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hSliceU z
  let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
  obtain ⟨y, ⟨ey⟩, hv⟩ := transport W k x
  let C := (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩
  let ex : @Iso (↥C) C.str (A.obj ((iU.app t).toFunctor.obj x)) u :=
    (ULiftHom.down (C := C)).mapIso (A.mapIso ix ≪≫ A.objObjPreimageIso u)
  let er := (r.app ⟨op W⟩).toFunctor.mapIso ex
  exact (schemeStack_point_eq_of_iso F (er.symm ≪≫ ey)).trans
    ((onComparison_point_eq Y n β p q iU eAbs F hF t y).trans
      (hv.trans ((onComparison_point_eq Y n β p q iU eAbs F hF t x).symm.trans
        (schemeStack_point_eq_of_iso F ex))))

end HodgeAtoms.Stack
