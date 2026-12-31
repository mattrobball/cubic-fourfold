module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_slice
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_equivariant

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport of tautological points along postcomposition suffices for
equivariance of the target map on the absolute universal curve. -/
theorem equivariantTargetOfSlicePoints
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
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
    (s : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack (Spec (.of ℂ))))
    (ho : F.vcomp (schemeStackMap Y.structureMap) = s)
    (a : DmStackGroupAction (G := T.X) (twoFibreProductStack p q) s)
    (transport : ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)) (g : Over.mk k ⟶ T.X),
      letI := degreeStableMapProperty_isClosed Y n β
      let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      let E : (tautologicalCurve Y n β).1.obj t →
          (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩ :=
        fun x => (eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app t).toFunctor.obj x)
      ∀ (x : (tautologicalCurve Y n β).1.obj t)
        (z : (groupSchemeActionProduct T.X ⟨twoFibreProductStack p q, s⟩).X.toSchPseudofunctor.obj ⟨op W⟩),
        z.fst.down.as = g.left → z.snd = E x →
        Nonempty ((a.smul.app ⟨op W⟩).toFunctor.obj z ≅
          E ⟨(degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst, x.snd, x.iso⟩)) :
    ∃ b : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap),
      Nonempty (EquivariantDmStackMorphism (twoFibreProductStack p q) (schemeStack Y.scheme)
        s (schemeStackMap Y.structureMap) F a b) := by
  let X : StackOver (Spec (.of ℂ)) := ⟨twoFibreProductStack p q, s⟩
  apply schemeTargetEquivariant T Y.over X a F ho
  intro W z
  let A := (eAbs.app ⟨op W⟩).toFunctor
  letI : A.IsEquivalence := he W
  let u := A.objPreimage z.snd
  obtain ⟨k, x, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hSliceU u
  let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
  let D := (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩
  let ex : @Iso (↥D) D.str (A.obj ((iU.app t).toFunctor.obj x)) z.snd :=
    (ULiftHom.down (C := D)).mapIso (A.mapIso ix ≪≫ A.objObjPreimageIso z.snd)
  have hval := (schemeStack_point_eq_of_iso F ex.symm).trans
    (onComparison_point_eq Y n β p q iU eAbs F hF t x)
  let := degreeStableMapProperty_isClosed Y n β
  have hk : z.fst.down.as ≫ T.X.hom = k := by
    obtain ⟨v, hv, hx⟩ := exists_universalTargetMorphism_obj Y n β (Over.mk k) x
    rw [hx, universalTargetCodomainPoint_of_ulift] at hval
    have h := congrArg (fun j : StackInGroupoids.Hom X.X (schemeStack (Spec (.of ℂ))) =>
      ((j.app ⟨op W⟩).toFunctor.obj z.snd).down.as) ho
    exact (Discrete.eq_of_hom z.iso.hom).trans
      (h.symm.trans ((congrArg (· ≫ Y.structureMap) hval).trans hv))
  let g : Over.mk k ⟶ T.X := Over.homMk z.fst.down.as hk
  obtain ⟨y, hy, ht⟩ := degreeStableMapAct_universalTarget Y T hT n β (Over.mk k) g x
  have val (v : (universalTargetCodomain Y).obj t) :
      universalTargetCodomainPoint Y v = (ULift.down v).as :=
    universalTargetCodomainPoint_of_ulift Y (T := t) (ULift.down v).as
  refine ⟨k, g, y, rfl, hval.trans ((val _).trans hy), ?_⟩
  let z' : (groupSchemeActionProduct T.X X).X.toSchPseudofunctor.obj ⟨op W⟩ :=
    ⟨z.fst, A.obj ((iU.app t).toFunctor.obj x),
      z.iso ≪≫ (s.app ⟨op W⟩).toFunctor.mapIso ex.symm⟩
  let ez : z ≅ z' := CategoricalPullback.mkIso (Iso.refl _) ex.symm Discrete.hom_eq
  obtain ⟨ey⟩ := transport W k g x z' rfl rfl
  let x' : (tautologicalCurve Y n β).1.obj t :=
    ⟨(degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst, x.snd, x.iso⟩
  exact (schemeStack_point_eq_of_iso F ((a.smul.app ⟨op W⟩).toFunctor.mapIso ez ≪≫ ey)).trans
    ((onComparison_point_eq Y n β p q iU eAbs F hF t x').trans ((val _).trans ht))

end HodgeAtoms.Stack
