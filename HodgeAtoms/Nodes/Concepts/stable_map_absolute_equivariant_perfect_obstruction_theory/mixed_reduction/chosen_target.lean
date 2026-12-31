module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison_values

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_slice
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_equivariant
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_inclusion.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.package_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport_cast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_action
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_over_base

public section


open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- To linearize a map into a scheme it suffices to compute the target value
after translation on each test point, using any common base map for the points. -/
theorem schemeTargetEquivariantChosen {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] (X : StackOver S) (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (F : StackInGroupoids.Hom X.X (schemeStack Y.left))
    (ho : F.vcomp (schemeStackMap Y.hom) = X.toBase)
    (he : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
      ∃ (k : V ⟶ S) (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left ∧ ((F.app ⟨op V⟩).toFunctor.obj z.snd).down.as = y.left ∧
        (((a.smul.vcomp F).app ⟨op V⟩).toFunctor.obj z).down.as = (g • y).left) :
    let b := (schemeTargetAction T Y).choose;
      Nonempty (EquivariantDmStackMorphism X.X (schemeStack Y.left) X.toBase
        (schemeStackMap Y.hom) F a b) := by
  intro b
  have hb := (schemeTargetAction T Y).choose_spec
  let M : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
  let f : StackOver.Hom X M := Over.homMk F ho
  let p := (groupSchemeActionProductMap T.X f).left
  obtain ⟨h₁, h₂⟩ := groupSchemeActionProductMap_projections T.X f
  refine ⟨⟨ho, p, h₁, h₂, ?_⟩⟩
  apply strongTrans_eq_of_pt (P := yoneda.obj Y.left)
  intro V z
  obtain ⟨k, g, y, hg, hy, ht⟩ := he V z
  have e₁ := congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (schemeStack T.X.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₁
  have e₂ := congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (schemeStack Y.left) => ((j.app ⟨op V⟩).toFunctor.obj z).down.as) h₂
  exact ht.trans (hb V ((p.app ⟨op V⟩).toFunctor.obj z) g y (e₁.trans hg) (e₂.trans hy)).symm

end HodgeAtoms



open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport of tautological points along postcomposition suffices for
equivariance of the target map on the absolute universal curve. -/
theorem equivariantTargetOfSlicePointsChosen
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
    let b := (schemeTargetAction T Y.over).choose;
      Nonempty (EquivariantDmStackMorphism (twoFibreProductStack p q) (schemeStack Y.scheme)
        s (schemeStackMap Y.structureMap) F a b) := by
  let X : StackOver (Spec (.of ℂ)) := ⟨twoFibreProductStack p q, s⟩
  apply schemeTargetEquivariantChosen T Y.over X a F ho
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



open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The lifted pullback action makes the absolute target equivariant when
the gluing formula transports the compared slice points. -/
theorem postcompPackageTargetChosen
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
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
    (R : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p R)
    (hp : act.descendedAction.smul.vcomp R =
      (groupSchemeActionProjectionPseudofunctor T.X (stableMapDMRealization Y n β)).vcomp R)
    (K : TwoFiberProductActionPackage (M := stableMapDMRealization Y n β) (B := B) (C := C)
      p R q ψ act.descendedAction hp) :
    let M := stableMapDMRealization Y n β
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := (degreeStableMapProperty Y n β).fullsubcategory
    let U := twoFibreProductStack p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let X : StackOver S := ⟨U, π.vcomp M.toBase⟩
    ∀ (iM : P ⟶ (Over.forget S).op.toPseudofunctor.comp M.X.toSchPseudofunctor),
      IsSliceInclusion.{1, 0, 0, 1} P iM →
      F.vcomp (schemeStackMap Y.structureMap) = X.toBase →
      (∀ (W : Scheme.{0}) (k : W ⟶ S) (g : Over.mk k ⟶ T.X),
        let a := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let A : (tautologicalCurve Y n β).1.obj a → (TauCeti.Stack.twoFiberProduct p q).obj t :=
          fun x => (eAbs.app t).toFunctor.obj ((iU.app a).toFunctor.obj x)
        ∀ (x : (tautologicalCurve Y n β).1.obj a) (v : M.X.toSchPseudofunctor.obj t)
          (w : (TauCeti.Stack.twoFiberProduct p q).obj t),
          let I := (iM.app a).toFunctor
          let H := (R.app t).toFunctor
          let y := (degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst
          (∀ i : (A x).fst ≅ I.obj x.fst, ∃ j : v ≅ I.obj y, HEq (H.map j.hom) (H.map i.hom)) →
          w.fst = v → w.snd = (A x).snd →
          ∀ h : (R.app t).toFunctor.obj v = (R.app t).toFunctor.obj (A x).fst,
          HEq w.iso.hom ((ψ.hom.as.app t).toNatTrans.app v ≫ eqToHom h ≫
            (ψ.inv.as.app t).toNatTrans.app (A x).fst ≫ (A x).iso.hom) →
          Nonempty (w ≅ A ⟨(degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst, x.snd, x.iso⟩)) →
      let b := (schemeTargetAction T Y.over).choose;
        Nonempty (EquivariantDmStackMorphism U (schemeStack Y.scheme)
          X.toBase (schemeStackMap Y.structureMap) F K.action b) := by
  intro M S P U π X iM hi ho tr
  refine equivariantTargetOfSlicePointsChosen Y T hT n β p q iU eAbs F hF hSliceU he X.toBase ho
    K.action ?_
  intro W k g a A x z hg hx
  let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
  let zM := (K.projection.onProduct.app t).toFunctor.obj z
  let w := (K.action.smul.app t).toFunctor.obj z
  let v := (act.descendedAction.smul.app t).toFunctor.obj zM
  have eg : zM.fst.down.as = g.left :=
    (congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X
      (schemeStack T.X.left) => ((j.app t).toFunctor.obj z).down.as) K.projection.onProduct_fst).trans hg
  have ez : zM.snd = (A x).fst :=
    (congrArg (fun j : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X M.X =>
      (j.app t).toFunctor.obj z) K.projection.onProduct_snd).trans
        (congrArg (fun u : U.toSchPseudofunctor.obj t => u.fst) hx)
  have hgl : ∃ h : (R.app t).toFunctor.obj v = (R.app t).toFunctor.obj z.snd.fst,
      HEq w.iso.hom ((ψ.hom.as.app t).toNatTrans.app v ≫ eqToHom h ≫
        (ψ.inv.as.app t).toNatTrans.app z.snd.fst ≫ z.snd.iso.hom) := by
    obtain ⟨h, e⟩ := K.smul_iso t z
    exact ⟨h, ((CategoryTheory.comp_eqToHom_heq _ _).symm.trans
      (CategoryTheory.eqToHom_comp_heq _ _).symm).trans (heq_of_eq e)⟩
  rw [hx] at hgl
  obtain ⟨h, hgl⟩ := hgl
  refine tr W k g x v w ?_ (K.smul_fst_coord t z)
    ((K.smul_snd_coord t z).trans (congrArg (fun u : U.toSchPseudofunctor.obj t => u.snd) hx)) h hgl
  intro i
  obtain ⟨l, hl⟩ := postcompIncludedIso Y T hT n β act hi R hp W k g x.fst zM eg (eqToIso ez ≪≫ i)
  refine ⟨l, hl.trans ?_⟩
  rw [Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
  exact CategoryTheory.eqToHom_comp_heq _ _

end HodgeAtoms.Stack


open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A slice comparison gives equivariance of its realized target over the base. -/
theorem postcompDataOfSliceComparisonChosen
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
    let B := (StackOver.ofSlice B₀ hBG hBS).X
    let C' := (StackOver.ofSlice C₀ hCG hCS).X
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (iC : C₀ ⟶ abs.comp Cabs)
      (p : Mabs ⟶ Babs)
      (q : Cabs ⟶ Babs)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    let U := TauCeti.Stack.twoFiberProduct p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
    let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    let U₀abs := sliceExtension U₀.1
    ∀ (iU : U₀.1 ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∀ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
    IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU →
    (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) →
    let cell :=
      ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          (comm.hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
    cell →
    ∀ (pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (qC : StackInGroupoids.Hom C' B), HEq pM p → HEq qC q →
    ∀ (eM : U₀abs ⟶ (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1}),
      HEq eM eAbs →
    ∀ (iN : M₀ ⟶ abs.comp (stableMapDMRealization Y n β).X.toSchPseudofunctor),
      HEq iN iM → IsSliceInclusion.{1, 0, 0, 1} M₀ iN →
    ∀ F : StackInGroupoids.Hom (twoFibreProductStack pM qC) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β (B := B) (C := C') pM qC iU eM F →
      let M := stableMapDMRealization Y n β
      let U := twoFibreProductStack pM qC
      let π := TauCeti.Stack.twoFiberProduct.fst pM qC
      F.vcomp (schemeStackMap Y.structureMap) = π.vcomp M.toBase →
        ∃ (R : StackInGroupoids.Hom M.X B)
          (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) pM R)
          (hp : act.descendedAction.smul.vcomp R = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp R)
          (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C') pM R qC ψ act.descendedAction hp),
          let b := (schemeTargetAction T Y.over).choose;
          Nonempty (EquivariantDmStackMorphism U (schemeStack Y.scheme)
            (π.vcomp M.toBase) (schemeStackMap Y.structureMap) F K.action b) := by
  refine fun p₀ mp hBG hBS hCG hCS iM iB iC p q ip iq hM hB iU eAbs eπ ep' hU he hc
    pM qC hpM hqC eM hcast iN hiN hn F hF hf => ?_
  let M := stableMapDMRealization Y n β
  let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
  let C' := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
  let := degreeStableMapProperty_isClosed Y n β
  have H := postcompSlicePointTransport_cast Y T hT n β p₀ mp iM iB iC p q ip iq
    hM hB iU eAbs eπ ep' hc
  let R := stableMapExplicitAbsoluteForgetful Y n β
  have J₀ := H M.X.toSchPseudofunctor B.toSchPseudofunctor C'.toSchPseudofunctor
    (degreeForgetfulMorphism_realization Y n β).symm rfl rfl
  have J₁ := J₀ iN R hiN HEq.rfl
  have J := J₁ pM qC hpM hqC eM hcast he
  refine J.elim fun heq hψ => hψ.elim fun ψ ht => ?_
  have hp := torusAction_comp_sliceExtensionMap_forgetful_eq_proj Y T hT n β
  rw [(torusStableMapPostcompositionAction Y T hT n β).smul_is_descent,
    ← act.smul_is_descent] at hp
  let K := twoFiberProductActionPackage (M := M) (B := B) (C := C') pM R qC ψ act.descendedAction hp
  refine ⟨R, ψ, hp, K, ?_⟩
  have Z := postcompPackageTargetChosen Y T hT n β act (B := B) (C := C') pM qC iU eM F hF
  have Z₁ := Z hU heq R ψ hp K
  have Z₂ := Z₁ iN hn hf
  refine Z₂ ?_
  exact ht

end HodgeAtoms.Stack



namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Relative obstruction data on a single universal square, together with the
invariant forgetful representative, the lifted action with its gluing formula
and equivariance of the actual universal target of the obstruction data. -/
theorem stableMapRelativePOT_chosenTarget
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
      let M := stableMapDMRealization Y n β
      let U := twoFibreProductStack p q
      let π := TauCeti.Stack.twoFiberProduct.fst p q
      ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q)
          Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        @AbsoluteChartEvaluation Y n β (degreeStableMapProperty_isClosed Y n β)
          (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
          (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) B C p q D.b D.h D.F ∧
        ∃ (R : StackInGroupoids.Hom M.X B)
          (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p R)
          (hp : act.descendedAction.smul.vcomp R = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp R)
          (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p R q ψ act.descendedAction hp),
          let b := (schemeTargetAction T Y.over).choose;
          Nonempty (EquivariantDmStackMorphism U (schemeStack Y.scheme)
            (π.vcomp M.toBase) (schemeStackMap Y.structureMap) D.F K.action b))) := by
  have h := stableMapRelativePOT_onComparisonBase Y n β
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  refine h.elim fun p₀ h₁ => h₁.elim fun mp h₂ => h₂.elim fun hBG h₃ =>
    h₃.elim fun hBS h₄ => h₄.elim fun hCG h₅ => h₅.elim fun hCS h₆ =>
    h₆.elim fun iM h₇ => h₇.elim fun iB h₈ => h₈.elim fun iC h₉ =>
    h₉.elim fun p h₁₀ => h₁₀.elim fun q h₁₁ => h₁₁.elim fun bCurve h₁₂ =>
    h₁₂.elim fun ib h₁₃ => h₁₃.elim fun ip h₁₄ => h₁₄.elim fun iq hData => ?_
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1, hData.2.2.2.2.1, hData.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hc := hData.2.2.2.2.2.2.2.2.2.2
  refine hc.elim fun hUG ha => ha.elim fun hUS hb =>
    hb.2.2.2.elim fun iU hi => hi.elim fun eAbs he =>
    he.elim fun eπ hep => hep.elim fun ep' hFinal => ?_
  refine ⟨⟨hUG, hUS, hb.1, hb.2.1, hb.2.2.1,
      iU, eAbs, eπ, ep', hFinal.1, hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.1,
      hFinal.2.2.2.2.1⟩, ?_⟩
  let := degreeStableMapProperty_isClosed Y n β
  refine hFinal.2.2.2.2.2.elim fun D hD => ?_
  refine ⟨D, hD.1, ?_, ?_⟩
  · have hb : D.b = sliceToBase (prestableCurveStack n (Spec (.of ℂ))) := eq_of_heq hD.1
    rw [hb, hD.2.1]
    refine absoluteChartEvaluationOfComparison Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq
      hData.1 hData.2.1 hData.2.2.1 iU eAbs eπ ep' hFinal.2.2.2.2.1
      _ _ ?_ ?_ _ ?_ D.F hD.2.2
    · exact (fun {X₁ X₂ Y₁ : SchPseudofunctor.{0}} (hX : X₁ = X₂)
            (u : X₁ ⟶ Y₁) =>
            show HEq (Eq.rec (motive := fun X _ => X ⟶ Y₁) u hX) u from by
              cases hX; rfl) (Y₁ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor)
              (X₁ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
              (X₂ := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
              (congrArg sliceExtension rfl) p
    · exact HEq.rfl
    · with_reducible exact cast_heq _ _
  let M := stableMapDMRealization Y n β
  let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
  let C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
  refine postcompDataOfSliceComparisonChosen Y T hT n β act p₀ mp hBG hBS hCG hCS iM iB iC p q ip iq
    hData.1 hData.2.1 iU eAbs eπ ep' hFinal.2.2.1 hFinal.2.2.2.1 hFinal.2.2.2.2.1
    _ _ ?_ ?_ _ ?_ iM HEq.rfl hData.1 D.F hD.2.2 ?_
  · exact (fun {X₁ X₂ Y₁ : SchPseudofunctor.{0}} (hX : X₁ = X₂)
          (u : X₁ ⟶ Y₁) =>
          show HEq (Eq.rec (motive := fun X _ => X ⟶ Y₁) u hX) u from by
            cases hX; rfl) (Y₁ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor)
            (X₁ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (X₂ := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
            (congrArg sliceExtension rfl) p
  · exact HEq.rfl
  · with_reducible exact cast_heq _ _
  · exact stableMapUniversalTargetOverBase Y.structureMap ((n : ℤ) - 3) M
      (B := B) (C := C) _ _ _ _ _ D

end HodgeAtoms.Stack
