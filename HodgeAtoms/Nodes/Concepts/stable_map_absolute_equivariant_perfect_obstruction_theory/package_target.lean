module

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

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The lifted pullback action makes the absolute target equivariant when
the gluing formula transports the compared slice points. -/
theorem postcompPackageTarget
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
      ∃ b : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap),
        Nonempty (EquivariantDmStackMorphism U (schemeStack Y.scheme)
          X.toBase (schemeStackMap Y.structureMap) F K.action b) := by
  intro M S P U π X iM hi ho tr
  refine equivariantTargetOfSlicePoints Y T hT n β p q iU eAbs F hF hSliceU he X.toBase ho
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
