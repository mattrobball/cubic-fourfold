module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.package_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport_cast

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization

public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A slice comparison gives equivariance of its realized target over the base. -/
theorem postcompDataOfSliceComparison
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
          (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C') pM R qC ψ act.descendedAction hp)
          (b : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)),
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
  have Z := postcompPackageTarget Y T hT n β act (B := B) (C := C') pM qC iU eM F hF
  have Z₁ := Z hU heq R ψ hp K
  have Z₂ := Z₁ iN hn hf
  refine Z₂ ?_
  exact ht

end HodgeAtoms.Stack
