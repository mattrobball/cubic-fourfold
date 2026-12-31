module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_restriction_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_of_comparison

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local irreducible] sliceExtension

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Retain both projection comparisons on the old universal curve together
with their common pointwise cell, representability, flatness and the normalized evaluation lift. -/
theorem forgettingSquareRepresentable
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {Q : ∀ {B C : StackInGroupoids.{0}}
        (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
        (π : StackInGroupoids.Hom C B),
        StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))) →
        ((tautologicalCurve Y n β).1 ⟶
          (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
            (sliceExtension (tautologicalCurve Y n β).1)) →
        (sliceExtension (tautologicalCurve Y n β).1 ⟶
          (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1}) → Prop}
    (step :
      let S := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M := (degreeStableMapProperty Y n β).fullsubcategory
      let B := prestableCurveStack n S
      let C := (universalPrestableCurve.{0} n).over S
      let A := (Over.forget S).op.toPseudofunctor
      ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨T⟩))
        (hBS : B.IsStack (Scheme.fppfTopology.over S))
        (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨T⟩))
        (hCS : C.IsStack (Scheme.fppfTopology.over S))
        (p : sliceExtension M ⟶ sliceExtension B)
        (q : sliceExtension C ⟶ sliceExtension B)
        (iM : M ⟶ A.comp (sliceExtension M))
        (iB : B ⟶ A.comp (sliceExtension B)) (iC : C ⟶ A.comp (sliceExtension C))
        (bCurve : sliceExtension B ⟶ markedCurveStack n)
        (_ib : iB ≫ A.whiskerLeft bCurve ≅ 𝟙 B)
        (p₀ : M ⟶ B)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism Y n β)
        (ip : iM ≫ A.whiskerLeft p ≅ p₀ ≫ iB)
        (iq : iC ≫ A.whiskerLeft q ≅ (universalPrestableCurve.{0} n).projectionOver S ≫ iB),
        IsSliceInclusion.{1, 0, 0, 1} B iB →
        IsSliceInclusion.{1, 0, 0, 1} M iM →
        IsSliceInclusion.{1, 0, 0, 1} C iC →
        let B' := StackOver.ofSlice B hBG hBS
        let C' := StackOver.ofSlice C hCG hCS
        let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B'.X := p
        let qC : StackInGroupoids.Hom C'.X B'.X := q
        IsRepresentableWith (fun _ _ _ => True) pM →
        IsRepresentableWith (HoldsViaSome @Flat) qC →
        ∀ D : @StableMapRelativePOTData Y.scheme S Y.structureMap _ ((n : ℤ) - 3)
            (stableMapDMRealization Y n β) B'.X C'.X (twoFibreProductStack pM qC) pM qC
            (TauCeti.Stack.twoFiberProduct.fst pM qC) (TauCeti.Stack.twoFiberProduct.snd pM qC)
            (twoFibreProductComm pM qC)
            (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β pM qC h F),
          D.b = B'.toBase → D.h = C'.toBase →
          let U := (tautologicalCurve Y n β).1
          let V := TauCeti.Stack.twoFiberProduct p q
          let fst := TauCeti.Stack.twoFiberProduct.fst p q
          let snd := TauCeti.Stack.twoFiberProduct.snd p q
          let r := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
            (degreeForgetfulMorphism Y n β)
            (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
              markedCurveStackLiftToFamilies n S)
          ∀ (iU : U ⟶ A.comp (sliceExtension U)) (E : sliceExtension U ⟶ V.comp catULift.{1})
            (eπ : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).app T ≅
              ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
            (ep : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} snd)).app T ≅
              (r ≫ liftStrongTrans.{1} iC).app T),
            IsSliceInclusion.{1, 0, 1, 1} U iU →
            (∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence) →
            (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
              U.map f ◁ (eπ b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
                ((iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).naturality f).hom ≫
                  (eπ a).hom ▷ ((A.comp (sliceExtension M)).comp catULift.{1}).map f) →
            (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
              U.map f ◁ (ep b).hom ≫ ((r ≫ liftStrongTrans.{1} iC).naturality f).hom =
                ((iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} snd)).naturality f).hom ≫
                  (ep a).hom ▷ ((A.comp (sliceExtension C)).comp catULift.{1}).map f) →
            (∀ (T : Over S) (x : U.obj ⟨op T⟩),
                      let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
                      let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
                      let y : V.obj b := (E.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
                      ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (((universalPrestableCurve.{0} n).projectionOver S).app t).toFunctor.obj x.snd,
                        ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
                          (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
                        ((twoFibreProductComm p q).hom.as.app b).toNatTrans.app y ≫
                            (q.app b).toFunctor.map ((ep t).hom.toNatTrans.app x).down ≫
                            (iq.hom.as.app t).toNatTrans.app x.snd =
                          (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
                            (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom) →
            IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β pM qC iU E D.F →
            Q (B := B'.X) (C := C'.X) pM qC C'.toBase iU E) :
    stableMapUniversalSquareWith Y n β none (some Q) := by
  have h := cotangentObstructionComparisonTests Y n β
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  as_aux_lemma =>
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
  as_aux_lemma =>
  refine hc.elim fun hUG ha => ha.elim fun hUS hb =>
    hb.2.2.2.elim fun iU hi => hi.elim fun eAbs he =>
    he.elim fun eπ hep => hep.elim fun ep' hFinal => ?_
  have hp₀ := StackOver.sliceRestriction_over
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    hBG (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    hBS hData.1 hData.2.1 p₀ p ip
  have hq₀ := StackOver.sliceRestriction_over hCG hBG hCS hBS hData.2.2.1 hData.2.1
    ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) q iq
  have hd := stableMapRelativePOT_of_comparison Y n β
    (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    _ _ _ iU _
    (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase
    hp₀ hq₀ (fun hB => ⟨hB, prestableCurveStack_smooth n hBG hBS,
      fun x => prestableCurveStack_relativeDimension n ℂ hBG hBS x⟩) hFinal.2.2.2.2.2
  refine hd.elim fun D hD => ?_
  refine ⟨hUG, hUS, hb.1, hb.2.1, hb.2.2.1,
    iU, eAbs, eπ, ep', hFinal.1, hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.1,
    hFinal.2.2.2.2.1, ?_⟩
  exact step hBG hBS hCG hCS p q iM iB iC bCurve ib p₀ mp ip iq hData.2.1 hData.1 hData.2.2.1
    hData.2.2.2.2.2.2.2.1 hData.2.2.2.2.2.2.2.2.1
    D hD.1 hD.2.1 iU eAbs eπ ep' hFinal.2.2.1 hFinal.2.2.2.1 hFinal.1 hFinal.2.1 hFinal.2.2.2.2.1 hD.2.2

end HodgeAtoms.Stack
