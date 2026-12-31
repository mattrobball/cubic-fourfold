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

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On the new square keep both the normalized base and the actual
comparison between the domain projection and the degree forgetful map. -/
theorem forgetting_new_square
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B → StackInGroupoids.Hom C B → Prop}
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
        (iM : M ⟶ A.comp (sliceExtension M)) (iB : B ⟶ A.comp (sliceExtension B))
        (p₀ : M ⟶ B),
        IsSliceInclusion.{1, 0, 0, 1} M iM →
        IsSliceInclusion.{1, 0, 0, 1} B iB →
        (liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism Y n β) →
        (iM ≫ A.whiskerLeft p ≅ p₀ ≫ iB) →
        let B' := StackOver.ofSlice B hBG hBS
        let C' := StackOver.ofSlice C hCG hCS
        let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B'.X := p
        let qC : StackInGroupoids.Hom C'.X B'.X := q
        ∀ D : @StableMapRelativePOTData Y.scheme S Y.structureMap _ ((n : ℤ) - 3)
            (stableMapDMRealization Y n β) B'.X C'.X (twoFibreProductStack pM qC) pM qC
            (TauCeti.Stack.twoFiberProduct.fst pM qC) (TauCeti.Stack.twoFiberProduct.snd pM qC)
            (twoFibreProductComm pM qC)
            (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β pM qC h F),
          D.b = B'.toBase → Q (B := B'.X) (C := C'.X) pM qC) :
    stableMapUniversalSquareWith Y n β (some Q) := by
  have h := cotangentObstructionComparisonTests Y n β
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
  exact hd.elim fun D hD =>
    ⟨⟨hUG, hUS, hb.1, hb.2.1, hb.2.2.1,
      iU, eAbs, eπ, ep', hFinal.1, hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.1,
      hFinal.2.2.2.2.1⟩,
      step hBG hBS hCG hCS p q iM iB p₀ hData.1 hData.2.1 mp ip D hD.1⟩

end HodgeAtoms.Stack
