module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.curve_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.contraction_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_twist_of_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.actual_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_lines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_of_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_tests
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The divisor of the marked bubble section twists the pulled old cotangent
line to the new cotangent line at the surviving mark. -/
@[blueprint "HodgeAtoms.Stack.forgetting_marked_cartier_twist"]
theorem forgetting_marked_cartier_twist
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
    (hs : IsProperMorphismDMStacks hM hM' s.hom)
    (_hreg : IsStackRegularClosedImmersionOfCodimension 1 s.hom.left),
    ∃ D : StackEffectiveCartierDivisor M'.X hM'.1,
    (∀ (T : Scheme.{0}) (x : M'.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hM'.1 D
      (locallyFreeSectionZeroSubstack hM'.1
          (StackEffectiveCartierDivisor.lineBundle hM'.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hM'.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : (StackOver.toOver M).left.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x)) ∧
    Nonempty (
      let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).hom
      let fromComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).inv
      let L := stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i
      let P := rationalSectionPullbackTarget q.left hM'.1 hM.1 L
      let N := fromComm.obj (StackEffectiveCartierDivisor.lineBundle hM'.1 D)
      stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
          (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) i.succ ≅
        fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing M'.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N))) := by
  intro M N q hM hN _ _ _ _
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let r := chosenStableMapMarkedCotangentPresentation Y (n+1) β hN.1
  let L := stableMapPsiPowerCotangentModule Y n β hM.1 p i
  let P := rationalSectionPullbackTarget q.left hN.1 hM.1 L
  let K := stableMapPsiPowerCotangentModule Y (n+1) β hN.1 r i.succ
  let C := SheafOfModules.restrictScalars.{1} (structureSheafComparison N.X).hom
  have hP := isInvertible_rationalSectionPullbackTarget q.left hN.1 hM.1 L
    (stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 p i)
  have hCP := isInvertible_restrictScalars_of_isIso (structureSheafComparison N.X).hom P (hM := hP)
  have hCK := isInvertible_restrictScalars_of_isIso (structureSheafComparison N.X).hom K
    (hM := stableMapPsiPowerCotangentModule_isInvertible Y (n+1) β hN.1 r i.succ)
  have diff : ∃ f : C.obj P ⟶ C.obj K, Mono f ∧
      ∀ (T : Scheme.{0}) (x : N.X.toSchPseudofunctor.obj ⟨op T⟩),
        (dmModulePullback (projectiveBundlePoint (⟨T,x⟩ : N.X.toSchPseudofunctor.CoGrothendieck))
          hN.1 (schemeStack_isDeligneMumford T)).map f = 0 ↔
          ∃ y : M.X.toSchPseudofunctor.obj ⟨op T⟩,
            Nonempty ((s.hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
    obtain ⟨ρ,θ,marks,pts⟩ := actualStabilizationStableRange_curveAndMarks Y n β hStable
    obtain ⟨R,hR⟩ := markedCotangent_contraction_lift r p ρ
    obtain ⟨⟨base⟩,⟨mark⟩⟩ :=
      forgettingSection_contraction_squares Y n β hStable p r i ρ R hR ⟨θ⟩ (marks i)
    obtain ⟨δ,hδ⟩ := (dmRelativeDifferentialOnSquare hM.1 p.hU hN.1 r.hU
      p.π r.π R q.left base).exists
    have hm := forgettingCartier_differential_mono Y n β hStable i hM hN ρ θ pts R hR δ hδ
    have hz := forgettingCartier_differential_zero Y n β hStable i hM hN ρ θ pts R hR δ hδ s
    obtain ⟨a,b⟩ := forgettingCartier_lines p r q.left i i.succ
    change C.obj P = _ at a
    change C.obj K = _ at b
    rw [a,b,stackSectionCotangentModule_eq,stackSectionCotangentModule_eq]
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p.π hM.1 p.hU).structureMap).1
    let e : (dmModulePullback q.left hM.1 hN.1).obj
        ((dmModulePullback (p.σ i) p.hU hM.1).obj Ω) ≅
        (dmModulePullback (r.σ i.succ) r.hU hN.1).obj
          ((dmModulePullback R p.hU r.hU).obj Ω) :=
      (dmModulePullbackComp q.left (p.σ i) hN.1 hM.1 p.hU).app Ω ≪≫
      (etalePullbackTwoIso p.hU hN.1 mark.symm).app Ω ≪≫
      ((dmModulePullbackComp (r.σ i.succ) R hN.1 r.hU p.hU).app Ω).symm
    let g := (dmModulePullback (r.σ i.succ) r.hU hN.1).map δ
    have he : IsIso e.hom := ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
    have hmono : Mono g := hm
    refine ⟨e.hom ≫ g, (mono_comp_iff_of_isIso e.hom g).2 hmono, ?_⟩
    intro T x
    let F := dmModulePullback (projectiveBundlePoint
      (⟨T,x⟩ : N.X.toSchPseudofunctor.CoGrothendieck)) hN.1 (schemeStack_isDeligneMumford T)
    have heF : IsIso (F.map e.hom) :=
      ⟨(F.mapIso e).inv, (F.mapIso e).hom_inv_id, (F.mapIso e).inv_hom_id⟩
    change F.map (e.hom ≫ g) = 0 ↔ _
    rw [F.map_comp e.hom g]
    exact (Preadditive.IsIso.comp_left_eq_zero (F.map e.hom) (F.map g)).trans (hz T x)
  obtain ⟨f,hf,hzero⟩ := diff
  obtain ⟨D,⟨e⟩,he⟩ := forgettingCartier_of_line_map hN.1 (C.obj P) (C.obj K) f
  exact ⟨D, fun T x => (he T x).trans (hzero T x), forgettingCartier_twist_of_dual hN.1 D P K e⟩

end HodgeAtoms.Stack
