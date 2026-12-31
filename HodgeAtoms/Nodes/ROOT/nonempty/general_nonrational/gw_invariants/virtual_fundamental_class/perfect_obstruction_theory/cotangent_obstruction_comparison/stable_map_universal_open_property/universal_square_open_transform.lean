module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.comparison
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
/-- From the universal stable-map comparison square equipped with an extra property `Q` of the
comparison, extract the same square additionally satisfying the openness property of the
stable-map fibre (`stableMapUniversalOpenProperty`) through the universal target morphism, for
every target morphism satisfying the pointwise equation on the universal curve. -/
theorem stableMapUniversalSquareWith_open
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Q : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B),
      StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))) →
      ((tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
            (tautologicalCurve Y n β).1)) →
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) → Prop)
    (hQ : stableMapUniversalSquareWith Y n β none (some Q)) :
    stableMapUniversalSquareWith Y n β none (some (fun {_B _C} p q h iU eAbs =>
      Q p q h iU eAbs ∧
        ∀ (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)),
          IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F →
          stableMapUniversalOpenProperty Y.structureMap p q h F)) := by
  classical
  rw [stableMapUniversalSquareWith_eq] at hQ ⊢
  revert hQ
  refine Exists.imp fun p₀ => Exists.imp fun mp => ?_
  refine Exists.imp fun hBG => Exists.imp fun hBS => Exists.imp fun hCG => Exists.imp fun hCS => ?_
  refine Exists.imp fun iM => Exists.imp fun iB => Exists.imp fun iC => ?_
  refine Exists.imp fun p => Exists.imp fun q => Exists.imp fun bCurve => ?_
  refine Exists.imp fun ib => Exists.imp fun ip => Exists.imp fun iq => ?_
  intro hData
  have hSliceM := hData.1
  have hSliceB := hData.2.1
  have hSliceC := hData.2.2.1
  have hRest := hData.2.2.2
  have hMaps := hRest.2.2.2
  have hFaithful := hMaps.1
  have hFamily := hMaps.2.2.2.1
  refine ⟨hSliceM, hSliceB, hSliceC, hRest.1, hRest.2.1, hRest.2.2.1,
    hFaithful, hMaps.2.1, hMaps.2.2.1, hFamily, ?_⟩
  refine Exists.imp (fun hUG => Exists.imp fun hUS => ?_) hMaps.2.2.2.2
  refine And.imp_right (And.imp_right (And.imp_right ?_))
  refine Exists.imp fun iU => Exists.imp fun eAbs => Exists.imp fun eπ => Exists.imp fun ep' => ?_
  refine And.imp_right (And.imp_right ?_)
  intro hFinal
  have hSliceU := hFinal.1
  have hAbsEquivalence := hFinal.2.1
  have hCell := hFinal.2.2.1
  refine ⟨hSliceU, hAbsEquivalence, hCell, hFinal.2.2.2, ?_⟩
  let hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  have hFullM : ∀ W' (k : W' ⟶ Spec (.of ℂ)),
      (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full := by
    intro W' k'
    rcases hSliceM with ⟨hSliceMApp, -⟩
    rw [hSliceMApp (Over.mk k')]
    exact inclFibre_full (F := (degreeStableMapProperty Y n β).fullsubcategory) W' k'
  exact @stableMapUniversalOpenProperty_of_comparison Y n β hClosed p₀ mp hBG hBS hCG hCS
    (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory) (congrArg sliceExtension rfl)
    iM iB iC p q bCurve ib ip iq hFullM hSliceC hFaithful hSliceB iU eAbs eπ ep'
    hSliceU hAbsEquivalence hCell hFamily

end HodgeAtoms.Stack
