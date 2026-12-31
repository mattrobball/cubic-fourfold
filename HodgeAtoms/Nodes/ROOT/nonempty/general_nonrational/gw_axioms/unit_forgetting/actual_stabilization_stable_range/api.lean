module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- Evaluation at a surviving marking is preserved by the chosen first-marking
stabilization on families. -/
@[blueprint "HodgeAtoms.Stack.firstMarkingStabilization_evaluationOver"]
theorem firstMarkingStabilization_evaluationOver
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let qSlice := (actualStabilizationStableRange Y n β hStable).2.val.1
    ∀ (S : Over (Spec (.of ℂ))) (η : Mn1.obj ⟨op S⟩) (i : Fin n),
      degreeEvaluationOver Y (n + 1) β S i.succ η =
        degreeEvaluationOver Y n β S i ((qSlice.app ⟨op S⟩).toFunctor.obj η) := by
  intro Mn1 qSlice S η i
  classical
  dsimp only [qSlice]
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec ⊢
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, _, _, fullSpec⟩ := spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, family⟩ := fullSpec
  obtain ⟨_, map_eq, marking_eq, _⟩ := family S η
  let ξ := (d.1.app ⟨op S⟩).toFunctor.obj η
  let F := η.obj.of.obj
  let G := ξ.obj.of.obj
  let r := d.2.2.2 S η
  have hMap : r ≫ G.map = F.map := map_eq
  have hMarking : F.curve.marking i.succ ≫ r = G.curve.marking i := marking_eq i
  apply Over.OverMorphism.ext
  let t₁ := ((universalSections Y (n + 1) β i.succ).app ⟨op S⟩).toFunctor.obj η
  let t₂ := ((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj ξ
  change
    yoneda.preimage (t₁.snd.val.section_.hom ≫ t₁.iso.inv.hom.iso.hom.1.left.hom) ≫
        t₁.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
      yoneda.preimage (t₂.snd.val.section_.hom ≫ t₂.iso.inv.hom.iso.hom.1.left.hom) ≫
        t₂.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
  have h₁ : yoneda.preimage (t₁.snd.val.section_.hom ≫ t₁.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₁.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
      F.curve.marking i.succ ≫ F.map ≫ pullback.fst Y.structureMap S.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst Y.structureMap S.hom)
        (universalSections_eval_section Y (n + 1) β i.succ S η)).trans (Category.assoc _ _ _))
  have h₂ : yoneda.preimage (t₂.snd.val.section_.hom ≫ t₂.iso.inv.hom.iso.hom.1.left.hom) ≫
      t₂.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom =
      G.curve.marking i ≫ G.map ≫ pullback.fst Y.structureMap S.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst Y.structureMap S.hom)
        (universalSections_eval_section Y n β i S ξ)).trans (Category.assoc _ _ _))
  rw [h₁, h₂, ← hMap, Category.assoc r, ← Category.assoc (F.curve.marking i.succ), hMarking]

/-- The chosen realization of first-marking stabilization agrees on each test scheme
with the map on stable-map families. -/
@[blueprint "HodgeAtoms.Stack.firstMarkingStabilization_sliceAppIso"]
theorem firstMarkingStabilization_sliceAppIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (R : Scheme.{0}) (s : R ⟶ Spec (.of ℂ)),
      Nonempty (inclFibre (F := Mn1) R s ⋙ (d.2.1.left.app ⟨op R⟩).toFunctor ≅
        (d.1.app ⟨op (Over.mk s)⟩).toFunctor ⋙ inclFibre (F := Mn) R s) := by
  intro Mn Mn1 chosen R s
  dsimp only [chosen]
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec ⊢
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, _, _, fullSpec⟩ := spec
  obtain ⟨⟨_, ⟨_, hCoh⟩⟩, _⟩ := fullSpec
  obtain ⟨qCoh, _⟩ := hCoh
  exact ⟨qCoh R s⟩

/-- The stack morphism selected by stable-range stabilization is proper, flat and
of pure relative dimension one. -/
theorem actualStabilizationStableRange_morphism_properties
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    IsProperStack q.left ∧ IsFlatMorphismDMStacks q.left ∧
      IsPureRelativeDimensionDMStacks q.left 1 := by
  let projected := actualStabilizationStableRange Y n β hStable
  have hCertified := Eq.mp
    (congrFun (actualStabilizationStableRange_spec Y n β hStable) projected.2.val)
    projected.2.property
  unfold actualStabilizationStableRangeSpec project7Spec at hCertified
  obtain ⟨_, _, _, hSpec⟩ := hCertified
  obtain ⟨_, _, _, _, _, _, _, hMaps⟩ := hSpec
  exact ⟨hMaps.1, hMaps.2.2.1, hMaps.2.2.2.2.1⟩

/-- The comparison morphism from `M_{0,n+1}(Y, β)` to the universal curve over `M_{0,n}(Y, β)`
selected by stable-range stabilization is an equivalence on every fibre over a complex scheme. -/
theorem actualStabilizationStableRange_eFirst_isEquivalence
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let eFirst := (actualStabilizationStableRange Y n β hStable).2.val.2.2.1
    ∀ (S : Over (Spec (.of ℂ))), (eFirst.app ⟨op S⟩).toFunctor.IsEquivalence := by
  intro eFirst S
  dsimp only [eFirst]
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec ⊢
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, _, _, fullSpec⟩ := spec
  obtain ⟨_, hEquiv, _⟩ := fullSpec
  exact hEquiv S

end HodgeAtoms.Stack
