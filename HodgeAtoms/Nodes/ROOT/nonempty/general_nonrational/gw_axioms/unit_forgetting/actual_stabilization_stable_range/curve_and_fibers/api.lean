module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- In the full stable range (`β ≠ 0 ∨ 3 ≤ n`), the chosen first-marking stabilization
supplies the coherent slice comparison, fibrewise equivalence of the universal-curve comparison
`eFirst`, an identification `θe : eFirst ≫ π ≅ liftStrongTrans qSlice` whose induced curve map
sends the universal extra section to `marking 0 ≫ rContraction`, and the familywise contraction
properties together with `extraMarkFiberDescription`. -/
theorem actualStabilizationStableRange_curve_and_fibers
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    IsCoherentSliceComparison
      (degreeForgetfulMorphism_realization Y (n + 1) β)
      (degreeForgetfulMorphism_realization Y n β) d.1 d.2.1.left ∧
    (∀ S : B, (d.2.2.1.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
    (∃ θe : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1,
      ∀ (S : B) (η : Mn1.obj ⟨op S⟩),
        let y := (d.2.2.1.app ⟨op S⟩).toFunctor.obj η
        let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θeCurve : y.fst.obj.of.obj.curve.total ⟶
            ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
          ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        secY ≫ θeCurve = η.obj.of.obj.curve.marking 0 ≫ d.2.2.2 S η) ∧
    (∀ (S : B) (η : Mn1.obj ⟨op S⟩),
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
      let r := d.2.2.2 S η
      ∃ (hbase : r ≫ G.curve.toBase = F.curve.toBase),
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r hbase
          (F.curve.marking 0 ≫ r)
          (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase])) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro B Mn1 d
  have spec : (actualStabilizationStableRange Y n β hStable).1 d :=
    (actualStabilizationStableRange Y n β hStable).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, θe, _, hCohAll, hEquiv, _, _, hSection, _, _, _, _, _, _, _, hFamily⟩ := spec
  obtain ⟨_, _, hCoh⟩ := hCohAll
  exact ⟨hCoh, hEquiv, ⟨θe, hSection⟩, hFamily⟩

end HodgeAtoms.Stack
