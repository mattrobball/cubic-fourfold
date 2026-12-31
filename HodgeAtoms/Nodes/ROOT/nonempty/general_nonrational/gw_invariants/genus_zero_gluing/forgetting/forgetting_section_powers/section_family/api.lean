module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A morphism from the universal marked section identifies the transported
extra point with the corresponding marking of the target family. -/
theorem extraSection_eq_marking_of_hom (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (S : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op S⟩)
      (y : (universalCurveEvaluationsAndForgetting Y n β).1.1.obj ⟨op S⟩),
      (((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj ξ ⟶ y) →
      yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) =
        y.fst.obj.of.obj.curve.marking i := by
  have := degreeStableMapProperty_isClosed Y n β
  intro ξ y φ
  let x := ((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj ξ
  have h := (firstMarkSliceSectionTransport Y β n S x).2 φ
  exact h.symm.trans ((congrArg (fun l => l ≫ φ.fst.down.hom.iso.hom.hom.curve.hom)
    (universalSections_extraSection_eq_marking Y n β i S ξ)).trans
      (φ.fst.down.hom.iso.hom.hom.curve.marking_comp_hom i))

/-- When a family maps to the i-th marked section of the universal curve,
the chosen stabilization sends both the forgotten and the i-th surviving
markings to marking i. It has the prescribed geometric fibre description. -/
theorem stabilization_at_marked_section
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (S : Over (Spec (.of ℂ))) (ξ : Mn.obj ⟨op S⟩) (η : Mn1.obj ⟨op S⟩),
      (((universalSections Y n β i).app ⟨op S⟩).toFunctor.obj ξ ⟶
        (d.2.2.1.app ⟨op S⟩).toFunctor.obj η) →
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
      let r := d.2.2.2 S η
      ∃ (hbase : r ≫ G.curve.toBase = F.curve.toBase),
        r ≫ G.map = F.map ∧ F.curve.marking 0 ≫ r = G.curve.marking i ∧
        (∀ j : Fin n, F.curve.marking j.succ ≫ r = G.curve.marking j) ∧
        extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
          (F.curve.marking 0 ≫ r) (by rw [Category.assoc, hbase, F.curve.marking_comp_toBase]) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn Mn1 d
  have spec : (actualStabilizationStableRange Y n β hStable).1 d :=
    (actualStabilizationStableRange Y n β hStable).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨ρ, θe, θρ, _, _, _, _, sectionEq, _, _, _, _, _, _, _, family⟩ := spec
  intro S ξ η φ
  obtain ⟨hbase, hmap, hmarks, hdesc⟩ := family S η
  refine ⟨hbase, hmap, ?_, hmarks, hdesc⟩
  let y := (d.2.2.1.app ⟨op S⟩).toFunctor.obj η
  have h := extraSection_eq_marking_of_hom Y n β i S ξ y φ
  let l := ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve
  exact (sectionEq S η).symm.trans
    ((congrArg (fun v => v ≫ l.hom) h).trans (l.marking_comp_hom i))

end HodgeAtoms.Stack
