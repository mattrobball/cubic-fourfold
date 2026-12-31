module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.marked_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api

public section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On any slice lift of the marked section the chosen contraction is a
forgotten-mark fibre contraction, and both colliding sections map to the old marking. -/
theorem section_family_contraction_spec
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (σ : Mn ⟶ Mn1) (_e : liftStrongTrans.{1} σ ≫ d.2.2.1 ≅ universalSections Y n β i)
      (S : Over (Spec (.of ℂ))) (ξ : Mn.obj ⟨op S⟩),
      let η := (σ.app ⟨op S⟩).toFunctor.obj ξ
      let F := η.obj.of.obj
      let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
      let r := d.2.2.2 S η
      ∃ hbase : r ≫ G.curve.toBase = F.curve.toBase,
        Nonempty (G ≅ ξ.obj.of.obj) ∧
        IsForgottenMarkFiberContraction F G 0 r hbase ∧
        r ≫ G.map = F.map ∧ F.curve.marking 0 ≫ r = G.curve.marking i ∧
        ∀ j : Fin n, F.curve.marking j.succ ≫ r = G.curve.marking j := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn Mn1 d σ e S ξ
  let η := (σ.app ⟨op S⟩).toFunctor.obj ξ
  obtain ⟨hbase, hmap, h0, hsucc, hdesc⟩ := stabilization_at_marked_section Y n β hStable i S ξ η
    ((e.inv.as.app ⟨op S⟩).toNatTrans.app ξ)
  refine ⟨hbase, ?_, isForgottenMarkFiberContraction_of_extra_at_marking _ _
    η.obj.of.property _ hbase i h0 hdesc, hmap, h0, hsucc⟩
  obtain ⟨θ, _⟩ := actualStabilizationStableRange_theta_and_coherent Y n β hStable
    d.1 d.2.1 d.2.2.1 rfl rfl rfl
  let u := ((θ.inv.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso
  let v := ((e.hom.as.app ⟨op S⟩).toNatTrans.app ξ).fst.down.hom.iso
  let e₀ := eqToIso (universalSections_comp_proj Y n β i)
  let w := ((e₀.hom.as.app ⟨op S⟩).toNatTrans.app ξ).down.hom.iso
  have e' := (ObjectProperty.ι _).mapIso (u ≪≫ v ≪≫ w)
  exact ⟨e'⟩

end HodgeAtoms.Stack
