module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.curve_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.contraction_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.def.stack_layer.representable_morphism_faithful

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.actual_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bijective_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.slice_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_tests
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory.Bicategory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At an unaffected marking the old curve and the pullback of the enlarged
curve admit a common open neighbourhood respecting the marked sections. -/
@[blueprint "HodgeAtoms.Stack.forgettingSection_other_open_comparison"]
theorem forgettingSection_other_open_comparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hM' : IsSeparatedDMFiniteType (stableMapDMRealization Y (n + 1) β))
    (j : Fin n) (hj : j ≠ i) :
    let M := (stableMapDMRealization Y n β).X
    let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
    let q := chosenStableMapMarkedCotangentPresentation Y (n+1) β hM'.1
    let P := twoFibreProductStack s.hom.left q.π
    let π : StackInGroupoids.Hom P M := TauCeti.Stack.twoFiberProduct.fst.{1,0} s.hom.left q.π
    let g : StackInGroupoids.Hom P q.U := TauCeti.Stack.twoFiberProduct.snd.{1,0} s.hom.left q.π
    ∃ (A : StackInGroupoids.{0}) (u : StackInGroupoids.Hom A P)
      (v : StackInGroupoids.Hom A p.U) (t : StackInGroupoids.Hom M A),
      representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor u ∧
      representableOpenImmersion p.U.toSchPseudofunctor A.toSchPseudofunctor v ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A.toSchPseudofunctor) (G := M.toSchPseudofunctor))
        (v.vcomp p.π) (u.vcomp π)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.toSchPseudofunctor) (G := p.U.toSchPseudofunctor))
        (t.vcomp v) (p.σ j)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.toSchPseudofunctor) (G := q.U.toSchPseudofunctor))
        ((t.vcomp u).vcomp g) (s.hom.left.vcomp (q.σ j.succ))) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro M p q P π g
  let N := (stableMapDMRealization Y (n+1) β).X
  let d := (actualStabilizationStableRange Y n β hStable).2.val
  obtain ⟨θe, hQ⟩ := actualStabilizationStableRange_theta_and_coherent Y n β hStable
    d.1 d.2.1 d.2.2.1 rfl rfl rfl
  obtain ⟨ρ, θ, marks, pts⟩ := actualStabilizationStableRange_curveAndMarks Y n β hStable
  obtain ⟨R, hR⟩ := markedCotangent_contraction_lift q p ρ
  obtain ⟨σSlice, ⟨hLift⟩, hsCoh⟩ := s.isLift
  let Mn := (degreeStableMapProperty Y n β).fullsubcategory
  have iso5 : liftStrongTrans.{1} σSlice ≫ liftStrongTrans.{1} d.1 ≅
      𝟙 (Mn.comp catULift.{1}) :=
    Bicategory.whiskerLeftIso (liftStrongTrans.{1} σSlice) θe.symm ≪≫
      (Bicategory.associator (liftStrongTrans.{1} σSlice) d.2.2.1
        (tautologicalCurve Y n β).2).symm ≪≫
      Bicategory.whiskerRightIso hLift (tautologicalCurve Y n β).2 ≪≫
      eqToIso (universalSections_comp_proj Y n β i)
  have squares := forgettingSection_contraction_squares Y n β hStable p q j ρ R hR ⟨θ⟩ (marks j)
  obtain ⟨ret⟩ := forgettingSection_retraction_iso Y n β hStable i s
  obtain ⟨hd⟩ := q.section_comp_proj_iso j.succ
  have faith : ∀ T : Scheme.{0}, (d.2.1.left.app ⟨op T⟩).toFunctor.Faithful :=
    fun _ => ⟨fun {_ _} {a b} => faithful_of_representable (X := N) (Y := M)
      (j := d.2.1.left) (P := IsProperHom)
      (actualStabilizationStableRange_morphism_properties Y n β hStable).1 a b⟩
  have test := forgettingSection_presentation_tests p q i s.hom.left σSlice ρ R hsCoh hR
  have openData := test (by
    intro T
    let e := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso5 ⟨op T⟩)
    refine forgettingSection_slice_tests Y n β hStable i T σSlice hLift e
      (ρ.app ⟨op T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)) (by
        intro x
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact pts T x) ?_
    intro x y hx hy
    exact bijective_of_slice_retraction (degreeForgetfulMorphism_realization Y (n+1) β)
      (degreeForgetfulMorphism_realization Y n β) d.1 d.2.1.left σSlice hQ T.left T.hom
      (faith T.left) e x.fst y.fst hx hy)
  obtain ⟨O,inv,nat,mem,tests⟩ := openData
  exact commonOpen_of_section_contraction (M := M) (N := N) (C := p.U) (D := q.U)
    s.hom.left d.2.1.left p.π q.π R (p.σ j) (q.σ j.succ) ret hd
    squares.1.some squares.2.some faith O inv nat (mem j hj)
    (fun T => (tests T).1) (fun T => (tests T).2)

end HodgeAtoms.Stack
