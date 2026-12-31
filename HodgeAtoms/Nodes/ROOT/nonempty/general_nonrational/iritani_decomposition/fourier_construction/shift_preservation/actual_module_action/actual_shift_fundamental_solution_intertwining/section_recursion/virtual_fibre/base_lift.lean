module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.fiberwise_equiv_of_total_equiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful


import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- After base change along a scheme monomorphism the first projection is fully faithful and admits a lift of any stack map whose base coordinates factor testwise. -/
@[blueprint "HodgeAtoms.Stack.stackBaseMonoLift"]
theorem stackBaseMonoLift {B B' : Scheme.{0}}
    {A A' M : StackOver SC} (i : B' ⟶ B) [Mono i]
    (e : A.X = schemeStack B) (e' : A'.X = schemeStack B')
    (iS : StackOver.Hom A' A) (t : StackOver.Hom M A)
    (hi : HEq iS.left (schemeStackMap i)) :
    let W := StackOver.twoFibreProduct t iS
    let f : St[W.X] ⟶ St[M.X] := (StackOver.twoFibreProductFst t iS).left
    (∀ T, (f.app T).toFunctor.Full ∧ (f.app T).toFunctor.Faithful) ∧
    ∀ (N : StackOver SC) (k : StackOver.Hom N M),
      (∀ (T : Scheme.{0}) (x : St[N.X].obj ⟨op T⟩),
        (iS.left.app ⟨op T⟩).toFunctor.essImage
          ((t.left.app ⟨op T⟩).toFunctor.obj ((k.left.app ⟨op T⟩).toFunctor.obj x))) →
      ∃ h : StackOver.Hom N W, Nonempty (((show St[N.X] ⟶ St[W.X] from h.left) ≫ f) ≅
        (show St[N.X] ⟶ St[M.X] from k.left)) := by
  let ff : ∀ T, (iS.left.app T).toFunctor.FullyFaithful := by
    -- Transport the two presentations before testing the scheme points.
    rcases A with ⟨a,b⟩
    rcases A' with ⟨a',b'⟩
    change a = _ at e
    change a' = _ at e'
    subst a a'
    have hi' : iS.left = schemeStackMap i := eq_of_heq hi
    rw [hi']
    rintro ⟨T⟩
    let F := ((schemeStackMap i).app ⟨T⟩).toFunctor
    have : F.Full := by
      constructor
      intro x y g
      have eq : x = y := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B') T).injective
        apply (cancel_mono i).mp
        exact congrArg (pt (yoneda.obj B)) (eq_of_hom_schemeFibre g)
      exact ⟨eqToHom eq, Discrete.hom_eq (X := (F.obj x).down) (Y := (F.obj y).down)⟩
    have : F.Faithful := by
      constructor
      intro x y _ _ _
      exact Discrete.hom_eq (X := x.down) (Y := y.down)
    exact Functor.FullyFaithful.ofFullyFaithful F
  refine ⟨fun T => twoFiberProduct_pi1_fullyFaithful (t.left.app T).toFunctor _ (ff T), ?_⟩
  intro N k h
  obtain ⟨a,⟨ha⟩⟩ := exists_strongTrans_lift_of_fullyFaithful
    (k.left.vcomp t.left) iS.left ff (fun T => h T.as.unop)
  have hw : a.vcomp A'.toBase = N.toBase := by
    have hh : (a.vcomp iS.left).vcomp A.toBase = (k.left.vcomp t.left).vcomp A.toBase :=
      hom_schemeStack_eq_of_iso (whiskerRightIso (B := SchPseudofunctor.{0}) ha A.toBase)
    rw [← vcomp_assoc_schemeStack, ← vcomp_assoc_schemeStack, show iS.left.vcomp A.toBase = A'.toBase from Over.w iS, show t.left.vcomp A.toBase = M.toBase from Over.w t, show k.left.vcomp M.toBase = N.toBase from Over.w k] at hh
    exact hh
  obtain ⟨l,hl,_⟩ := exists_twoFibreProduct_lift t iS k (Over.homMk a hw) ⟨ha.symm⟩
  exact ⟨l,hl⟩

end HodgeAtoms.Stack
