module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_lines
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.marked_lines
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_polarization
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Either the stack of stable maps of a given class has no object over a nonempty base, or the
direct images of the polarization form a functorial system for its postcomposition action. -/
theorem degreeStableMap_empty_or_loopLines (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over Base)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] {r : ℕ}
    (e : T ≅ splitTorusOver Base (ULift.{0} (Fin r)))
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let X : FppfSliceStack Base := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    (∀ S : Over Base, Nonempty S.left → IsEmpty (X.val.obj ⟨op S⟩)) ∨
      Nonempty (LoopLines (X := X) (degreeStableMapCoherentAction Y T hT n β)) := by
  have hcl := degreeStableMapProperty_isClosed Y n β
  intro X
  obtain ⟨pres⟩ := Y.projective.nonempty_presentation
  let N := pres.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (pres.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact pres.immersion_toBase)
  have : _root_.AlgebraicGeometry.IsClosedImmersion pres.immersion := pres.isClosedImmersion
  have : _root_.AlgebraicGeometry.IsClosedImmersion j.left := inferInstanceAs
    (_root_.AlgebraicGeometry.IsClosedImmersion
      (pres.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · exact Or.inl (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} Y n β X.2.1 X.2.2
      N j hempty).1
  right
  have hdeg : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hstable : 3 ≤ 3 * d.toNat + n := by omega
  obtain ⟨hH, pol, _, _, _, hpol, _⟩ :=
    HilbertGraph.homologicalDegreeComponent_frameCase.{0} Y n β N j d.toNat hdeg hstable
  obtain ⟨lin⟩ := stableFramePolarizationLinearization Y T e
    (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H)
  have hnum := HilbertGraph.homologicalDegreeComponent_numerical.{0} Y n β N j
  exact nonempty_loopLines T Y.structureMap H (hH := hH) (hd := hstable) pol hpol lin
    (degreeStableMapProperty Y n β)
    (fun U g ξ hξ => degreeStableMapProperty_intro
      (torus_postcomp_preserves_degree Y T hT n β U g ξ (degreeStableMapProperty_degree hξ))
      ((isStableMap_postcomp_iff ξ.of.obj
        ((TargetPresheafAction.ofModObj T Y.over).act U g).hom
        ((TargetPresheafAction.ofModObj T Y.over).act_snd U g)).2
          (degreeStableMapProperty_stable hξ)))
    (fun S v hv => stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable hv))
    (fun S v hv K _ _ s => (hnum S ⟨v, hv⟩ K s).trans hdeg.symm)
    X rfl _ rfl

end HodgeAtoms
