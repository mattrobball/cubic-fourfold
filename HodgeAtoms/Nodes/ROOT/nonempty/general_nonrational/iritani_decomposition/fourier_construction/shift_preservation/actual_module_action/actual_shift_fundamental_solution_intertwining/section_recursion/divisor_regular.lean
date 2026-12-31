module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- A smooth divisor in a smooth projective variety is a regular closed immersion of codimension one of the
associated stacks. -/
@[blueprint "HodgeAtoms.schemeStackMap_divisor_regular"]
theorem schemeStackMap_divisor_regular (Q D : SmoothProjectiveComplexVariety)
    (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1) :
    IsStackRegularClosedImmersionOfCodimension 1
      (X := schemeStack D.over.left) (Y := schemeStack Q.over.left) (schemeStackMap i.left) := by
  obtain ⟨q, hq⟩ := Smooth.exists_smoothOfRelativeDimension Q.structureMap
  obtain ⟨s, hs⟩ := Smooth.exists_smoothOfRelativeDimension D.structureMap
  obtain rfl : q = s + 1 :=
    (SmoothOfRelativeDimension.dim_eq (f := Q.structureMap) q).symm.trans
      (dim.trans (congrArg (· + 1) (SmoothOfRelativeDimension.dim_eq (f := D.structureMap) s)))
  let XQ : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack Q.over.left, schemeStackMap Q.over.hom⟩
  let XD : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack D.over.left, schemeStackMap D.over.hom⟩
  have hQs : SmoothAlgebraicStackOfDimension XQ ((s : ℤ) + 1) :=
    ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack, schemeStack_smoothOver _ Q.smooth,
      smoothSchemeStack_hasDimensionAt (d := s + 1) _ hq⟩
  have hDs : SmoothAlgebraicStackOfDimension XD (s : ℤ) :=
    ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack, schemeStack_smoothOver _ D.smooth,
      smoothSchemeStack_hasDimensionAt (d := s) _ hs⟩
  let iS : StackOver.Hom XD XQ := Over.homMk (schemeStackMap i.left) (by
    exact (schemeStackMap_comp_eq i.left Q.over.hom).symm.trans (congrArg schemeStackMap i.w))
  exact isStackRegularClosedImmersionOfCodimension_one_of_smooth (s : ℤ)
    (schemeStackOver_dm_ft Q.over) (schemeStackOver_dm_ft D.over) hQs hDs iS
    (schemeStackMap_isClosedImmersion i.left)

end HodgeAtoms
