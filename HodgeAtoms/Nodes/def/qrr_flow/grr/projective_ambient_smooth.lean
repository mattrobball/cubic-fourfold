module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.smooth_of_lifts
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.map_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.stable_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms

open Stack

/-- The stack of genus-zero stable maps to a projective space is smooth over the complex
numbers. -/
@[blueprint "qrr_flow.grr.projective_ambient_smooth"]
theorem qrrFlowGRRProjectiveAmbient_smooth (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)))))
    (n : ℕ)
    (d : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint A.over)) :
    IsSmoothOver (stableMapDMRealization A n d) := by
  obtain ⟨a⟩ := hA
  obtain ⟨-, -, hft, -⟩ := stableMapDMRealization_properties.{0} A n d
  obtain ⟨-, U, -, hU⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp hft
  let c : A.over ≅ (standardProjectiveO1 m).1 :=
    a ≪≫ (Over.isoMk (standardProjectiveComparison m)
      ((Iso.eq_inv_comp _).mp (standardProjectiveComparison_inv_toBase m).symm)).symm
  let : (degreeStableMapProperty A n d).IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} A n).1 d).choose_spec.2.2
  rw [stableMapDMRealization_eq]
  refine isSmoothOver_ofSlice_of_smallExtension_lifts ℂ _ _ _ U hU ?_
  intro B' B φ hφ b _ x
  refine exists_stableMap_lift_of_smallExtension A n d φ hφ b ?_ x
  intro X X' f f' p _ hgen hsq μ hμ
  obtain ⟨ν, hν, hνb⟩ := exists_standardProjective_lift_of_smallExtension m φ hφ hgen hsq b
    (μ ≫ c.hom.left) (by rw [Category.assoc, Over.w c.hom]; exact hμ)
  refine ⟨ν ≫ c.inv.left, ?_, ?_⟩
  · rw [reassoc_of% hν, ← Over.comp_left, Iso.hom_inv_id]
    exact Category.comp_id μ
  · rw [Category.assoc]
    exact (congrArg (ν ≫ ·) (Over.w c.inv)).trans hνb

end HodgeAtoms
