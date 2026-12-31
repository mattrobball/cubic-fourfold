module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A morphism of separated finite type complex schemes is proper if the associated
morphism of Deligne-Mumford stacks is proper. -/
theorem isProper_of_schemeOverStackMap {X Y : Over S₀} (f : X ⟶ Y)
    {hX : IsSeparatedDMFiniteType (schemeOverStack X)} {hY : IsSeparatedDMFiniteType (schemeOverStack Y)}
    (hf : IsProperMorphismDMStacks hX hY (schemeOverStackMap f)) : AlgebraicGeometry.IsProper f.left := by
  have : AlgebraicGeometry.IsSeparated Y.hom := schemeStack_isSeparated_of_isSeparatedStack Y hY.2.1
  have : CompactSpace Y.left := (quasiCompact_iff_compactSpace Y.hom).mp
    (schemeStack_quasiCompact_of_isFiniteTypeStack Y hY.2.2)
  have : QuasiSeparatedSpace Y.left := (quasiSeparated_iff_quasiSeparatedSpace Y.hom).mp inferInstance
  have : AlgebraicGeometry.IsSeparated (f.left ≫ Y.hom) := by
    rw [Over.w]; exact schemeStack_isSeparated_of_isSeparatedStack X hX.2.1
  have : QuasiCompact (f.left ≫ Y.hom) := by
    rw [Over.w]; exact schemeStack_quasiCompact_of_isFiniteTypeStack X hX.2.2
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [Over.w]; exact locallyOfFiniteType_of_schemeOverStack hX
  let U : Over Y.left := Over.mk f.left
  have : AlgebraicGeometry.IsSeparated U.hom := AlgebraicGeometry.IsSeparated.of_comp f.left Y.hom
  have : QuasiCompact U.hom := QuasiCompact.of_comp f.left Y.hom
  have : LocallyOfFiniteType U.hom := locallyOfFiniteType_of_comp f.left Y.hom
  let V : Over Y.left := Over.mk (𝟙 Y.left)
  have : IsIso V.hom := inferInstanceAs (IsIso (𝟙 Y.left))
  let Z : StackOver Y.left := ⟨schemeStack X.left, schemeStackMap f.left⟩
  have hz : IsSeparatedDMFiniteType Z := schemeStackOver_dm_ft U
  have hb : IsSeparatedDMFiniteType (baseStackL Y.left) := schemeStackOver_dm_ft V
  have hp : IsProperMorphismDMStacks hz hb (toBaseHomL Z) := by
    rw [IsProperMorphismDMStacks.iff_stackPointsMap, toBaseHomL_left]
    rw [IsProperMorphismDMStacks.iff_stackPointsMap, schemeOverStackMap_left] at hf
    exact hf
  let A : Over (AlgSpace.ofScheme.obj Y.left) := Over.mk (AlgSpace.ofScheme.map f.left)
  exact (scheme_agreement f.left).2.2.2.2.2.2.2.2.mp
    (((algebraic_space_agreement A).2.2.2.2 inferInstance inferInstance).mp
      (isProperStack_of_isProperMorphismDMStacks_toBase hz hb hp (toBaseHomL_left Z)))

end HodgeAtoms.Stack
