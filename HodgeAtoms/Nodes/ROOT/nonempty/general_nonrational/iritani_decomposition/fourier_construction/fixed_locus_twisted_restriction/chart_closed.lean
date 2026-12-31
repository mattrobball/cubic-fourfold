module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_tower
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- A pair of closed immersions induces a closed immersion of products over a common scheme. -/
theorem bigJFixed_chart_closed {U V P Q S : Scheme.{0}} (i : U ⟶ P) (j : V ⟶ Q)
    (hi : IsClosedImmersion i) (hj : IsClosedImmersion j) (a : P ⟶ S) (b : Q ⟶ S) :
    ∃ l : pullback (i ≫ a) (j ≫ b) ⟶ pullback a b, IsClosedImmersion l ∧
      l ≫ pullback.fst a b = pullback.fst _ _ ≫ i ∧
      l ≫ pullback.snd a b = pullback.snd _ _ ≫ j := by
  haveI : IsClosedImmersion i := hi
  haveI : IsClosedImmersion j := hj
  have h1 : IsClosedImmersion
      (Stacks.CategoryTheory.Limits.pullback.mapFst i a (j ≫ b)) :=
    MorphismProperty.of_isPullback
      (Stacks.CategoryTheory.Limits.pullback.isPullback_mapFst i a (j ≫ b)) hi
  haveI : IsClosedImmersion
      (Stacks.CategoryTheory.Limits.pullback.mapFst i a (j ≫ b)) := h1
  have h2 : IsClosedImmersion
      (pullback.mapSnd a b (j ≫ b) j rfl) :=
    AlgebraicGeometry.isClosedImmersion_pullback_mapSnd j b a
  haveI : IsClosedImmersion (pullback.mapSnd a b (j ≫ b) j rfl) := h2
  refine ⟨Stacks.CategoryTheory.Limits.pullback.mapFst i a (j ≫ b) ≫
    pullback.mapSnd a b (j ≫ b) j rfl, inferInstance, ?_, ?_⟩
  · simp [Category.assoc, Stacks.CategoryTheory.Limits.pullback.mapFst_fst,
      CategoryTheory.Limits.pullback.mapSnd_fst]
  · simp [Category.assoc, Stacks.CategoryTheory.Limits.pullback.mapFst_snd,
      CategoryTheory.Limits.pullback.mapSnd_snd]

end HodgeAtoms
