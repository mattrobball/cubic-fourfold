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
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- A pair of maps from schemes to the factors lifts to a map from their fibre product over the base, with both projection cells. -/
theorem bigJFixed_chart_pair {S : Scheme.{0}} {X Y P : StackOver S}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    {U V W : Scheme.{0}} (a : U ⟶ S) (b : V ⟶ S) (l : W ⟶ U) (r : W ⟶ V)
    (sq : IsPullback l r a b)
    (f : St (schemeStack U) ⟶ St X.X) (g : St (schemeStack V) ⟶ St Y.X)
    (hf : f.vcomp X.toBase = schemeStackMap a)
    (hg : g.vcomp Y.toBase = schemeStackMap b) :
    ∃ m : St (schemeStack W) ⟶ St P.X, m.vcomp P.toBase = schemeStackMap (l ≫ a) ∧
      Nonempty (m ≫ x.left ≅ schemeStackMap l ≫ f) ∧
      Nonempty (m ≫ y.left ≅ schemeStackMap r ≫ g) := by
  have hleft : ((schemeStackMap l).vcomp f).vcomp X.toBase =
      schemeStackMap (l ≫ a) := by
    rw [strongTrans_vcomp_assoc, hf, ← schemeStackMap_comp_eq]
  have hright : ((schemeStackMap r).vcomp g).vcomp Y.toBase =
      schemeStackMap (r ≫ b) := by
    rw [strongTrans_vcomp_assoc, hg, ← schemeStackMap_comp_eq]
  have hEq : ((schemeStackMap l).vcomp f).vcomp X.toBase =
      ((schemeStackMap r).vcomp g).vcomp Y.toBase := by
    rw [hleft, hright, sq.w]
  obtain ⟨m, ⟨e₁⟩, ⟨e₂⟩⟩ := isTwoCartesian_lift_over_scheme xy
    ((schemeStackMap l).vcomp f) ((schemeStackMap r).vcomp g) (eqToIso hEq)
  have hxw : x.left.vcomp X.toBase = P.toBase := x.w
  have e₁' : (m ≫ x.left) ≫ X.toBase ≅ (schemeStackMap l ≫ f) ≫ X.toBase :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁ X.toBase
  have heq : ((m.vcomp x.left).vcomp X.toBase) =
      (((schemeStackMap l).vcomp f).vcomp X.toBase) :=
    hom_schemeStack_eq_of_iso e₁'
  have hbase : m.vcomp P.toBase = schemeStackMap (l ≫ a) := by
    rw [← hxw, ← strongTrans_vcomp_assoc, heq]
    exact hleft
  exact ⟨m, hbase, ⟨e₁⟩, ⟨e₂⟩⟩

end HodgeAtoms
