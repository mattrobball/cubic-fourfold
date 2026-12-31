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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_factors

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Scheme charts into the two factors give a chart into the product preserving composition-stable representable properties. -/
theorem bigJFixed_chart_arrows {S : Scheme.{0}} {X Y P : StackOver S}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    {U V W : Scheme.{0}} (a : U ⟶ S) (b : V ⟶ S) (l : W ⟶ U) (r : W ⟶ V)
    (sq : IsPullback l r a b)
    (f : St (schemeStack U) ⟶ St X.X) (g : St (schemeStack V) ⟶ St Y.X)
    (hf : f.vcomp X.toBase = schemeStackMap a)
    (hg : g.vcomp Y.toBase = schemeStackMap b)
    (F : BaseHomProperty.{0})
    (comp : ∀ {A B C : SchPseudofunctor.{0}} (u : A.StrongTrans B) (v : B.StrongTrans C),
      IsRepresentableWith F u → IsRepresentableWith F v → IsRepresentableWith F (u.vcomp v))
    (u : IsRepresentableWith F f) (v : IsRepresentableWith F g) :
    ∃ m : St (schemeStack W) ⟶ St P.X, m.vcomp P.toBase = schemeStackMap (l ≫ a) ∧
      Nonempty (m ≫ x.left ≅ schemeStackMap l ≫ f) ∧
      Nonempty (m ≫ y.left ≅ schemeStackMap r ≫ g) ∧ IsRepresentableWith F m := by
  obtain ⟨m,hm,⟨e⟩,⟨h⟩⟩ := bigJFixed_chart_pair x y xy a b l r sq f g hf hg
  let A : StackOver S := ⟨schemeStack U,schemeStackMap a⟩
  let B : StackOver S := ⟨schemeStack V,schemeStackMap b⟩
  let C : StackOver S := ⟨schemeStack W,schemeStackMap (l ≫ a)⟩
  let l' : StackOver.Hom C A := Over.homMk (schemeStackMap l) (schemeStackMap_comp_eq l a).symm
  let r' : StackOver.Hom C B := Over.homMk (schemeStackMap r)
    ((schemeStackMap_comp_eq r b).symm.trans (congrArg schemeStackMap sq.w.symm))
  refine ⟨m,hm,⟨e⟩,⟨h⟩,?_⟩
  exact bigJFixed_chart_factors (U := A) (V := B) (W := C) x y xy (Over.homMk f hf) (Over.homMk g hg)
    l' r' (schemePullbackIsTwoCartesian sq) (Over.homMk m hm) e h F @comp u v

end HodgeAtoms
