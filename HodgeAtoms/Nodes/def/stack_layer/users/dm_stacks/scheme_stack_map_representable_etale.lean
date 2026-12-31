module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

/-! # Étale morphisms of schemes give representable étale morphisms of scheme stacks -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- An étale morphism of schemes `r : Z ⟶ Y` induces a morphism of scheme stacks that is
representable by algebraic spaces with étale projections. -/
theorem schemeStackMap_representableEtale {Z Y : Scheme.{u}} (r : Z ⟶ Y) [Etale r] :
    IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap r) :=
  schemeMap_isRepresentableWith r (inferInstance : Etale r)

/-- Precomposing a representable étale morphism `b : h_Y ⟶ X` of stacks with the morphism of
scheme stacks induced by an étale morphism of schemes `r : Z ⟶ Y` gives a representable étale
morphism `h_Z ⟶ X`. -/
theorem isRepresentableWith_etale_ofPresheafHom_vcomp {Z Y : Scheme.{u}} (r : Z ⟶ Y) [Etale r]
    {X : StackInGroupoids.{u}} (b : StackInGroupoids.Hom (schemeStack Y) X)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) :
    IsRepresentableWith (HoldsViaSome @Etale) ((ofPresheafHom (yoneda.map r)).vcomp b) := by
  have hr := schemeStackMap_representableEtale r
  rw [HodgeAtoms.schemeStackMap_def] at hr
  exact compositionRepresentableEtale _ _ hr hb

end HodgeAtoms.Stack
