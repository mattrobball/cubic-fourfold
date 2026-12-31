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

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- The comparison cell on one projection of a product chart, pasted along the commuting embedding square. -/
noncomputable def bigJFixed_chart_projection {S : Scheme.{0}} {W X A D : StackOver S}
    (x : StackOver.Hom W X) (u : StackOver.Hom D A)
    (p : StackOver.Hom X A) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (C : RelativeConeEmbeddingChart p.left) {U P : Scheme.{0}}
    (i : U ⟶ P) (l : U ⟶ C.U) (r : P ⟶ C.P) (w : i ≫ r = l ≫ C.i)
    (m : St (schemeStack U) ⟶ St W.X) (n : St (schemeStack P) ⟶ St D.X)
    (s : m ≫ x.left ≅ schemeStackMap l ≫ C.toSource)
    (t : n ≫ u.left ≅ schemeStackMap r ≫ C.toTarget) :
    (schemeStackMap i ≫ n) ≫ u.left ≅ (m ≫ k.left) ≫ u.left :=
  let ii : St (schemeStack U) ⟶ St (schemeStack P) := schemeStackMap i
  let rr : St (schemeStack P) ⟶ St (schemeStack C.P) := schemeStackMap r
  let ll : St (schemeStack U) ⟶ St (schemeStack C.U) := schemeStackMap l
  let ci : St (schemeStack C.U) ⟶ St (schemeStack C.P) := schemeStackMap C.i
  let cs : St (schemeStack C.U) ⟶ St X.X := C.toSource
  let ct : St (schemeStack C.P) ⟶ St A.X := C.toTarget
  let xx : St W.X ⟶ St X.X := x.left
  let uu : St D.X ⟶ St A.X := u.left
  let pp : St X.X ⟶ St A.X := p.left
  let kk : St W.X ⟶ St D.X := k.left
  (α_ ii n uu) ≪≫ Bicategory.whiskerLeftIso ii t ≪≫
  (α_ ii rr ct).symm ≪≫
  Bicategory.whiskerRightIso (eqToIso (schemeStackMap_comp_eq i r).symm ≪≫
    eqToIso (congrArg schemeStackMap w) ≪≫ eqToIso (schemeStackMap_comp_eq l C.i)) ct ≪≫
  (α_ ll ci ct) ≪≫ Bicategory.whiskerLeftIso ll
    (Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def C.i)) ct ≪≫ C.overTarget) ≪≫
  (α_ ll cs pp).symm ≪≫ Bicategory.whiskerRightIso s.symm pp ≪≫
  (α_ m xx pp) ≪≫ Bicategory.whiskerLeftIso m e ≪≫ (α_ m kk uu).symm

end HodgeAtoms
