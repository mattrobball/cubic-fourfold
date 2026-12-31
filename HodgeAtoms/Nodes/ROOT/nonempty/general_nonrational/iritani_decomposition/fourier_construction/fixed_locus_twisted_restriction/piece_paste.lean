module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

/-- Use the inverse projection cell supplied by the restriction of sections
in the cotangent square of a component. -/
theorem bigJFixed_piece_paste {M B U C V D : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St M ⟶ St B} {q : St U ⟶ St C} {r : St V ⟶ St D}
    {π : St U ⟶ St M} {b : St C ⟶ St B} {i : St V ⟶ St U} {j : St D ⟶ St C}
    {t : St V ⟶ St M} {d : St D ⟶ St B}
    (e : π ≫ p ≅ q ≫ b) (a : i ≫ q ≅ r ≫ j) (f : t ≫ p ≅ r ≫ d)
    (α : t ≅ i ≫ π) (β : j ≫ b ≅ d)
    (H : whiskerRightIso α.symm p ≪≫ f =
      (α_ i π p ≪≫ whiskerLeftIso i e ≪≫ (α_ i q b).symm ≪≫
        whiskerRightIso a b ≪≫ α_ r j b) ≪≫ whiskerLeftIso r β)
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation q)
    (R : RelativeDmCotangentPresentation r) :
    let u := (dmEtaleDerivedTwoMorphism hM hV α ≪≫ dmDerivedPullbackCompIso π i hM hU hV).symm
    (dmStackDerivedPullback i hU hV).map (RelativeDmCotangentDescent hM hU hB hC p q π b e P Q).val ≫
      (RelativeDmCotangentDescent hU hV hC hD q r i j a Q R).val =
    u.hom.app (P.cotangentObject hM hB) ≫ (RelativeDmCotangentDescent hM hV hB hD p r t d f P R).val := by
  intro u
  have h := bigJFixed_kernel_paste hM hU hV hB hC hD e a f α.symm β H P Q R
  simpa only [u, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_symm_hom_app] using h

end HodgeAtoms.Stack
