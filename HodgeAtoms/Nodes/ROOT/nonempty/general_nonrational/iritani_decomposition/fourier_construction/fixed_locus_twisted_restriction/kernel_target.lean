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

/-- The differential of a map to a scheme pulls back through a square of
curves with the specified comparison of the two maps to the target. -/
theorem bigJFixed_kernel_target {Y S : Scheme.{0}} {y : Y ⟶ S}
    {U C V D : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {q : St U ⟶ St C} {r : St V ⟶ St D}
    {F : St U ⟶ St (schemeStack Y)} {b : St C ⟶ St (schemeStack S)}
    {i : St V ⟶ St U} {j : St D ⟶ St C}
    {t : St V ⟶ St (schemeStack Y)} {d : St D ⟶ St (schemeStack S)}
    (e : F ≫ schemeStackMap y ≅ q ≫ b) (a : i ≫ q ≅ r ≫ j) (f : t ≫ schemeStackMap y ≅ r ≫ d)
    (α : i ≫ F ≅ t) (β : j ≫ b ≅ d)
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) (Q : RelativeDmCotangentPresentation q)
    (R : RelativeDmCotangentPresentation r)
    {K : D[schemeStack Y]} (φ : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack) :
    let u := (dmDerivedPullbackCompIso F i (SDM Y) hU hV).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hV α
    (dmStackDerivedPullback i hU hV).map ((dmStackDerivedPullback F (SDM Y) hU).map φ.hom ≫
      (RelativeDmCotangentDescent (SDM Y) hU (SDM S).isAlgebraicStack hC (schemeStackMap y) q F b e A Q).val) ≫
      (RelativeDmCotangentDescent hU hV hC hD q r i j a Q R).val =
    u.hom.app K ≫ (dmStackDerivedPullback t (SDM Y) hV).map φ.hom ≫
      (RelativeDmCotangentDescent (SDM Y) hV (SDM S).isAlgebraicStack hD (schemeStackMap y) r t d f A R).val := by
  intro u
  have H := bigJFixed_kernel_paste (M := schemeStack Y) (B := schemeStack S)
    (SDM Y) hU hV (SDM S).isAlgebraicStack hC hD e a f α β (iso_to_schemeStack_eq _ _) A Q R
  dsimp only at H
  erw [(dmStackDerivedPullback i hU hV).map_comp, Category.assoc, H]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (u.hom.naturality φ.hom)).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
