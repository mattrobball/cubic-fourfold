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

/-- Cancelling the final two identifications in the commutation
equation of a lift into a fibre product. -/
theorem bigJFixed_piece_cancel_cell {C : Type*} [Category C]
    {A B D E F G H : C} (d : A ≅ B) (e : B ≅ D) (c : D ≅ E) (t : F ≅ E)
    (a : A ≅ G) (b : G ≅ H) {I : C} (u : H ≅ I) (v : I ≅ F)
    (h : d.hom ≫ (e ≪≫ c ≪≫ t.symm).hom = a.hom ≫ b.hom ≫ u.hom ≫ v.hom) :
    d ≪≫ e = (a ≪≫ b ≪≫ u ≪≫ v ≪≫ t) ≪≫ c.symm := by
  apply Iso.ext
  have h' := congrArg (· ≫ t.hom ≫ c.inv) h
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id] using h'

/-- The comparison with the cotangent on the test base commutes with
restriction to a component using the projection of the specified lift. -/
theorem bigJFixed_kernel_piece {M B C D : StackInGroupoids.{0}}
    (p : St M ⟶ St B) {q : St C ⟶ St B} {r : St D ⟶ St B}
    (l : St D ⟶ St C) (c : r ≅ l ≫ q) :
    let i : St (twoFibreProductStack p r) ⟶ St (twoFibreProductStack p q) := pulledCurvePiece p l c
    let d : fst(p,r) ≅ i ≫ fst(p,q) := pulledCurvePiece_over p l c
    ∃ a : i ≫ snd(p,q) ≅ snd(p,r) ≫ l,
      whiskerRightIso (B := SchPseudofunctor.{0}) d.symm p ≪≫ twoFibreProductComm p r =
        (α_ i fst(p,q) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) i (twoFibreProductComm p q) ≪≫
          (α_ i snd(p,q) q).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫ α_ snd(p,r) l q) ≪≫
          whiskerLeftIso (B := SchPseudofunctor.{0}) snd(p,r) c.symm := by
  intro i d
  let w := twoFibreProductComm p r ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) snd(p,r) c ≪≫ (α_ snd(p,r) l q).symm
  let a := twoFibreProductLift_sndIso p q fst(p,r) (snd(p,r) ≫ l) w
  refine ⟨a,?_⟩
  exact bigJFixed_piece_cancel_cell (whiskerRightIso (B := SchPseudofunctor.{0}) d.symm p)
    (twoFibreProductComm p r) (whiskerLeftIso (B := SchPseudofunctor.{0}) snd(p,r) c)
    (α_ snd(p,r) l q) (α_ i fst(p,q) p)
    (whiskerLeftIso (B := SchPseudofunctor.{0}) i (twoFibreProductComm p q))
    (α_ i snd(p,q) q).symm (whiskerRightIso (B := SchPseudofunctor.{0}) a q)
    (twoFibreProductLift_comm p q fst(p,r) (snd(p,r) ≫ l) w)

end HodgeAtoms.Stack
