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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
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

/-- Base change transports both the evaluation identity and the
differential identity of a recovered obstruction map. -/
theorem bigJFixed_kernel_realize
    {M U P Y N : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : St U ⟶ St M) (F : St U ⟶ St Y)
    (l : St P ⟶ St U) (hN : IsDeligneMumford N) {ϖ : St P ⟶ St N}
    {g : St N ⟶ St M} (c : l ≫ π ≅ ϖ ≫ g)
    {G : St P ⟶ St Y} (ε : l ≫ F ≅ G) (K : D[Y]) :
    let V := (dmStackDerivedPullback F hY hU).obj (complexDual K)
    let V' := (dmStackDerivedPullback G hY hP).obj (complexDual K)
    let W := (R*(π,hM,hU)).obj V
    let H := dmStackDerivedPullback g hM hN
    let J := dmStackDerivedPullback π hM hU
    let L := dmStackDerivedPullback l hU hP
    let T := dmStackDerivedPullback ϖ hN hP
    let a := (dmDerivedPullbackCompIso π l hM hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP c
    let u := (dmDerivedPullbackCompIso F l hY hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP ε
    let d := dmDerivedPullbackCompIso g ϖ hM hN hP
    ∀ {R : D[M]} {S : D[N]} {C : D[U]} {B : D[P]}
      (f : complexDual W ⟶ R) (x : H.obj R ⟶ S) (z : T.obj S ⟶ B)
      (m : J.obj R ⟶ C) (y : L.obj C ⟶ B)
      (δ : (dmStackDerivedPullback F hY hU).obj K ⟶ C)
      (δ' : (dmStackDerivedPullback G hY hP).obj K ⟶ B)
      (k : (dmStackDerivedPullback F hY hU).obj K ⟶ J.obj (complexDual W))
      (hχ : IsIso (dualPullback hM hN g W)),
    k ≫ dualPullback hM hU π W = pullbackToDual hU hY F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) →
    k ≫ J.map f ≫ m = δ →
    L.map m ≫ y = (a ≪≫ d).hom.app R ≫ T.map x ≫ z →
    L.map δ ≫ y = u.hom.app K ≫ δ' →
    ∃ j : (dmStackDerivedPullback G hY hP).obj K ⟶ T.obj (complexDual (H.obj W)),
      j ≫ dualPullback hN hP ϖ (H.obj W) = pullbackToDual hP hY G K ≫ complexDualMap
        (T.map (mapBaseChange hM hU hP hY π F l hN c.symm ε (complexDual K)) ≫ (adj(ϖ,hN,hP)).counit.app V') ∧
      j ≫ T.map (@inv _ _ _ _ (dualPullback hM hN g W) hχ ≫ H.map f ≫ x) ≫ z = δ' := by
  intro V V' W H J L T a u d R S C B f x z m y δ δ' k hχ hk hf hm hδ
  let j := u.inv.app K ≫ L.map k ≫ (a ≪≫ d).hom.app (complexDual W)
  refine ⟨j ≫ T.map (dualPullback hM hN g W), ?_, ?_⟩
  · have h := bigJFixed_kernel_base hM hU hP hY π F l hN c ε K k hk
    simp only [j, a, Iso.trans_hom, NatTrans.comp_app, Category.assoc] at h ⊢
    exact h
  · have h := bigJFixed_kernel_square J L (H ⋙ T) (a ≪≫ d) (u.app K) k f m δ δ' y
      (T.map x ≫ z) hf hm hδ
    apply @bigJFixed_kernel_section _ _ _ _ T _ _ _ _ _ j (H.map f ≫ x) z δ' _ hχ
    rw [T.map_comp, Category.assoc (T.map (H.map f))]
    exact h

end HodgeAtoms.Stack
