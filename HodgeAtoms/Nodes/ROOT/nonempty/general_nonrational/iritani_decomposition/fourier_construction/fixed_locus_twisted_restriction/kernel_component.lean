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

/-- Restriction of sections intertwines the two obstruction morphisms
when the recoveries commute with the map of curves. -/
theorem bigJFixed_kernel_component {M U P B : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (π : St U ⟶ St M) (F : St U ⟶ St (schemeStack Y))
    (l : St P ⟶ St U) {ϖ : St P ⟶ St M} (c : ϖ ≅ l ≫ π)
    {G : St P ⟶ St (schemeStack Y)} (ε : l ≫ F ≅ G)
    (hπ : IsProperNodalFamily π) (hϖ : IsProperNodalFamily ϖ) (hc : hasAffineNodalSchemeCharts ϖ)
    {p : St M ⟶ St B} (R : RelativeDmCotangentPresentation p) (hB : IsAlgebraicStack B)
    {K : D[schemeStack Y]} (hK : IsBundleComplex K) {W W' : D[M]} (r : W ⟶ W') :
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    let V' := (dmStackDerivedPullback G (SDM Y) hP).obj (complexDual K)
    let J := dmStackDerivedPullback π hM hU
    let L := dmStackDerivedPullback l hU hP
    let T := dmStackDerivedPullback ϖ hM hP
    let a := (dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP).symm
    let b := (dmDerivedPullbackCompIso F l (SDM Y) hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hP ε
    let X := R.cotangentObject hM hB
    ∀ (φ : W ≅ (R*(π,hM,hU)).obj V) (ψ : W' ≅ (R*(ϖ,hM,hP)).obj V')
      (f : complexDual W ⟶ X) (g : complexDual W' ⟶ X)
      {C : D[U]} {D₁ : D[P]} (m : J.obj X ⟶ C) (n : T.obj X ⟶ D₁) (y : L.obj C ⟶ D₁)
      (δ : (dmStackDerivedPullback F (SDM Y) hU).obj K ⟶ C)
      (δ' : (dmStackDerivedPullback G (SDM Y) hP).obj K ⟶ D₁)
      (k : (dmStackDerivedPullback F (SDM Y) hU).obj K ⟶ J.obj (complexDual W))
      (j : (dmStackDerivedPullback G (SDM Y) hP).obj K ⟶ T.obj (complexDual W')),
    r ≫ ψ.hom = φ.hom ≫ mapRestriction hM hU hP (SDM Y) π F l c ε (complexDual K) →
    k ≫ dualPullback hM hU π W = pullbackToDual hU (SDM Y) F K ≫
      complexDualMap (J.map φ.hom ≫ (adj(π,hM,hU)).counit.app V) →
    j ≫ dualPullback hM hP ϖ W' = pullbackToDual hP (SDM Y) G K ≫
      complexDualMap (T.map ψ.hom ≫ (adj(ϖ,hM,hP)).counit.app V') →
    k ≫ J.map f ≫ m = δ → j ≫ T.map g ≫ n = δ' →
    L.map m ≫ y = a.hom.app X ≫ n →
    L.map δ ≫ y = b.hom.app K ≫ δ' →
    IsIso n → complexDualMap r ≫ f = g := by
  intro V V' J L T a b X φ ψ f g C D₁ m n y δ δ' k j hr hk hj hf hg hm hd hn
  have hχ := bigJFixed_retract_dualPullback hM hP ϖ (X := W)
    (V := (R*(π,hM,hU)).obj V) ⟨φ.hom, φ.inv, φ.hom_inv_id⟩
    (bigJFixed_nodal_dualPullback hM hU hP hπ F ϖ (complexDual_isBundleComplex hK))
  have ht := bigJFixed_kernel_restrict hM hU hP (SDM Y) π F l c ε K W φ.hom k hk
  have he := bigJFixed_kernel_compare hM hP ϖ (pullbackToDual hP (SDM Y) G K)
    r _ ψ.hom hr hχ _ j ht hj
  have hs := bigJFixed_kernel_square J L T a (b.app K) k f m δ δ' y n hf hm hd
  apply bigJFixed_kernel_injective hM hP hϖ hc R hB G hK W' ψ j hj
  apply (cancel_mono n).mp
  change (j ≫ T.map (complexDualMap r ≫ f)) ≫ n = (j ≫ T.map g) ≫ n
  rw [T.map_comp _ f, Category.assoc, Category.assoc (T.map _), Category.assoc j (T.map g), hg,
    ← Category.assoc j]
  erw [he]
  exact hs

end HodgeAtoms.Stack
