module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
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

/-- The dual evaluation on the universal family pulls to the dual
evaluation for the canonical base change of sections. -/
theorem bigJFixed_kernel_base
    {M U P Y N : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (hN : IsDeligneMumford N) {ϖ : StackInGroupoids.Hom P N}
    {g : StackInGroupoids.Hom N M} (c : Cell(P, M; l.vcomp π, ϖ.vcomp g))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (K : D[Y]) :
    let V := (dmStackDerivedPullback F hY hU).obj (complexDual K)
    let V' := (dmStackDerivedPullback G hY hP).obj (complexDual K)
    let W := (R*(π,hM,hU)).obj V
    let a := (dmDerivedPullbackCompIso π l hM hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP c
    let b := (dmDerivedPullbackCompIso F l hY hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP ε
    let d := dmDerivedPullbackCompIso g ϖ hM hN hP
    let L := dmStackDerivedPullback l hU hP
    let T := dmStackDerivedPullback ϖ hN hP
    let φ := mapBaseChange hM hU hP hY π F l hN c.symm ε (complexDual K)
    ∀ (k : (dmStackDerivedPullback F hY hU).obj K ⟶ (dmStackDerivedPullback π hM hU).obj (complexDual W)),
    k ≫ dualPullback hM hU π W = pullbackToDual hU hY F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) →
    (b.inv.app K ≫ L.map k ≫ a.hom.app (complexDual W) ≫ d.hom.app (complexDual W) ≫
      T.map (dualPullback hM hN g W)) ≫ dualPullback hN hP ϖ ((dmStackDerivedPullback g hM hN).obj W) =
      pullbackToDual hP hY G K ≫ complexDualMap (T.map φ ≫ (adj(ϖ,hN,hP)).counit.app V') := by
  intro V V' W a b d L T φ k hk
  have H := bigJFixed_kernel_pull hM hU hP hY π F l c ε K W _ k hk
  have hd : T.map (dualPullback hM hN g W) ≫ dualPullback hN hP ϖ _ =
      d.inv.app (complexDual W) ≫ dualPullback hM hP (ϖ.vcomp g) W ≫ complexDualMap (d.inv.app W) := by
    have z := bigJFixed_kernel_comp hN hP hM ϖ g (Iso.refl _) W
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app,
      Category.comp_id] at z
    exact z
  have hv : T.map φ ≫ (adj(ϖ,hN,hP)).counit.app V' =
      d.inv.app W ≫ a.inv.app W ≫ L.map ((adj(π,hM,hU)).counit.app V) ≫ b.hom.app (complexDual K) := by
    unfold φ T V'
    erw [mapBaseChange_eq, derivedAdj_map_homEquiv_comp_counit, mapEvaluation_eq]
    simp only [Iso.trans_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_symm_hom_app]
    rfl
  rw [hv, complexDualMap_comp (d.inv.app W)]
  simp only [Category.assoc, hd, Iso.hom_inv_id_app_assoc]
  dsimp only at H
  have j := congrArg (· ≫ complexDualMap (d.inv.app W)) H
  simp only [Category.assoc] at j
  exact j

end HodgeAtoms.Stack
