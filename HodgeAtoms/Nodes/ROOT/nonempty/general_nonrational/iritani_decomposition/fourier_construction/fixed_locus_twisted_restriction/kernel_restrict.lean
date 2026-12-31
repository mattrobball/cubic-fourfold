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

/-- A dual evaluation with coefficients identified by φ restricts to the
dual evaluation for the composite of φ with the restriction of sections. -/
theorem bigJFixed_kernel_restrict
    {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (K : D[Y]) (W : D[M]) :
    let V := (dmStackDerivedPullback F hY hU).obj (complexDual K)
    let V' := (dmStackDerivedPullback G hY hP).obj (complexDual K)
    let a := (dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP).symm
    let b := (dmDerivedPullbackCompIso F l hY hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP ε
    let L := dmStackDerivedPullback l hU hP
    ∀ (φ : W ⟶ (R*(π,hM,hU)).obj V)
      (k : (dmStackDerivedPullback F hY hU).obj K ⟶ (dmStackDerivedPullback π hM hU).obj (complexDual W)),
    k ≫ dualPullback hM hU π W = pullbackToDual hU hY F K ≫ complexDualMap
      ((dmStackDerivedPullback π hM hU).map φ ≫ (adj(π,hM,hU)).counit.app V) →
    (b.inv.app K ≫ L.map k ≫ a.hom.app (complexDual W)) ≫ dualPullback hM hP ϖ W =
      pullbackToDual hP hY G K ≫ complexDualMap
        ((dmStackDerivedPullback ϖ hM hP).map (φ ≫ mapRestriction hM hU hP hY π F l c ε (complexDual K)) ≫
          (adj(ϖ,hM,hP)).counit.app V') := by
  intro V V' a b L φ k hk
  have H := bigJFixed_kernel_pull hM hU hP hY π F l c.symm ε K W _ k hk
  let a' := (dmDerivedPullbackCompIso π l hM hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP c.symm
  have he : a' = a := by
    apply Iso.ext
    ext X
    simp only [a', a, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app,
      dmEtaleDerivedTwoMorphism_symm_hom_app]
  dsimp only at H
  unfold a' at he
  rw [he] at H
  rw [Category.assoc, Category.assoc (L.map k)]
  refine H.trans ?_
  erw [(dmStackDerivedPullback ϖ hM hP).map_comp, Category.assoc ((dmStackDerivedPullback ϖ hM hP).map φ),
    mapRestriction_eq, derivedAdj_map_homEquiv_comp_counit, mapEvaluation_eq]
  erw [L.map_comp, Category.assoc (L.map _), ← Category.assoc (a.inv.app W), ← a.inv.naturality φ]
  simp only [a, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  rfl

end HodgeAtoms.Stack
