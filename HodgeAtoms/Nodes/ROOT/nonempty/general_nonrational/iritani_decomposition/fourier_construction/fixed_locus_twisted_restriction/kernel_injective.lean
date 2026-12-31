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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nodal_dual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_dual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kernel_compare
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

/-- Testing on the curve detects maps on the dual of any model
identified with the sections by an isomorphism. -/
theorem bigJFixed_kernel_injective
    {M U B : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    {π : StackInGroupoids.Hom U M} (hπ : IsProperNodalFamily π) (hc : hasAffineNodalSchemeCharts π)
    {p : StackInGroupoids.Hom M B} (P : RelativeDmCotangentPresentation p)
    (hB : IsAlgebraicStack B) (F : StackInGroupoids.Hom U (schemeStack Y))
    {K : D[schemeStack Y]} (hK : IsBundleComplex K) (W : D[M]) :
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    let L := dmStackDerivedPullback π hM hU
    ∀ (ψ : W ≅ (R*(π,hM,hU)).obj V)
      (k : (dmStackDerivedPullback F (SDM Y) hU).obj K ⟶ L.obj (complexDual W)),
    k ≫ dualPullback hM hU π W = pullbackToDual hU (SDM Y) F K ≫ complexDualMap
      (L.map ψ.hom ≫ (adj(π,hM,hU)).counit.app V) →
    Function.Injective (fun x : complexDual W ⟶ P.cotangentObject hM hB => k ≫ L.map x) := by
  intro V L ψ k hk x y e
  let b := pullbackToDual hU (SDM Y) F K
  let v := (adj(π,hM,hU)).counit.app V
  let E := (R*(π,hM,hU)).obj V
  have hV := mapDualPulledBundle hU F (complexDual_isBundleComplex hK)
  obtain ⟨G,⟨pair⟩⟩ := bigJFixed_kernel_pair hU hM hπ hV
  have hb : IsIso b := pullbackToDual_isIso hU (SDM Y) F hK
  have hi : IsIso (dualPullback hM hU π E) := mapDualPullbackIso hU hM hπ F (complexDual_isBundleComplex hK)
  let j := b ≫ complexDualMap v ≫ @inv _ _ _ _ (dualPullback hM hU π E) hi
  have hj : j ≫ dualPullback hM hU π E = b ≫ complexDualMap (L.map (𝟙 E) ≫ v) := by
    unfold j
    erw [Category.assoc, Category.assoc, @IsIso.inv_hom_id _ _ _ _ _ hi, Category.comp_id, L.map_id]
    erw [Category.id_comp v]
    rfl
  have hi' := bigJFixed_retract_dualPullback hM hU π (X := W) (V := E)
    ⟨ψ.hom, ψ.inv, ψ.hom_inv_id⟩ hi
  have H := bigJFixed_kernel_compare hM hU π b ψ.hom ψ.hom (𝟙 E) (Category.comp_id _) hi' k j hk hj
  have h : complexDualMap ψ.hom ≫ x = complexDualMap ψ.hom ≫ y := by
    apply @bigJFixed_piece_detect U M B π hU hM hc p P hB V _ hV b hb G pair hi
    have hz : j ≫ L.map (complexDualMap ψ.hom ≫ x) = j ≫ L.map (complexDualMap ψ.hom ≫ y) := by
      rw [L.map_comp _ x, L.map_comp _ y, ← Category.assoc j, ← Category.assoc j]
      erw [H]
      exact e
    simp only [j, Category.assoc] at hz
    exact hz
  have h' := congrArg (complexDualMap ψ.inv ≫ ·) h
  simpa only [← Category.assoc, ← complexDualMap_comp, ψ.inv_hom_id, ψ.hom_inv_id,
    complexDualMap_id, Category.id_comp] using h'

end HodgeAtoms.Stack
