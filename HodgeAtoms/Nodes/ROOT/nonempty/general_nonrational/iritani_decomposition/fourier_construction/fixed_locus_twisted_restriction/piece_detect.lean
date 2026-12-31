module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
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

/-- A dual section morphism into the relative cotangent complex is determined
by its value on the dual counit on the nodal curve. -/
theorem bigJFixed_piece_detect
    {U M B : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hc : hasAffineNodalSchemeCharts π)
    {p : StackInGroupoids.Hom M B} (P : RelativeDmCotangentPresentation p)
    (hB : IsAlgebraicStack B) {V A : D[U]} (hV : IsBundleComplex V)
    (b : A ⟶ complexDual V) [hb : IsIso b]
    (G : D[M]) [hg : ExactPairing G ((R*(π,hM,hU)).obj V)]
    [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))] :
    Function.Injective (fun x : complexDual ((R*(π,hM,hU)).obj V) ⟶ P.cotangentObject hM hB =>
      b ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
        @inv _ _ _ _ (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) hχ ≫
        (dmStackDerivedPullback π hM hU).map x) := by
  let clM := derivedSheafMonoidalClosedData (Ret[M])
  let clU := derivedSheafMonoidalClosedData (Ret[U])
  let L := dmStackDerivedPullback π hM hU
  let R := R*(π,hM,hU)
  let br : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
  obtain ⟨D₀,⟨pair⟩⟩ := mapDualBundlePair hV
  have hp := mapDualProjection π hU hM hc P hB hV
  rw [(canonicalProjectionMorphism (Ret[M]) (Ret[U])
    (inducedEtaleRingedToposMorphism π hM hU)).2.1] at hp
  simp only [tensorHom_id] at hp
  have he : dualPullback hM hU π (R.obj V) = monoidalInternalDualComparison L (R.obj V) := by
    rw [dualPullback_eq, monoidalInternalDualComparison_eq]
  have hi : IsIso (monoidalInternalDualComparison L (R.obj V)) := he ▸ hχ
  have h := @traceKernel_bijective D[M] D[U] _ _ _ _ _ _ clM clU L br R
    (adj(π,hM,hU)) (R.obj V) (P.cotangentObject hM hB) (complexDual (R.obj V))
    V A D₀ pair G hg ((adj(π,hM,hU)).counit.app V) b hb (𝟙 _) (by infer_instance) hi hp
  have hv : @inv _ _ _ _ (dualPullback hM hU π (R.obj V)) hχ =
      inv (monoidalInternalDualComparison L (R.obj V)) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [he, IsIso.hom_inv_id]
  intro x y e
  apply h.1
  dsimp only at e ⊢
  erw [hv, complexDualMap_eq] at e
  simp only [IsIso.inv_id, Category.assoc]
  erw [L.map_id, Category.id_comp, Category.id_comp]
  exact e


end HodgeAtoms.Stack
