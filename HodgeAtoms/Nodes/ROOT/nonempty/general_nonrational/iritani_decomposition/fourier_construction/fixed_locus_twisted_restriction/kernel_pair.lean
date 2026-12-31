module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_perfect_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_base_change_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_pairing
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

/-- Sections of a bundle on a proper nodal family have a left dual. -/
theorem bigJFixed_kernel_pair {U M : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {π : StackInGroupoids.Hom U M} (hπ : IsProperNodalFamily π)
    {V : D[U]} (hV : IsBundleComplex V) :
    ∃ G : D[M], Nonempty (ExactPairing G ((R*(π,hM,hU)).obj V)) := by
  obtain ⟨T,hT,⟨e⟩⟩ := hV
  obtain ⟨_,_,_,_,_,hflat,_,U₀,het,hsurj⟩ := hπ
  have hf : IsRepresentableWith (fun _ _ _ => True) π := by
    refine ⟨hflat.1,hflat.2.1,fun X x => ?_⟩
    obtain ⟨R,_⟩ := hflat.2.2 X x
    exact ⟨R,trivial⟩
  obtain ⟨P,⟨i⟩⟩ := directImage_single_etalePerfect_of_nodalChart hU hM U₀ het hsurj T hT 0
    (nodalCartesianDerivedComparison_isIso_single U₀.cartesian hU hM _ _ hf U₀ het hsurj T hT 0)
  let E := (etaleDerivedModuleEquivalence M hM).functor.obj P.obj.obj
  let _ := derivedSheafMonoidalClosedData Ret[M]
  let G := (ihom E).obj (𝟙_ D[M])
  let p : ExactPairing E G := etalePerfectDualPairing M hM P.obj P.property
  let q : ExactPairing G E := BraidedCategory.exactPairing_swap E G
  exact ⟨G,⟨exactPairingCongrRight ((R*(π,hM,hU)).mapIso e ≪≫ i)⟩⟩
end HodgeAtoms.Stack
