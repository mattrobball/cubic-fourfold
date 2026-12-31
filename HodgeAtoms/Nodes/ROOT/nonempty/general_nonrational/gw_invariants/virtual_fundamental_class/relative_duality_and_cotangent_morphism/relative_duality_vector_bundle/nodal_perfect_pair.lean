module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.chart_direct_image_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.dual_single_shift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single_deg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.native_etale_pushforward_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization
import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2.api
import StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleComparisonSurjective
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatPushforwardPerfect
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

/-- The direct image of a bundle in any single degree is étale-locally perfect
if its derived comparison is invertible on a surjective étale nodal chart. -/
theorem directImage_single_etalePerfect_of_nodalChart
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) (n : ℤ)
    (hbc : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((DerivedCategory.singleFunctor (Mod[X]) n).obj V))) :
    ∃ P' : Perfect[S], Nonempty ((R(E[f,hS,hX])).obj
      ((DerivedCategory.singleFunctor (Mod[X]) n).obj V) ≅
        (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj) := by
  have := U.baseCompact
  have := U.baseQuasiSeparated
  have := U.prestable
  have : CompactSpace U.curve :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace U.family
  have : QuasiSeparatedSpace U.curve :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
  obtain ⟨N, hN, ⟨a⟩⟩ := etaleBundle_pullback_native_exists_deg hX V hV U.toCurve n
  have hcmp := nativeEtaleDerivedPushforwardComparison_isIso_singleFunctor U.family N hN n
  have hFLF : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := U.curve.ringCatSheaf) N :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk
      ((SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (R := U.curve.sheaf) (M := N)).mp hN)
  have hp := Stacks.Perfect.BoundedLocallyFreeComplexes.isPerfect_singleFunctor_shift
    U.curve N hFLF n
  refine etalePerfect_of_schemeCoverRealization hS U.toBase het hsurj _
    ((Stacks.Duality.derivedPushforward U.family).obj
      ((DerivedCategory.singleFunctor U.curve.Modules n).obj N)) ?_ ⟨?_⟩
  · rw [Stacks.Duality.derivedPushforward_eq_derivedPushforwardModules U.family]
    exact (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mpr
      (Stacks.AlgebraicGeometry.isPerfect_derivedPushforward_of_flat_of_isProper U.family _ hp)
  · exact asIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((DerivedCategory.singleFunctor (Mod[X]) n).obj V)) ≪≫
      (R(E[schemeStackMap U.family,DM[U.base],DM[U.curve]])).mapIso a.symm ≪≫
      (asIso ((nativeEtaleDerivedPushforwardComparison U.family).app
        ((DerivedCategory.singleFunctor U.curve.Modules n).obj N))).symm

/-- Both direct images in the trace pairing are perfect under single-degree
base change on one atlas. This also applies to any invertible twist. -/
theorem nodalTracePair_etalePerfect_of_single
    {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (V M : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hM : TauCeti.SheafOfModules.IsInvertible (R := Oet[X]) M)
    (hzero : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((Single[X]).obj V)))
    (hshift : ∀ N : Mod[X], SheafOfModules.isFiniteLocallyFree (Oet[X]) N →
      IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj N))) :
    let A := (Single[X]).obj V
    let B := (ihom A).obj (𝟙_ _) ⊗ (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj M
    let e := etaleDerivedModuleEquivalence S hS
    ∃ P' Q' : Perfect[S], Nonempty ((R(E[f,hS,hX])).obj A ≅ e.functor.obj P'.obj.obj) ∧
      Nonempty ((R(E[f,hS,hX])).obj B ≅ e.functor.obj Q'.obj.obj) := by
  obtain ⟨P', hP⟩ := directImage_single_etalePerfect_of_nodalChart hX hS U het hsurj V hV 0 hzero
  obtain ⟨hN, ⟨a⟩⟩ := dualSingleShiftIso (X := X) V M hV hM
  obtain ⟨Q', ⟨b⟩⟩ := directImage_single_etalePerfect_of_nodalChart hX hS U het hsurj
    _ hN (-1) (hshift _ hN)
  exact ⟨P', Q', hP, ⟨(R(E[f,hS,hX])).mapIso a ≪≫ b⟩⟩

end HodgeAtoms
