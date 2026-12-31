module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_induction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationGeneration.AssemblyOnSite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

/-- **Finite interval step for
`def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case`:**
for a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, if an object `K` of the
derived category of `O_Y`-modules on the small étale site has no cohomology below degree `a` or
above degree `q`, and its cohomology sheaves `H^i(K)` are quasi-coherent for `a ≤ i ≤ q`, then
`H^q` of the unbounded total direct image of `K` is quasi-coherent. The empty interval `a > q`
is included: then `K` is zero. This is the finite truncation induction step in the proof of
Stacks Project, Derived Categories of Spaces, Lemma 75.6.1 (Tag 08FA)(1). -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval"]
theorem schemeEtaleDirectImagePreservesQcOfFiniteInterval {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g] :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
    ∀ (a q : ℤ) (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))),
      DerivedCategory.TStructure.t.IsGE K a →
      DerivedCategory.TStructure.t.IsLE K q →
      (∀ i : ℤ, a ≤ i → i ≤ q → SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ i).obj K)) →
      SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor _ q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj K)) := by
  intro a q K hGE hLE hQC
  set φ := inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T)
    (schemeStack_isDeligneMumford Y) with hφdef
  set RY := ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor) with hRYdef
  set RT := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor) with hRTdef
  set RS := HodgeAtoms.Stack.structureSheaf (schemeStack T).toSchPseudofunctor with hRSdef
  letI : HasDerivedCategory (SheafOfModules.{u + 1} RY) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} RT) := HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage φ).Additive := _root_.Child1 _
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RY) (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RY) (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RY) (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    ⟨fun T hT => hTri.map_distinguished T hT⟩
  have e : RT ≅ RS := structureSheafComparison (schemeStack T)
  haveI hlim : Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars e.inv) :=
    (sheafRestrictEquivalence e.symm).2.1
  haveI hcol : Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars e.inv) :=
    (sheafRestrictEquivalence e.symm).2.2
  haveI hK2 : (SheafOfModules.isQuasicoherent RS).IsClosedUnderKernels :=
    (qcoherentModules_weakSerre (schemeStack T) (schemeStack_isDeligneMumford T)).1
  haveI hC2 : (SheafOfModules.isQuasicoherent RS).IsClosedUnderCokernels :=
    (qcoherentModules_weakSerre (schemeStack T) (schemeStack_isDeligneMumford T)).2.1
  haveI hE2 : (SheafOfModules.isQuasicoherent RS).IsClosedUnderExtensions :=
    (qcoherentModules_weakSerre (schemeStack T) (schemeStack_isDeligneMumford T)).2.2
  have hqciff : ∀ M : SheafOfModules.{u + 1} RT,
      SheafOfModules.isQuasicoherent RT M ↔
        SheafOfModules.isQuasicoherent RS ((SheafOfModules.restrictScalars e.inv).obj M) := by
    intro M
    constructor
    · intro h
      have hOn : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((SheafOfModules.restrictScalars e.inv).obj M)) :=
        Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso _ _
          ((Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite M).mp h)
      exact (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
          ((SheafOfModules.restrictScalars e.inv).obj M)).mpr hOn
    · intro h
      have h2 := Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso e.hom
        ((SheafOfModules.restrictScalars e.inv).obj M)
        ((Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
          ((SheafOfModules.restrictScalars e.inv).obj M)).mp h)
      have hOn : (Stacks.SheafOfModules.IsQuasicoherentOnSite M) :=
        (Stacks.SheafOfModules.isQuasicoherentOnSite RT).prop_of_iso
          ((sheafRestrictEquiv e).counitIso.app M) h2
      exact (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite M).mpr hOn
  haveI : (SheafOfModules.isQuasicoherent RT).IsClosedUnderKernels := ⟨by
      intro Z ⟨f, k, hk, hf⟩
      have e1 := Limits.IsLimit.conePointUniqueUpToIso hk (Limits.kernelIsKernel f)
      have e2 : (SheafOfModules.restrictScalars e.inv).obj k.pt ≅
          Limits.kernel ((SheafOfModules.restrictScalars e.inv).map f) :=
        ((SheafOfModules.restrictScalars e.inv).mapIso e1).trans
          (asIso (Limits.kernelComparison f (SheafOfModules.restrictScalars e.inv)))
      rw [hqciff]
      exact (SheafOfModules.isQuasicoherent RS).prop_of_iso e2.symm
        ((SheafOfModules.isQuasicoherent RS).prop_kernel _
          ((hqciff _).mp hf.1) ((hqciff _).mp hf.2))⟩
  haveI : (SheafOfModules.isQuasicoherent RT).IsClosedUnderCokernels := ⟨by
      intro Z ⟨f, c, hc, hf⟩
      have e1 := Limits.IsColimit.coconePointUniqueUpToIso (Limits.cokernelIsCokernel f) hc
      have e2 : Limits.cokernel ((SheafOfModules.restrictScalars e.inv).map f) ≅
          (SheafOfModules.restrictScalars e.inv).obj c.pt :=
        (asIso (Limits.cokernelComparison f (SheafOfModules.restrictScalars e.inv))).trans
          ((SheafOfModules.restrictScalars e.inv).mapIso e1)
      rw [hqciff]
      exact (SheafOfModules.isQuasicoherent RS).prop_of_iso e2
        ((SheafOfModules.isQuasicoherent RS).prop_cokernel _
          ((hqciff _).mp hf.1) ((hqciff _).mp hf.2))⟩
  haveI : (SheafOfModules.isQuasicoherent RT).IsClosedUnderExtensions := ⟨by
      intro S hS h1 h3
      rw [hqciff]
      exact (SheafOfModules.isQuasicoherent RS).prop_X₂_of_shortExact (hS.map_of_exact (SheafOfModules.restrictScalars e.inv))
        ((hqciff _).mp h1) ((hqciff _).mp h3)⟩
  haveI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ (schemeStack_isDeligneMumford T)
  have hQzero : SheafOfModules.isQuasicoherent RT (0 : SheafOfModules.{u + 1} RT) := by
    exact (Stacks.AlgebraicGeometry.Space.FpAssembly.presentationOfIsZero
      (Limits.isZero_zero (SheafOfModules.{u + 1} RT))).isQuasicoherent
  exact derivedDirectImagePreservesOfFiniteInterval_of_single hQzero
    (fun M hM i => schemeEtaleSinglePreservesQc g M hM i) a q _ hGE hLE hQC q

end HodgeAtoms.Stack
