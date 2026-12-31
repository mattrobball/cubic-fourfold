module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Abelian.RightDerived
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.open_induction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.scheme_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u

/-- **Higher direct images of a quasi-coherent module on the small étale site, Lemma A:**
for a quasi-compact quasi-separated morphism of schemes `g : Y ⟶ T`, every higher right
derived functor of the module direct image along the induced étale ringed-topos morphism
sends a quasi-coherent `O_Y`-module to a quasi-coherent `O_T`-module. This is the ordinary
(underived-category free) form of Stacks Project, Tag 071N. -/
theorem rightDerivedModuleDirectImageIsQuasicoherent {Y T : Scheme.{u}} (g : Y ⟶ T)
    [QuasiCompact g] [QuasiSeparated g]
    [EnoughInjectives (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))]
    [hAdd : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) M)
    (n : ℕ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).rightDerived n).obj M) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
  obtain ⟨eK⟩ := homologyUnboundedTotalDirectImageSingle
    (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)) M n
  refine (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (schemeStack T).toSchPseudofunctor))).prop_of_iso eK ?_
  let K := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj
    ((DerivedCategory.singleFunctor _ 0).obj M)
  let H := (DerivedCategory.homologyFunctor _ (n : ℤ)).obj K
  -- the affine scheme charts cover the small étale site of `T`
  let I : Type (u + 1) :=
    Σ' (S : Scheme.{u}) (_ : IsAffine S) (e : S ⟶ T), Etale e
  let V : I → AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor := fun i =>
    haveI : Etale i.2.2.1 := i.2.2.2
    schemeEtaleObj T i.2.2.1
  have hcov : (etaleTopology (schemeStack T).toSchPseudofunctor).CoversTop V := by
    intro W
    refine (etaleTopology _).superset_covering ?_ (affineEtale_coversByProperty _ W)
    intro Z f hf
    obtain ⟨A, a, b, hA, rfl⟩ := hf
    obtain ⟨S, hS, e, he, ⟨φA⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject A hA
    exact ⟨⟨S, hS, e, he⟩, ⟨a ≫ φA.hom⟩⟩
  have hloc : ∀ i : I, (H.over (V i)).IsQuasicoherent := by
    rintro ⟨S, hS, e, he⟩
    haveI : IsAffine S := hS
    haveI : Etale e := he
    change (H.over (schemeEtaleObj T e)).IsQuasicoherent
    obtain ⟨⟨sa, sη⟩, hs, hcart⟩ := exists_schemeSectionPair_pullback g e
    change sa = AlgSpace.ofScheme.map (Limits.pullback.snd g e) at hs
    subst hs
    obtain ⟨M', hin, hout⟩ := derivedChartHomology (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e)
      (schemeEtaleObj Y (Limits.pullback.fst g e)) _ hcart
      ((DerivedCategory.singleFunctor _ 0).obj M)
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
        (schemeStack (Limits.pullback g e)).toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
        (schemeStack S).toSchPseudofunctor))) := HasDerivedCategory.standard _
    let M'' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
        (schemeStack (Limits.pullback g e)).toSchPseudofunctor))) := M'
    have hzero : ∀ j : ℤ, j ≠ 0 →
        Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj M'') := by
      intro j hj
      have h0 : Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf
            (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) 0).obj M)) := by
        rcases lt_or_gt_of_ne hj with h | h
        · exact DerivedCategory.isZero_of_isGE _ 0 j h
        · exact DerivedCategory.isZero_of_isLE _ 0 j h
      refine Limits.IsZero.of_iso ?_ (hin j).some
      haveI := normalChartSliceModules_isEquivalence_general (schemeStack_isDeligneMumford Y)
        (schemeEtaleObj Y (Limits.pullback.fst g e))
      refine Functor.map_isZero (normalChartSliceModules (schemeStack_isDeligneMumford Y)
        (schemeEtaleObj Y (Limits.pullback.fst g e))) ?_
      exact Functor.map_isZero (SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        (schemeEtaleObj Y (Limits.pullback.fst g e))) h0
    haveI : M''.IsGE 0 :=
      (DerivedCategory.isGE_iff _ _).2 (fun j hj => hzero j (by omega))
    haveI : M''.IsLE 0 :=
      (DerivedCategory.isLE_iff _ _).2 (fun j hj => hzero j (by omega))
    obtain ⟨M1, ⟨eM⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE M'' 0
    have hM1 : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
        (schemeStack (Limits.pullback g e)).toSchPseudofunctor)) M1 := by
      have h0 : ((DerivedCategory.homologyFunctor _ 0).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf
            (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) 0).obj
              M)).IsQuasicoherent :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (schemeStack Y).toSchPseudofunctor))).prop_of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
      have h1 := (etaleQCLocalityForRingSheaf _ (schemeStack_isDeligneMumford Y) _ _).1 h0
        (schemeEtaleObj Y (Limits.pullback.fst g e))
      have h2 := (normalChartSliceModules_isQuasicoherent_iff
        (schemeStack_isDeligneMumford Y) _ _).1 h1
      have e3 : (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
          (schemeStack (Limits.pullback g e)).toSchPseudofunctor))) 0).obj M'' ≅ M1 :=
        (DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
          (schemeStack (Limits.pullback g e)).toSchPseudofunctor))) 0).mapIso eM ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
          (schemeStack (Limits.pullback g e)).toSchPseudofunctor))) 0).app M1
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
        (schemeStack (Limits.pullback g e)).toSchPseudofunctor))).prop_of_iso
          ((hin 0).some.symm ≪≫ e3) h2
    haveI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
        (schemeStackMap (Limits.pullback.snd g e)) (schemeStack_isDeligneMumford S)
        (schemeStack_isDeligneMumford (Limits.pullback g e)))).Additive := _root_.Child1 _
    obtain ⟨e1⟩ := homologyUnboundedTotalDirectImageSingle
      (inducedEtaleRingedToposMorphism (schemeStackMap (Limits.pullback.snd g e))
        (schemeStack_isDeligneMumford S)
        (schemeStack_isDeligneMumford (Limits.pullback g e))) M1 n
    have h3 := schemeEtaleRightDerivedPreservesQcAffine (Limits.pullback.snd g e) hS M1 hM1 n
    have h4 : ((DerivedCategory.homologyFunctor _ (n : ℤ)).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
          (schemeStackMap (Limits.pullback.snd g e)) (schemeStack_isDeligneMumford S)
          (schemeStack_isDeligneMumford (Limits.pullback g e)))).obj M'')).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (schemeStack S).toSchPseudofunctor))).prop_of_iso
        (e1.symm ≪≫ (DerivedCategory.homologyFunctor _ (n : ℤ)).mapIso
          ((unboundedTotalDirectImage _).mapIso eM.symm)) h3
    exact (normalChartSliceModules_isQuasicoherent_iff (schemeStack_isDeligneMumford T) _ _).2
      ((SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (schemeStack S).toSchPseudofunctor))).prop_of_iso (hout n).some.symm h4)
  haveI := hloc
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    (R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) H V hcov

end HodgeAtoms.Stack
