module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_pushforward_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import Mathlib.CategoryTheory.Adjunction.Unique
import StacksFrontier.Algebra.Homology.AdjunctionCounitHomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCriteria

public section

open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

universe u

private theorem isIso_etaleZariskiModuleCounit_app_of_qc (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor))
    (hM : SheafOfModules.isQuasicoherent
      (structureSheaf (schemeStack X).toSchPseudofunctor) M) :
    IsIso ((etaleZariskiModuleAdjunction X).2.2.counit.app M) := by
  let A₀ := etaleZariskiModuleAdjunction X
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
  let φ := etaleZariskiRingedToposMorphism X
  let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
      SheafOfModules.{u + 1} (ringCatSheaf Z) :=
    sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
  let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
      SheafOfModules.{u + 1} (ringCatSheaf E) :=
    sheafRestrictEquiv (structureSheafComparison (schemeStack X))
  let ringAdj := Sheaf.modulePullbackDirectImageAdjunction _ _ φ
  let leftA := A₀.1 ⋙ eE.functor
  let isoR : eE.inverse ⋙ A₀.2.1 ≅ Sheaf.moduleDirectImage φ ⋙ eZ.inverse :=
    Classical.choice (etaleZariskiModuleAdjunction_unit_aux_right X)
  let adjA := A₀.2.2.comp eE.toAdjunction
  let adjA' := adjA.ofNatIsoRight isoR
  let adjB := eZ.toAdjunction.comp ringAdj
  let isoL := adjA'.leftAdjointUniq adjB
  let M' := eE.functor.obj M
  have hM' : SheafOfModules.isQuasicoherent (ringCatSheaf E) M' :=
    isQuasicoherent_restrictScalars_of_iso (structureSheafComparison (schemeStack X)) hM
  have hRingCounit : IsIso (ringAdj.counit.app M') := etaleZariskiQcCounitIsIso X M' hM'
  have hB : IsIso (adjB.counit.app M') := by
    rw [Adjunction.comp_counit_app]
    haveI : IsIso (eZ.toAdjunction.counit.app ((Sheaf.moduleDirectImage φ).obj M')) := by
      rw [Equivalence.toAdjunction_counit]
      infer_instance
    haveI : IsIso (ringAdj.counit.app M') := hRingCounit
    infer_instance
  have hA' : IsIso (adjA'.counit.app M') := by
    rw [← Adjunction.leftAdjointUniq_hom_app_counit adjA' adjB M']
    haveI : IsIso (adjB.counit.app M') := hB
    infer_instance
  have hAcomp : IsIso (leftA.map (isoR.inv.app M') ≫ adjA.counit.app M') := by
    have hEq : (adjA.ofNatIsoRight isoR).counit.app M' =
        leftA.map (isoR.inv.app M') ≫ adjA.counit.app M' := by
      change (Functor.whiskerRight isoR.inv leftA ≫ adjA.counit).app M' = _
      simp only [NatTrans.comp_app, Functor.whiskerRight_app]
    rw [← hEq]
    exact hA'
  have hA : IsIso (adjA.counit.app M') := by
    haveI : IsIso (leftA.map (isoR.inv.app M')) := Functor.map_isIso _ _
    haveI : IsIso (leftA.map (isoR.inv.app M') ≫ adjA.counit.app M') := hAcomp
    exact IsIso.of_isIso_comp_left
      (leftA.map (isoR.inv.app M')) (adjA.counit.app M')
  have hComp : IsIso
      (eE.functor.map (A₀.2.2.counit.app (eE.inverse.obj M')) ≫
        eE.toAdjunction.counit.app M') := by
    have hEq := Adjunction.comp_counit_app A₀.2.2 eE.toAdjunction M'
    rw [← hEq]
    exact hA
  have hAtInv : IsIso (A₀.2.2.counit.app (eE.inverse.obj M')) := by
    haveI : IsIso (eE.toAdjunction.counit.app M') := by
      rw [Equivalence.toAdjunction_counit]
      infer_instance
    haveI : IsIso
        (eE.functor.map (A₀.2.2.counit.app (eE.inverse.obj M')) ≫
          eE.toAdjunction.counit.app M') := hComp
    haveI : IsIso (eE.functor.map (A₀.2.2.counit.app (eE.inverse.obj M'))) :=
      IsIso.of_isIso_comp_right
        (eE.functor.map (A₀.2.2.counit.app (eE.inverse.obj M')))
        (eE.toAdjunction.counit.app M')
    exact Functor.ReflectsIsomorphisms.reflects eE.functor _
  have hAtUnitTarget : IsIso
      (A₀.2.2.counit.app ((eE.functor ⋙ eE.inverse).obj M)) := by
    simpa only [Functor.comp_obj] using hAtInv
  have hMcomp : IsIso
      ((A₀.2.1 ⋙ A₀.1).map (eE.unitIso.inv.app M) ≫ A₀.2.2.counit.app M) := by
    have hNat : (A₀.2.1 ⋙ A₀.1).map (eE.unitIso.inv.app M) ≫ A₀.2.2.counit.app M =
        A₀.2.2.counit.app ((eE.functor ⋙ eE.inverse).obj M) ≫ eE.unitIso.inv.app M := by
      simpa only [Functor.id_obj, Functor.id_map] using
        A₀.2.2.counit.naturality (eE.unitIso.inv.app M)
    rw [hNat]
    haveI : IsIso (A₀.2.2.counit.app ((eE.functor ⋙ eE.inverse).obj M)) := hAtUnitTarget
    infer_instance
  haveI : IsIso ((A₀.2.1 ⋙ A₀.1).map (eE.unitIso.inv.app M)) :=
    Functor.map_isIso _ _
  haveI : IsIso
      ((A₀.2.1 ⋙ A₀.1).map (eE.unitIso.inv.app M) ≫ A₀.2.2.counit.app M) := hMcomp
  exact IsIso.of_isIso_comp_left
    ((A₀.2.1 ⋙ A₀.1).map (eE.unitIso.inv.app M)) (A₀.2.2.counit.app M)

/-- Reflection on quasi-coherent complexes by the underived direct image: if a morphism
between complexes with quasi-coherent cohomology on the small étale site becomes an
isomorphism on every homology sheaf after the underived module direct image to the
Zariski site, it is an isomorphism. -/
private theorem isIso_of_forall_isIso_moduleDirectImage_map_homologyFunctor_map
    (X : Scheme.{u})
    (K L : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor))))
    (hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) i).obj K))
    (hL : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor))) i).obj L))
    {g : K ⟶ L}
    (hg : ∀ i : ℤ, IsIso ((Sheaf.moduleDirectImage
      (etaleZariskiRingedToposMorphism X)).map
        ((DerivedCategory.homologyFunctor _ i).map g))) :
    IsIso g := by
  refine (DerivedCategory.isIso_iff _ g).mpr (fun i => ?_)
  haveI hcK : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).counit.app
        ((DerivedCategory.homologyFunctor _ i).obj K)) :=
    etaleZariskiQcCounitIsIso X _ (hK i)
  haveI hcL : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).counit.app
        ((DerivedCategory.homologyFunctor _ i).obj L)) :=
    etaleZariskiQcCounitIsIso X _ (hL i)
  haveI hd : IsIso ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).map
        ((DerivedCategory.homologyFunctor _ i).map g)) :=
    hg i
  have hnat := (Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).counit.naturality
      ((DerivedCategory.homologyFunctor _ i).map g)
  simp only [Functor.comp_map, Functor.id_map] at hnat
  haveI hcomp : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).counit.app
        ((DerivedCategory.homologyFunctor _ i).obj K) ≫
      ((DerivedCategory.homologyFunctor _ i).map g)) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism X)).counit.app
      ((DerivedCategory.homologyFunctor _ i).obj K)) _

/-- If an étale complex and its derived Zariski direct image both have quasi-coherent
cohomology, the derived change-of-topology counit is invertible. -/
@[blueprint "etale_zariski_derived_counit_iso_of_qc_image"]
theorem etaleZariskiDerivedCounitIsoOfQcImage (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)))
    (hK : qcDerivedSubcategory (schemeStack X).toSchPseudofunctor K)
    (hRK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj
        ((etaleZariskiDerivedAdjunction X).2.1.obj K))) :
    IsIso ((etaleZariskiDerivedAdjunction X).2.2.counit.app K) := by
  let Y := (schemeStack X).toSchPseudofunctor
  let O := structureSheaf Y
  let L₀ := (etaleZariskiModuleAdjunction X).1
  let R₀ := (etaleZariskiModuleAdjunction X).2.1
  let adj₀ := (etaleZariskiModuleAdjunction X).2.2
  have : PreservesFiniteLimits L₀ := etaleZariskiExactPullback X
  have : PreservesColimitsOfSize.{0, 0} L₀ := adj₀.leftAdjoint_preservesColimits
  have : PreservesFiniteLimits R₀ := by
    have h := adj₀.rightAdjoint_preservesLimits
    infer_instance
  letI : L₀.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L₀ inferInstance
  letI : R₀.Additive := adj₀.right_adjoint_additive
  let c := ComplexShape.up ℤ
  let QE := DerivedCategory.Q (C := SheafOfModules.{u + 1} O)
  let K₀ : CochainComplex (SheafOfModules.{u + 1} O) ℤ := DerivedCategory.Q.objPreimage K
  let eK : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨I, f, hf, hI⟩ := unbounded_k_injective_replacement
    (AlgebraicSpaceEtaleObject Y) (etaleTopology Y) O K₀
  have : QuasiIso f := hf
  have : I.IsKInjective := hI
  have hQf : IsIso (QE.map f) :=
    Localization.inverts QE (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} O) c) f hf
  let eQ : QE.obj I ≅ K := (asIso (QE.map f)).symm ≪≫ eK
  have hIqc : ∀ m : ℤ, SheafOfModules.isQuasicoherent O (I.homology m) := by
    intro m
    let eH : (DerivedCategory.homologyFunctor _ m).obj K ≅ I.homology m :=
      (DerivedCategory.homologyFunctor _ m).mapIso eQ.symm ≪≫
        (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} O) m).app I
    exact (SheafOfModules.isQuasicoherent O).prop_of_iso eH (hK m)
  let hExactEpi := etaleZariskiCyclesHomologyShortComplexExactEpi X I hI hIqc
  have hComparison : ∀ i : ℤ, IsIso (homologyComparison R₀ I i) := by
    intro i
    exact isIso_homologyComparison_of_exact_of_epi R₀ I i
      (hExactEpi i).1 (hExactEpi i).2
  have hOrdinaryCounit : ∀ i : ℤ, IsIso (adj₀.counit.app (I.homology i)) := by
    intro i
    exact isIso_etaleZariskiModuleCounit_app_of_qc X (I.homology i) (hIqc i)
  have hCounitQuasiIsoNatTrans :
      QuasiIso ((NatTrans.mapHomologicalComplex adj₀.counit c).app I) :=
    Stacks.CategoryTheory.Adjunction.quasiIso_mapHomologicalComplex_counit_app_adjunctionCounitHomology
      (adj := adj₀) I hComparison hOrdinaryCounit
  have hCounitMapEq : (adj₀.mapHomologicalComplex c).counit.app I =
      (NatTrans.mapHomologicalComplex adj₀.counit c).app I := by
    ext n
    rw [Adjunction.mapHomologicalComplex_counit_app_f]
    rfl
  have hCounitQuasiIso : QuasiIso ((adj₀.mapHomologicalComplex c).counit.app I) := by
    rw [hCounitMapEq]
    exact hCounitQuasiIsoNatTrans
  have hQCounit : IsIso (QE.map ((adj₀.mapHomologicalComplex c).counit.app I)) :=
    Localization.inverts QE (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} O) c)
      ((adj₀.mapHomologicalComplex c).counit.app I) hCounitQuasiIso
  let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)
  let QZ := DerivedCategory.Q (C := MZ)
  let WE := HomologicalComplex.quasiIso (SheafOfModules.{u + 1} O) c
  let T := (R₀.mapHomologicalComplex c) ⋙ QZ
  letI : T.HasRightDerivedFunctor WE :=
    (absoluteRightDerivedOfKInjective (B := DerivedCategory (SheafOfModules.{u + 1} O)) R₀
      (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject Y)
        (etaleTopology Y) O K)).choose
  let αc := L₀.mapDerivedCategoryFactors
  let βc := T.totalRightDerivedUnit QE WE
  let α := Functor.isoWhiskerLeft QZ (eqToIso (etaleZariskiDerivedAdjunction_fst X)) ≪≫ αc
  let β := βc ≫ Functor.whiskerLeft QE (eqToIso (etaleZariskiDerivedAdjunction_snd X)).inv
  have hβ : IsIso (β.app I) := (etaleZariskiDerivedAdjunction_counitFactorization X I).1
  have hFactor : (etaleZariskiDerivedAdjunction X).1.map (β.app I) ≫
        (etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I) =
      α.hom.app ((R₀.mapHomologicalComplex c).obj I) ≫
        QE.map ((adj₀.mapHomologicalComplex c).counit.app I) :=
    (etaleZariskiDerivedAdjunction_counitFactorization X I).2
  have hDerivedCounit : IsIso
      ((etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I)) := by
    haveI : IsIso (β.app I) := hβ
    haveI : IsIso ((etaleZariskiDerivedAdjunction X).1.map (β.app I)) :=
      Functor.map_isIso _ _
    haveI : IsIso (α.hom.app ((R₀.mapHomologicalComplex c).obj I)) :=
      NatIso.hom_app_isIso α _
    have hcomp : IsIso
        ((etaleZariskiDerivedAdjunction X).1.map (β.app I) ≫
          (etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I)) := by
      rw [hFactor]
      haveI : IsIso (QE.map ((adj₀.mapHomologicalComplex c).counit.app I)) := hQCounit
      infer_instance
    haveI : IsIso
        ((etaleZariskiDerivedAdjunction X).1.map (β.app I) ≫
          (etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I)) := hcomp
    exact IsIso.of_isIso_comp_left
      ((etaleZariskiDerivedAdjunction X).1.map (β.app I)) _
  let Fd := (etaleZariskiDerivedAdjunction X).2.1 ⋙ (etaleZariskiDerivedAdjunction X).1
  have hNat := (etaleZariskiDerivedAdjunction X).2.2.counit.naturality eQ.hom
  haveI : IsIso eQ.hom := inferInstance
  have hComp : IsIso
      (Fd.map eQ.hom ≫
        (etaleZariskiDerivedAdjunction X).2.2.counit.app K) := by
    haveI : IsIso ((etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I)) :=
      hDerivedCounit
    have hRhs : IsIso
        ((etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I) ≫ eQ.hom) := by
      infer_instance
    rw [hNat]
    simpa only [Functor.id_map] using hRhs
  haveI : IsIso (Fd.map eQ.hom) := Functor.map_isIso _ _
  haveI : IsIso
      (Fd.map eQ.hom ≫
        (etaleZariskiDerivedAdjunction X).2.2.counit.app K) := hComp
  exact IsIso.of_isIso_comp_left (Fd.map eQ.hom) _

end HodgeAtoms.SchemeEtaleZariski
