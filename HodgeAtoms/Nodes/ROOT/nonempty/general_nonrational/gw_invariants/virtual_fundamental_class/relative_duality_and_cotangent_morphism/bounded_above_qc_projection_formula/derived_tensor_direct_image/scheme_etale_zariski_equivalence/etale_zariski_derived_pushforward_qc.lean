module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCriteria
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.SectionwiseHomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Cohomology.HypercohomologyEdge
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

universe u

/-- The underived module direct image of `etaleZariskiModuleAdjunction` sends quasi-coherent
modules on the small étale site to quasi-coherent modules on the lifted Zariski site. -/
private theorem etaleZariskiModulePushforward_isQuasicoherent (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor))
    (hM : SheafOfModules.isQuasicoherent (structureSheaf (schemeStack X).toSchPseudofunctor) M) :
    SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((etaleZariskiModuleAdjunction X).2.1.obj M) := by
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
  let φ := etaleZariskiRingedToposMorphism X
  let eZ0 : ringCatSheaf Z ≅ zariskiLiftedStructureSheaf.{u, u + 1} X :=
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
  let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
      SheafOfModules.{u + 1} (ringCatSheaf Z) :=
    sheafRestrictEquiv eZ0
  let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
      SheafOfModules.{u + 1} (ringCatSheaf E) :=
    sheafRestrictEquiv (structureSheafComparison (schemeStack X))
  obtain ⟨isoR⟩ := etaleZariskiModuleAdjunction_unit_aux_right X
  let M' : SheafOfModules.{u + 1} (ringCatSheaf E) := eE.functor.obj M
  have hM' : SheafOfModules.isQuasicoherent (ringCatSheaf E) M' :=
    isQuasicoherent_restrictScalars_of_iso (structureSheafComparison (schemeStack X)) hM
  let N : SheafOfModules.{u + 1} (ringCatSheaf Z) := (Sheaf.moduleDirectImage φ).obj M'
  have hDir : SheafOfModules.isQuasicoherent (ringCatSheaf Z) N :=
    etaleZariskiQcDirectImagePreservesQc X M' hM'
  have hInv : SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((SheafOfModules.restrictScalars eZ0.symm.hom).obj N) :=
    isQuasicoherent_restrictScalars_of_iso eZ0.symm hDir
  let eObj : (etaleZariskiModuleAdjunction X).2.1.obj M ≅
      (SheafOfModules.restrictScalars eZ0.symm.hom).obj N :=
    (etaleZariskiModuleAdjunction X).2.1.mapIso (eE.unitIso.app M) ≪≫ isoR.app M'
  exact (SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)).prop_of_iso
    eObj.symm hInv

/-- A short complex of sheaves of modules on the lifted Zariski site whose sections over
every affine open of `X` form an exact sequence with epimorphic second map is exact with
epimorphic second map. -/
private theorem zariskiLifted_exact_and_epi_of_isAffineOpen (X : Scheme.{u})
    (T : ShortComplex (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)))
    (hT : ∀ U : X.Opens, IsAffineOpen U →
      (T.map (SheafOfModules.evaluation (zariskiLiftedStructureSheaf.{u, u + 1} X)
          (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) ⋙
        forget₂ _ AddCommGrpCat.{u + 1})).Exact ∧
        Epi (T.map (SheafOfModules.evaluation (zariskiLiftedStructureSheaf.{u, u + 1} X)
            (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) ⋙
          forget₂ _ AddCommGrpCat.{u + 1})).g) :
    T.Exact ∧ Epi T.g := by
  let OZ := zariskiLiftedStructureSheaf.{u, u + 1} X
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  have hEpiZar : ∀ {M N : SheafOfModules.{u + 1} OZ} (f : M ⟶ N),
      (∀ U : X.Opens, IsAffineOpen U →
        Function.Surjective (f.val.app (op (e.functor.obj U)))) → Epi f := by
    intro M N f hf
    refine Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective f ⟨fun {U} s => ?_⟩
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hx
    let ι : e.functor.obj V ⟶ U := e.functor.map (homOfLE hVU) ≫ e.counitIso.hom.app U
    obtain ⟨t, ht⟩ := hf V hV (N.val.map ι.op s)
    refine ⟨V, homOfLE hVU, ?_, hxV⟩
    refine ⟨e.functor.obj V, ι, 𝟙 V, ⟨t, ht⟩, ?_⟩
    exact Subsingleton.elim _ _
  refine ⟨?_, hEpiZar T.g fun U hU => (AddCommGrpCat.epi_iff_surjective _).1 (hT U hU).2⟩
  rw [T.exact_iff_epi_toCycles]
  refine hEpiZar T.toCycles fun U hU => ?_
  set Φ := SheafOfModules.evaluation OZ (op (e.functor.obj U)) ⋙ forget₂ _ AddCommGrpCat.{u + 1}
  have hinj : Function.Injective (Φ.map T.iCycles) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  intro y
  obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).1 (hT U hU).1 (Φ.map T.iCycles y) (by
    change (Φ.map T.iCycles ≫ Φ.map T.g) y = 0
    rw [← Φ.map_comp, T.iCycles_g, Φ.map_zero]
    rfl)
  refine ⟨x, hinj ?_⟩
  change (Φ.map T.toCycles ≫ Φ.map T.iCycles) x = _
  rw [← Φ.map_comp, T.toCycles_i]
  exact hx

/-- For a K-injective étale complex with quasi-coherent cohomology, the direct image of its
cycles-to-homology short complex is exact and has epimorphic second map in every degree. -/
@[blueprint "HodgeAtoms.SchemeEtaleZariski.etaleZariskiCyclesHomologyShortComplexExactEpi"]
theorem etaleZariskiCyclesHomologyShortComplexExactEpi (X : Scheme.{u})
    (I : CochainComplex
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective)
    (hIqc : ∀ m : ℤ, SheafOfModules.isQuasicoherent
      (structureSheaf (schemeStack X).toSchPseudofunctor) (I.homology m))
    [(etaleZariskiModuleAdjunction X).2.1.Additive] :
    ∀ i : ℤ,
      (cyclesHomologyShortComplex ((etaleZariskiModuleAdjunction X).2.1) I i).Exact ∧
        Epi (cyclesHomologyShortComplex ((etaleZariskiModuleAdjunction X).2.1) I i).g := by
  letI : I.IsKInjective := hI
  let Y := (schemeStack X).toSchPseudofunctor
  let O := structureSheaf Y
  let OZ := zariskiLiftedStructureSheaf.{u, u + 1} X
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let L₀ := (etaleZariskiModuleAdjunction X).1
  let R₀ := (etaleZariskiModuleAdjunction X).2.1
  have : PreservesFiniteLimits L₀ := etaleZariskiExactPullback X
  have : PreservesColimitsOfSize.{0, 0} L₀ :=
    (etaleZariskiModuleAdjunction X).2.2.leftAdjoint_preservesColimits
  have : L₀.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L₀ inferInstance
  have : R₀.Additive := (etaleZariskiModuleAdjunction X).2.2.right_adjoint_additive
  have hVan : ∀ (V : AlgebraicSpaceEtaleObject Y), IsAffineEtaleObject V →
      ∀ (p : ℕ), 0 < p → ∀ (m : ℤ),
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj (I.homology m)) := by
    intro V hV p hp m
    obtain ⟨A, hA, ⟨eSpace⟩⟩ := (isAffineEtaleObject_iff (X := Y) V).mp hV
    have hOver : ((I.homology m).over V).IsQuasicoherent :=
      (etaleQCLocality (schemeStack X) (schemeStack_isDeligneMumford X) (I.homology m)).mp
        (hIqc m) V
    have hSlice := affineEtaleH1Vanish Y V (I.homology m) A hA eSpace hOver p hp
    let Jw := (etaleTopology Y).over V
    have : HasExt (Sheaf Jw AddCommGrpCat.{u + 1}) := HasExt.standard _
    have hSub : Subsingleton
        (Sheaf.H.{u + 1} (((SheafOfModules.toSheaf.{u + 1} O).obj (I.homology m)).over V) p) :=
      (Abelian.Ext.chgUniv).subsingleton_congr.mp hSlice
    exact Stacks.Cohomology.isZero_moduleCohomology_of_subsingleton_sheafH_over O V p
      (I.homology m) hSub
  intro i
  have hExactEpi : (cyclesHomologyShortComplex R₀ I i).Exact ∧
      Epi (cyclesHomologyShortComplex R₀ I i).g := by
    refine zariskiLifted_exact_and_epi_of_isAffineOpen X (cyclesHomologyShortComplex R₀ I i)
      fun U hU => ?_
    have hUaff : IsAffineEtaleObject (G.obj U) :=
      ⟨(X.restrictFunctor ⋙ Over.forget X).obj U, hU, ⟨Iso.refl _⟩⟩
    have hSec := exact_and_epi_sections_of_acyclic_cover.{u + 1, u + 1, u + 1, u + 1} O I hI
      (fun V : AlgebraicSpaceEtaleObject Y => IsAffineEtaleObject V)
      (etale_hasEnoughObjects (X := schemeStack X))
      hVan hUaff i
    let evZ : SheafOfModules.{u + 1} OZ ⥤ AddCommGrpCat.{u + 1} :=
      SheafOfModules.evaluation OZ (op (e.functor.obj U)) ⋙ forget₂ _ AddCommGrpCat.{u + 1}
    let Φ₁ : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} := R₀ ⋙ evZ
    let Φ₂ : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} :=
      underlyingPresheaf O ⋙ (evaluation (AlgebraicSpaceEtaleObject Y)ᵒᵖ AddCommGrpCat.{u + 1}).obj
        (op (G.obj U))
    let eΦ : Φ₁ ≅ Φ₂ :=
      Functor.isoWhiskerRight (eqToIso (etaleZariskiModuleAdjunction_snd_fst X)) evZ ≪≫
        NatIso.ofComponents (fun _ => Iso.refl _) (fun {M N} g => by
          ext x
          rfl)
    let S₀ : ShortComplex (SheafOfModules.{u + 1} O) :=
      ShortComplex.mk (I.toCycles (i - 1) i) (I.homologyπ i) (I.toCycles_comp_homologyπ (i - 1) i)
    have hS₁ : (cyclesHomologyShortComplex R₀ I i).map evZ = S₀.map Φ₁ := rfl
    have hS₂ : (cyclesHomologyShortComplex (underlyingPresheaf O) I i).map
        ((evaluation (AlgebraicSpaceEtaleObject Y)ᵒᵖ AddCommGrpCat.{u + 1}).obj
          (op (G.obj U))) = S₀.map Φ₂ := rfl
    rw [hS₂] at hSec
    rw [hS₁]
    let eS : S₀.map Φ₁ ≅ S₀.map Φ₂ := S₀.mapNatIso eΦ
    have : Epi (S₀.map Φ₂).g := hSec.2
    exact ⟨(ShortComplex.exact_iff_of_iso eS).mpr hSec.1, epi_g_of_iso eS.symm⟩
  exact hExactEpi

/-- The unbounded derived direct image for the étale-to-Zariski change of topology preserves
quasi-coherent cohomology. -/
@[blueprint "etale_zariski_derived_pushforward_qc"]
theorem etaleZariskiDerivedPushforwardQc (X : Scheme.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)))
    (hK : qcDerivedSubcategory (schemeStack X).toSchPseudofunctor K) :
    ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} X)
      ((DerivedCategory.homologyFunctor _ i).obj
        ((etaleZariskiDerivedAdjunction X).2.1.obj K)) := by
  let Y := (schemeStack X).toSchPseudofunctor
  let O := structureSheaf Y
  let OZ := zariskiLiftedStructureSheaf.{u, u + 1} X
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let L₀ := (etaleZariskiModuleAdjunction X).1
  let R₀ := (etaleZariskiModuleAdjunction X).2.1
  have : PreservesFiniteLimits L₀ := etaleZariskiExactPullback X
  have : PreservesColimitsOfSize.{0, 0} L₀ :=
    (etaleZariskiModuleAdjunction X).2.2.leftAdjoint_preservesColimits
  have : L₀.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L₀ inferInstance
  have : R₀.Additive := (etaleZariskiModuleAdjunction X).2.2.right_adjoint_additive
  have : PreservesFiniteLimits R₀ := by
    have := (etaleZariskiModuleAdjunction X).2.2.rightAdjoint_preservesLimits
    infer_instance
  have : IsGrothendieckAbelian.{u + 1} (SheafOfModules.{u + 1} O) := inferInstance
  have : EnoughInjectives (SheafOfModules.{u + 1} O) := IsGrothendieckAbelian.enoughInjectives
  let K₀ : CochainComplex (SheafOfModules.{u + 1} O) ℤ := DerivedCategory.Q.objPreimage K
  let eK : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨I, f, hf, hI⟩ :=
    unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject Y) (etaleTopology Y) O K₀
  have : QuasiIso f := hf
  have : I.IsKInjective := hI
  have : IsIso (DerivedCategory.Q.map f) :=
    Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} O) (ComplexShape.up ℤ)) f hf
  have hIqc : ∀ m : ℤ, SheafOfModules.isQuasicoherent O (I.homology m) := by
    intro m
    let eQ : DerivedCategory.Q.obj I ≅ K := (asIso (DerivedCategory.Q.map f)).symm ≪≫ eK
    let eH : (DerivedCategory.homologyFunctor _ m).obj K ≅ I.homology m :=
      (DerivedCategory.homologyFunctor _ m).mapIso eQ.symm ≪≫
        (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} O) m).app I
    exact (SheafOfModules.isQuasicoherent O).prop_of_iso eH (hK m)
  intro i
  have hExactEpi := etaleZariskiCyclesHomologyShortComplexExactEpi X I hI hIqc i
  have : IsIso (homologyComparison R₀ I i) :=
    isIso_homologyComparison_of_exact_of_epi R₀ I i hExactEpi.1 hExactEpi.2
  obtain ⟨eKInj⟩ := etaleZariskiDerivedAdjunction_snd_kinjective_computation X K₀ I f
  let eDer : ((etaleZariskiDerivedAdjunction X).2.1).obj K ≅
      DerivedCategory.Q.obj ((R₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    ((etaleZariskiDerivedAdjunction X).2.1).mapIso eK.symm ≪≫ eKInj
  let eHom : (DerivedCategory.homologyFunctor _ i).obj
        (((etaleZariskiDerivedAdjunction X).2.1).obj K) ≅
      R₀.obj (I.homology i) :=
    (DerivedCategory.homologyFunctor _ i).mapIso eDer ≪≫
      (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} OZ) i).app
        ((R₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≪≫
      asIso (homologyComparison R₀ I i)
  exact (SheafOfModules.isQuasicoherent OZ).prop_of_iso eHom.symm
    (etaleZariskiModulePushforward_isQuasicoherent X (I.homology i) (hIqc i))

end HodgeAtoms.SchemeEtaleZariski
