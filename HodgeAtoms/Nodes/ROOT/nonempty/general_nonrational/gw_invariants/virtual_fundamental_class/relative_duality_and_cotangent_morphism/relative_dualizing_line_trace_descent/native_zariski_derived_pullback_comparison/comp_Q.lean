module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.two_comp

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "cochain" => ComplexShape.up ℤ

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- Cochain-level composition coherence for the native-to-lifted Zariski derived pullback
comparison: on the localized image of any cochain complex `K` of modules on `Z`, the
direct and factored derived pullback comparisons agree after postcomposition with the
derived lift of the left-derived pullback counit for `a ≫ b`. -/
theorem nativeZariskiDerivedPullbackComparison_comp_Q {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z)
    (z : RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} b)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a)))
    (K : CochainComplex Z.Modules ℤ) :
    let bZ := zariskiLiftedRingedToposMorphism.{u, u + 1} b
    let aZ := zariskiLiftedRingedToposMorphism.{u, u + 1} a
    let abZ := zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)
    letI : (modulePullback _ _ bZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
    letI : (modulePullback _ _ aZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
    letI : (modulePullback _ _ abZ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
    letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ bZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ aZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ abZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
    letI : Functor.HasLeftDerivedFunctor
        ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory cochain ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ cochain) :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
    (nativeZariskiDerivedPullbackComparison (a ≫ b)).app (DerivedCategory.Q.obj K) ≫
        (nativeZariskiDerivedLift X).map (α[a ≫ b].app K) =
      ((totalPullbackTwoMorphismComparison.{u + 1} z).hom.app
          ((nativeZariskiDerivedLift Z).obj (DerivedCategory.Q.obj K)) ≫
        (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app
          ((nativeZariskiDerivedLift Z).obj (DerivedCategory.Q.obj K)) ≫
        (ringedToposTotalLeftPullback _ _ aZ).map
          ((nativeZariskiDerivedPullbackComparison b).app (DerivedCategory.Q.obj K)) ≫
        (nativeZariskiDerivedPullbackComparison a).app (L[b].obj (DerivedCategory.Q.obj K)) ≫
        (nativeZariskiDerivedLift X).map
          ((Scheme.Modules.derivedPullbackComp a b).hom.app (DerivedCategory.Q.obj K))) ≫
        (nativeZariskiDerivedLift X).map (α[a ≫ b].app K) := by
  intro bZ aZ abZ
  letI : (modulePullback _ _ bZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
  letI : (modulePullback _ _ aZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
  letI : (modulePullback _ _ abZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ bZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ aZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ abZ).mapHomotopyCategory cochain ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory cochain ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
  let KZ := ((nativeZariskiModuleLift Z).mapHomologicalComplex cochain).obj K
  let bK := ((Scheme.Modules.pullback b).mapHomologicalComplex cochain).obj K
  let abK := ((Scheme.Modules.pullback (a ≫ b)).mapHomologicalComplex cochain).obj K
  have hTwoComp := ringedToposPullbackCochainComparison_two_comp.{u + 1} bZ aZ abZ z KZ
  rw [nativeZariskiDerivedPullbackComparison_app_Q (a ≫ b) K]
  simp only [Category.assoc]
  symm
  have hcomp_counit :
      (nativeZariskiDerivedLift X).map
          ((Scheme.Modules.derivedPullbackComp a b).hom.app (DerivedCategory.Q.obj K)) ≫
        (nativeZariskiDerivedLift X).map (α[a ≫ b].app K) =
      (nativeZariskiDerivedLift X).map (L[a].map (α[b].app K)) ≫
        (nativeZariskiDerivedLift X).map (α[a].app bK) ≫
        (nativeZariskiDerivedLift X).map
          (DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a b)
              cochain).hom.app K)) := by
    rw [← (nativeZariskiDerivedLift X).map_comp,
      Scheme.Modules.derivedPullbackComp_hom_app_counit a b K,
      Functor.map_comp, Functor.map_comp]
  rw [hcomp_counit]
  have hnat_a := (nativeZariskiDerivedPullbackComparison a).naturality (α[b].app K)
  simp only [Functor.comp_obj, Functor.comp_map] at hnat_a
  rw [← Category.assoc ((nativeZariskiDerivedPullbackComparison a).app _),
    ← hnat_a, Category.assoc]
  rw [← Category.assoc ((ringedToposTotalLeftPullback _ _ aZ).map _),
    ← (ringedToposTotalLeftPullback _ _ aZ).map_comp,
    nativeZariskiDerivedPullbackComparison_app_Q b K,
    ← Category.assoc ((nativeZariskiDerivedPullbackComparison a).app (DerivedCategory.Q.obj bK)),
    nativeZariskiDerivedPullbackComparison_app_Q a bK]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (F := ringedToposTotalLeftPullback _ _ aZ)
    ((nativeZariskiModuleLift Y).mapDerivedCategoryFactors.inv.app bK)
    ((nativeZariskiModuleLift Y).mapDerivedCategoryFactors.hom.app bK)]
  simp only [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have hnat_coch := (ringedToposPullbackCochainComparison _ _ aZ).naturality
    ((NatTrans.mapHomologicalComplex (HodgeAtoms.Stack.nativeZariskiLift_pullback b)
      cochain).app K)
  change (ringedToposTotalLeftPullback _ _ aZ).map
        (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (HodgeAtoms.Stack.nativeZariskiLift_pullback b) cochain).app K)) ≫
      (ringedToposPullbackCochainComparison _ _ aZ).app
        (((nativeZariskiModuleLift Y).mapHomologicalComplex cochain).obj bK) =
    (ringedToposPullbackCochainComparison _ _ aZ).app
        (((modulePullback _ _ bZ).mapHomologicalComplex cochain).obj KZ) ≫
      DerivedCategory.Q.map
        (((modulePullback _ _ aZ).mapHomologicalComplex cochain).map
          ((NatTrans.mapHomologicalComplex (HodgeAtoms.Stack.nativeZariskiLift_pullback b)
            cochain).app K)) at hnat_coch
  rw [← Category.assoc ((ringedToposTotalLeftPullback _ _ aZ).map (DerivedCategory.Q.map _)),
    hnat_coch, Category.assoc]
  have hnat_comp := (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.naturality
    ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K)
  change (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp bZ aZ)).map
        ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K) ≫
      (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app (DerivedCategory.Q.obj KZ) =
    (totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app
        ((nativeZariskiDerivedLift Z).obj (DerivedCategory.Q.obj K)) ≫
      (ringedToposTotalLeftPullback _ _ aZ).map
        ((ringedToposTotalLeftPullback _ _ bZ).map
          ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K)) at hnat_comp
  rw [← Category.assoc ((totalPullbackCompositionComparison.{u + 1} bZ aZ).hom.app _),
    ← hnat_comp, Category.assoc]
  have hnat_two := (totalPullbackTwoMorphismComparison.{u + 1} z).hom.naturality
    ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K)
  change (ringedToposTotalLeftPullback _ _ abZ).map
        ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K) ≫
      (totalPullbackTwoMorphismComparison.{u + 1} z).hom.app (DerivedCategory.Q.obj KZ) =
    (totalPullbackTwoMorphismComparison.{u + 1} z).hom.app
        ((nativeZariskiDerivedLift Z).obj (DerivedCategory.Q.obj K)) ≫
      (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp bZ aZ)).map
        ((nativeZariskiModuleLift Z).mapDerivedCategoryFactors.hom.app K) at hnat_two
  rw [← Category.assoc ((totalPullbackTwoMorphismComparison.{u + 1} z).hom.app _),
    ← hnat_two, Category.assoc]
  rw [reassoc_of% hTwoComp]
  have hnat_phiX := (nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.naturality
    ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a b)
      cochain).hom.app K)
  change DerivedCategory.Q.map
        (((nativeZariskiModuleLift X).mapHomologicalComplex cochain).map
          ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a b)
            cochain).hom.app K)) ≫
      (nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app abK =
    (nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app
        (((Scheme.Modules.pullback a).mapHomologicalComplex cochain).obj bK) ≫
      (nativeZariskiDerivedLift X).map
        (DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp a b)
            cochain).hom.app K)) at hnat_phiX
  rw [← hnat_phiX]
  congr 1
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [← DerivedCategory.Q.map_comp]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f, Category.assoc]
  exact (HodgeAtoms.Stack.nativeZariskiLift_pullback_comp a b z (K.X i)).symm

end HodgeAtoms.SchemeEtaleZariski
