module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.isNormalizedBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.isNormalizedProjective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceBijectiveOfEtaleCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.api
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)

/-- Universality of a normalized scheme nodal trace over any quasi-compact quasi-separated base. -/
theorem normalizedSchemeTrace_bijective
    (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
    [PrestableFamily f] :
    ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ (ShiftS[C]).obj (ωs[f]) =>
        (Stacks.Duality.derivedPushforward f).map t ≫ tr.trace f) := by
  classical
  intro K hK
  have hC : CompactSpace C := (nodalTotalSpace_compact f).1
  have hCqs : QuasiSeparatedSpace C := (nodalTotalSpace_compact f).2
  refine nodalTrace_bijective_of_etale_charts f (tr.trace f) ?_ K hK
  intro s
  obtain ⟨R, a, v, haEt, hav, c, i, hi, hiover⟩ :=
    nodalEtaleProjectiveCharts (S := S) (C := C) f s
  let C' : Scheme.{u} := Limits.pullback f a
  let g' : C' ⟶ C := Limits.pullback.fst f a
  let f' : C' ⟶ Spec R := Limits.pullback.snd f a
  let sq : IsPullback g' f' f a := IsPullback.of_hasPullback f a
  have : PrestableFamily f' := TauCeti.AlgebraicGeometry.PrestableFamily.pullback_snd f a
  let M : Type u := ULift.{u} (Fin (c + 1 + 1)) → (R : Type u)
  let basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) (R : Type u) M :=
    Pi.basisFun (R : Type u) (ULift.{u} (Fin (c + 1 + 1)))
  have hproj : IsProjectiveNodalTrace c basis f' i hiover (tr.trace f') :=
    (IsNormalizedSchemeTraceFamily_projective tr htr c basis f' i hiover (tr.trace f')).mpr rfl
  have huniv : ∀ K' : DerivedCategory C'.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor C'.Modules j).obj K').IsQuasicoherent) →
      Function.Bijective (fun t : K' ⟶
        (DerivedCategory.singleFunctor C'.Modules (-1)).obj
          (schemeNodalDualizingLine (𝟙 (Spec R)) f' f' (Category.comp_id f')) =>
          (Stacks.Duality.derivedPushforward f').map t ≫ tr.trace f') := by
    intro K' hK'
    exact IsProjectiveNodalTrace.bijective c basis f' i hiover (tr.trace f') hproj K' hK'
  have hrel : nodalDirectImageBaseChange sq ≫ tr.trace f' =
      ((Functor.mapHomologicalComplex (Scheme.Modules.pullback a) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalLeftDerived DerivedCategory.Q
          (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).map (tr.trace f) ≫
        (Scheme.Modules.derivedPullbackStructureSheafIso a).hom := by
    rw [nodalDirectImageBaseChange_eq,
      show nodalShiftedLineMap sq = schemeShiftedLinePullback f f' a g' sq inferInstance from by
        rw [schemeShiftedLinePullback_def, nodalShiftedLineMap_eq,
          schemeNodalDualizingLineBaseChangeIso],
      derivedDirectImageMap_comp_iff]
    exact (IsNormalizedSchemeTraceFamily_baseChange tr htr f a g' f' sq).eq
  exact ⟨R, a, v, haEt, hav, C', g', f', inferInstance, sq, tr.trace f', hrel, huniv⟩

/-- Fullness of the native-to-étale module lift on endomorphisms of a finite locally free
module over any scheme in universe `u`. -/
theorem nativeEtaleModuleLift_full_of_isFiniteLocallyFree (X : Scheme.{u})
    (M : X.Modules) (hM : Scheme.Modules.isFiniteLocallyFree X M)
    (u : (P(etaleZariskiRingedToposMorphism X)).obj ((nativeZariskiModuleLift X).obj M) ⟶
      (P(etaleZariskiRingedToposMorphism X)).obj ((nativeZariskiModuleLift X).obj M)) :
    ∃ w : M ⟶ M,
      (P(etaleZariskiRingedToposMorphism X)).map ((nativeZariskiModuleLift X).map w) = u := by
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let F := nativeZariskiModuleLift X
  let φ := etaleZariskiRingedToposMorphism X
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ φ
  have hqc : SheafOfModules.isQuasicoherent (ringCatSheaf Z) (F.obj M) :=
    ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
      (F.mapIso (cokernelZeroIsoTarget (X := M) (Y := M)))
      (HodgeAtoms.Stack.nativeZariskiModuleLift_cokernel_isQuasicoherent
        (M' := (⟨M, hM⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X))
        (M := (⟨M, hM⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X)) 0)
  have : IsIso (adj.unit.app (F.obj M)) := etaleZariskiQcUnitIsIso X (F.obj M) hqc
  let g : F.obj M ⟶ F.obj M := adj.homEquiv (F.obj M) ((P(φ)).obj (F.obj M)) u ≫
    inv (adj.unit.app (F.obj M))
  have hg : (P(φ)).map g = u := by
    apply (adj.homEquiv (F.obj M) ((P(φ)).obj (F.obj M))).injective
    rw [Adjunction.homEquiv_unit]
    have hnat := adj.unit.naturality g
    simp only [Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat]
    change (adj.homEquiv (F.obj M) ((P(φ)).obj (F.obj M)) u ≫ inv (adj.unit.app (F.obj M))) ≫
        adj.unit.app (F.obj M) =
      adj.homEquiv (F.obj M) ((P(φ)).obj (F.obj M)) u
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : F.Full := (nativeZariskiModuleLift_full_and_faithful X).1
  obtain ⟨w, hw⟩ := F.map_surjective g
  exact ⟨w, by rw [hw, hg]⟩

/-- Faithfulness of the native-to-étale derived lift on morphisms from a nonpositive complex
to the derived structure sheaf of a scheme in universe `u`. -/
theorem nativeEtaleDerived_faithful_to_structureSheaf (S : Scheme.{u})
    (K : DerivedCategory S.Modules) [hK : K.IsLE 0]
    (α β : K ⟶ Scheme.Modules.derivedStructureSheaf S)
    (h : (J[S]).map α = (J[S]).map β) : α = β := by
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let E := structureSheafCommRing (schemeStack S).toSchPseudofunctor
  let φ := etaleZariskiRingedToposMorphism S
  let F := nativeZariskiModuleLift S
  obtain ⟨hadd, hlim, hcolim⟩ := nativeZariskiModuleLift_exact S
  let : F.Additive := hadd
  let : Limits.PreservesFiniteLimits F := hlim
  let : Limits.PreservesFiniteColimits F := hcolim
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Z)) :=
    zariskiHasDerivedCategory S
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf E)) :=
    etaleHasDerivedCategory S
  let : HasDerivedCategory (SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} S)) :=
    HasDerivedCategory.standard _
  -- Step 1: Cancel L(φ) using schemeEtaleZariskiDerivedCoefficientTransport + etaleZariskiDerivedUnitIsIso.
  have hlift : (nativeZariskiDerivedLift S).map α = (nativeZariskiDerivedLift S).map β := by
    obtain ⟨eZ, eE, _, _, hqcZ, _, ⟨isoL⟩⟩ := schemeEtaleZariskiDerivedCoefficientTransport S
    let A := etaleZariskiDerivedAdjunction S
    let KZ := (nativeZariskiDerivedLift S).obj K
    let OZ := (nativeZariskiDerivedLift S).obj (Scheme.Modules.derivedStructureSheaf S)
    let f₁ : KZ ⟶ OZ := (nativeZariskiDerivedLift S).map α
    let f₂ : KZ ⟶ OZ := (nativeZariskiDerivedLift S).map β
    let g₁ : eZ.inverse.obj KZ ⟶ eZ.inverse.obj OZ := eZ.inverse.map f₁
    let g₂ : eZ.inverse.obj KZ ⟶ eZ.inverse.obj OZ := eZ.inverse.map f₂
    have hunitFLF : Scheme.Modules.isFiniteLocallyFree S (SheafOfModules.unit S.ringCatSheaf) :=
      (SheafOfModules.isFiniteLocallyFree S.ringCatSheaf).prop_unit
    have hOZ_qc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
        ((DerivedCategory.homologyFunctor _ i).obj OZ) := by
      intro i
      have hHom : (DerivedCategory.homologyFunctor _ i).obj OZ ≅
          F.obj ((DerivedCategory.homologyFunctor S.Modules i).obj
            (Scheme.Modules.derivedStructureSheaf S)) :=
        (Functor.mapDerivedCategoryCompHomologyFunctorIso F i).app
          (Scheme.Modules.derivedStructureSheaf S)
      refine ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
        hHom.symm ?_
      by_cases hi : i = 0
      · subst hi
        let eH : (DerivedCategory.homologyFunctor S.Modules 0).obj
            (Scheme.Modules.derivedStructureSheaf S) ≅
            SheafOfModules.unit S.ringCatSheaf :=
          (DerivedCategory.singleFunctorCompHomologyFunctorIso S.Modules 0).app
            (SheafOfModules.unit S.ringCatSheaf)
        refine ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          (F.mapIso eH).symm ?_
        exact ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          (F.mapIso (cokernelZeroIsoTarget (X := SheafOfModules.unit S.ringCatSheaf)
            (Y := SheafOfModules.unit S.ringCatSheaf)))
          (HodgeAtoms.Stack.nativeZariskiModuleLift_cokernel_isQuasicoherent
            (M' := (⟨SheafOfModules.unit S.ringCatSheaf, hunitFLF⟩ :
              TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S))
            (M := (⟨SheafOfModules.unit S.ringCatSheaf, hunitFLF⟩ :
              TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S)) 0)
      · have hz : IsZero ((DerivedCategory.homologyFunctor S.Modules i).obj
            (Scheme.Modules.derivedStructureSheaf S)) := by
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact DerivedCategory.isZero_of_isGE (Scheme.Modules.derivedStructureSheaf S) 0 i hlt
          · exact DerivedCategory.isZero_of_isLE (Scheme.Modules.derivedStructureSheaf S) 0 i hgt
        have hzF : IsZero (F.obj ((DerivedCategory.homologyFunctor S.Modules i).obj
            (Scheme.Modules.derivedStructureSheaf S))) :=
          F.map_isZero hz
        have hzCok : IsZero (cokernel (𝟙 (SheafOfModules.unit S.ringCatSheaf))) := by
          rw [IsZero.iff_id_eq_zero]
          apply (cancel_epi (cokernel.π (𝟙 (SheafOfModules.unit S.ringCatSheaf)))).mp
          have hcond : cokernel.π (𝟙 (SheafOfModules.unit S.ringCatSheaf)) = 0 := by
            simpa only [Category.id_comp] using cokernel.condition (𝟙 (SheafOfModules.unit S.ringCatSheaf))
          simp [hcond]
        have hzFCok : IsZero (F.obj (cokernel (𝟙 (SheafOfModules.unit S.ringCatSheaf)))) :=
          F.map_isZero hzCok
        exact ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          (hzFCok.iso hzF)
          (HodgeAtoms.Stack.nativeZariskiModuleLift_cokernel_isQuasicoherent
            (M' := (⟨SheafOfModules.unit S.ringCatSheaf, hunitFLF⟩ :
              TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S))
            (M := (⟨SheafOfModules.unit S.ringCatSheaf, hunitFLF⟩ :
              TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf S))
            (𝟙 (SheafOfModules.unit S.ringCatSheaf)))
    have hOZ_qc' : ∀ i : ℤ, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} S)
        ((DerivedCategory.homologyFunctor _ i).obj (eZ.inverse.obj OZ)) := by
      rw [hqcZ (eZ.inverse.obj OZ)]
      intro i
      exact ObjectProperty.prop_of_iso (P := SheafOfModules.isQuasicoherent (ringCatSheaf Z))
        ((DerivedCategory.homologyFunctor _ i).mapIso (eZ.counitIso.app OZ)).symm (hOZ_qc i)
    have : IsIso (A.2.2.unit.app (eZ.inverse.obj OZ)) :=
      etaleZariskiDerivedUnitIsIso S (eZ.inverse.obj OZ) hOZ_qc'
    have hL_eq : (L(φ)).map f₁ = (L(φ)).map f₂ := h
    have hA_eq : A.1.map g₁ = A.1.map g₂ := by
      apply eE.functor.map_injective
      have hnat₁ := isoL.hom.naturality g₁
      have hnat₂ := isoL.hom.naturality g₂
      change eE.functor.map (A.1.map g₁) ≫ isoL.hom.app (eZ.inverse.obj OZ) =
        isoL.hom.app (eZ.inverse.obj KZ) ≫ (L(φ)).map (eZ.functor.map g₁) at hnat₁
      change eE.functor.map (A.1.map g₂) ≫ isoL.hom.app (eZ.inverse.obj OZ) =
        isoL.hom.app (eZ.inverse.obj KZ) ≫ (L(φ)).map (eZ.functor.map g₂) at hnat₂
      apply (cancel_mono (isoL.hom.app (eZ.inverse.obj OZ))).mp
      rw [hnat₁, hnat₂]
      congr 1
      have hc₁ := eZ.counitIso.hom.naturality f₁
      have hc₂ := eZ.counitIso.hom.naturality f₂
      change eZ.functor.map g₁ ≫ eZ.counitIso.hom.app OZ = eZ.counitIso.hom.app KZ ≫ f₁ at hc₁
      change eZ.functor.map g₂ ≫ eZ.counitIso.hom.app OZ = eZ.counitIso.hom.app KZ ≫ f₂ at hc₂
      have hcomp₁ : eZ.functor.map g₁ = eZ.counitIso.hom.app KZ ≫ f₁ ≫ eZ.counitIso.inv.app OZ := by
        simpa [Category.assoc] using congrArg (· ≫ eZ.counitIso.inv.app OZ) hc₁
      have hcomp₂ : eZ.functor.map g₂ = eZ.counitIso.hom.app KZ ≫ f₂ ≫ eZ.counitIso.inv.app OZ := by
        simpa [Category.assoc] using congrArg (· ≫ eZ.counitIso.inv.app OZ) hc₂
      rw [hcomp₁, hcomp₂, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hL_eq]
    have hg_eq : g₁ = g₂ := by
      have h1 : g₁ ≫ A.2.2.unit.app (eZ.inverse.obj OZ) =
          g₂ ≫ A.2.2.unit.app (eZ.inverse.obj OZ) := by
        have hu₁ := A.2.2.unit.naturality g₁
        have hu₂ := A.2.2.unit.naturality g₂
        change g₁ ≫ A.2.2.unit.app (eZ.inverse.obj OZ) =
          A.2.2.unit.app (eZ.inverse.obj KZ) ≫ A.2.1.map (A.1.map g₁) at hu₁
        change g₂ ≫ A.2.2.unit.app (eZ.inverse.obj OZ) =
          A.2.2.unit.app (eZ.inverse.obj KZ) ≫ A.2.1.map (A.1.map g₂) at hu₂
        rw [hu₁, hu₂, hA_eq]
      exact (cancel_mono (A.2.2.unit.app (eZ.inverse.obj OZ))).mp h1
    exact eZ.inverse.map_injective hg_eq
  -- Step 2: Use K.IsLE 0, hom_ext_singleFunctor_of_isLE, and faithfulness of nativeZariskiModuleLift.
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE K 0 hK
    (SheafOfModules.unit S.ringCatSheaf) ?_
  have : F.Faithful := (nativeZariskiModuleLift_full_and_faithful S).2
  apply F.map_injective
  let e := Functor.mapDerivedCategoryCompHomologyFunctorIso F 0
  have hnat : ∀ f : K ⟶ Scheme.Modules.derivedStructureSheaf S,
      F.map ((DerivedCategory.homologyFunctor S.Modules 0).map f) =
        e.inv.app K ≫
          (DerivedCategory.homologyFunctor _ 0).map ((nativeZariskiDerivedLift S).map f) ≫
          e.hom.app (Scheme.Modules.derivedStructureSheaf S) := by
    intro f
    have hf := e.hom.naturality f
    change (DerivedCategory.homologyFunctor _ 0).map ((nativeZariskiDerivedLift S).map f) ≫
        e.hom.app (Scheme.Modules.derivedStructureSheaf S) =
      e.hom.app K ≫ F.map ((DerivedCategory.homologyFunctor S.Modules 0).map f) at hf
    rw [hf, Iso.inv_hom_id_app_assoc]
  rw [hnat α, hnat β, hlift]

end HodgeAtoms
