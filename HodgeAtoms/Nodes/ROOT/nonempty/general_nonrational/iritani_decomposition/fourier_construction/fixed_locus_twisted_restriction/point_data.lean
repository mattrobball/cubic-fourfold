module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.convex_vanishing
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_acyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.geometric_fibre.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_iso_of_point_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.tangent_etale_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_zariski_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

namespace HodgeAtoms

open Stack
attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry Opposite AlgebraicTopology.Singular
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
set_option quotPrecheck false in
local notation "Pt₀" => (⟨schemeStack ℂₛ, 𝟙 (schemeStack ℂₛ).toSchPseudofunctor⟩ : StackOver ℂₛ)

/-- At a stable map along which the pullback of the tangent bundle has no first cohomology, the
relative stable-map obstruction theory over the prestable curve stack has no homology in degree
minus one. -/
@[blueprint "HodgeAtoms.stableMap_point_relativeObstruction_negOne_isZero"]
theorem stableMap_point_relativeObstruction_negOne_isZero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) g q
      (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
      (twoFibreProductComm g q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
    (p : StackOver.Hom Pt₀ (stableMapDMRealization Y n β))
    (h : ∀ x : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 ℂₛ))⟩,
      Nonempty ((p.left.app ⟨op ℂₛ⟩).toFunctor.obj ⟨⟨𝟙 ℂₛ⟩⟩ ≅
        (inclFibre (F := letI := degreeStableMapProperty_isClosed Y n β
          (degreeStableMapProperty Y n β).fullsubcategory) ℂₛ (𝟙 ℂₛ)).obj x) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (x.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 ℂₛ))).obj Tan.obj) 1)) :
    IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback p.left D.hM (schemeStack_isDeligneMumford ℂₛ)).obj
        (DerivedCategory.Q.obj D.pot.resolution))) := by
  let M := (stableMapDMRealization Y n β).X
  let U := twoFibreProductStack g q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst g q
  let Y' := schemeStack Y.scheme
  let hYdm := schemeStack_isDeligneMumford Y.scheme
  let hSdm := schemeStack_isDeligneMumford ℂₛ
  -- the universal curve
  obtain ⟨hProper, hFlatFP⟩ := nodalSchemeCharts_proper_flat_fp π D.hU D.hM D.hc
  have hFibre := universalStableMapLift_genusZeroFibres Y n β g q D.hM D.hU D.h D.F D.valid.1
    D.hc
  let Uc : StableMapUniversalCurve Y n β :=
    ⟨B, C, g, q, D.h, D.F, D.valid.1, D.hU, hProper, hFlatFP, hFibre⟩
  have hFibre2 : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
      ∃ (Rk : SpaceRep π s) (Dk : Scheme.{0}) (dk : Dk ⟶ Spec (.of k))
        (e : Rk.space ≅ yoneda.obj Dk),
        e.hom ≫ yoneda.map dk = Rk.toBase ∧ IsProper dk ∧
          topologicalKrullDim Dk ≤ 1 ∧
          Limits.IsZero ((Scheme.Modules.cohomologyFunctor Dk 1).obj
            (SheafOfModules.unit Dk.ringCatSheaf)) :=
    universalCurvePushforwardResolution_fibre Y n β Uc
  -- the tangent bundle of the target and a resolution of it
  obtain ⟨S, hS, hV, hA, hB, ⟨genA, genB, hgenA, hgenB⟩, ⟨eres⟩⟩ :=
    exists_tangent_etale_resolution Y hYdm hSdm
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hSdm hYdm).structureMap).1
  obtain ⟨⟨eSingle⟩, hTY⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hYdm
    hSdm
  let : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.over.hom⟩
  have : Smooth Y.structureMap := Y.smooth
  have : Smooth (Y.over.left ↘ Spec (.of ℂ)) := by
    change Smooth Y.structureMap
    infer_instance
  let cotangent := FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.over.left
  let E₀ : FiniteLocallyFreeSheaf Y.scheme := FiniteLocallyFreeSheaf.dual cotangent
  obtain ⟨eZ⟩ := smoothTargetTangentZariskiModel (R := ℂ) Y.structureMap hYdm hSdm
  have hobj : E₀.obj =
      (ihom (Y.over.left.relativeDifferentials ℂ)).obj (𝟙_ Y.over.left.Modules) := by
    dsimp only [E₀, cotangent]
    rw [FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    rfl
  have eV : (normalChartEtaleModule Y.scheme).obj E₀.obj ≅ S.X₁ :=
    eqToIso (congrArg (normalChartEtaleModule Y.scheme).obj hobj) ≪≫ eZ ≪≫
      (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).preimageIso
        (eSingle ≪≫ eres.symm)
  -- the stable map at the point
  have pd : ∀ ρ : StackInGroupoids.Hom U M, ρ = π →
      ∃ (R0 : SpaceRep ρ p.left) (D0 : Scheme.{0}) (d0 : D0 ⟶ ℂₛ)
        (e0 : R0.space ≅ yoneda.obj D0) (f0 : D0 ⟶ Y.scheme),
        IsProper d0 ∧ e0.hom ≫ yoneda.map d0 = R0.toBase ∧
        Nonempty ((HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
              (schemeStack D0).toSchPseudofunctor ⟶
                CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space) ≫
            R0.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{1, 0} ρ p.left ≫ D.F ≅
          HodgeAtoms.schemeStackMap f0) ∧
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback f0).obj E₀.obj) 1) := by
    intro ρ hρ
    subst ρ
    let z : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op ℂₛ⟩ :=
      (schemePointObject p.left).fiber
    have hstr : (stableMapDMRealization Y n β).str z = 𝟙 ℂₛ :=
      (StackOver.Hom.str_app p ℂₛ _).trans rfl
    obtain ⟨v, hv⟩ :=
      (((stableMapDMRealization_properties.{0} Y n β).1 ℂₛ (𝟙 ℂₛ)).2 z).mp hstr
    let ξ := v.obj
    obtain ⟨Rel, ex, uniq, congr, inj, res, surj, hov, ev⟩ :=
      exists_pointRelation_of_geometricPoint Y n β Uc ℂ (𝟙 ℂₛ) ξ p.left v rfl hv
    obtain ⟨R, _⟩ := Uc.geometricFibre ℂ p.left
    let d : ξ.of.obj.curve.total ⟶ ℂₛ := ξ.of.obj.curve.toBase
    let f0 : ξ.of.obj.curve.total ⟶ Y.scheme :=
      ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 ℂₛ)
    obtain ⟨i, _, hi⟩ :=
      R.exists_iso_yoneda_of_pointRelation d Rel ex uniq congr inj res surj hov
    have hd : IsProper d := by
      have := ξ.of.obj.curve.prestableFamily
      exact this.toIsProper
    have he0 : i.hom ≫ yoneda.map d = R.toBase := by
      ext W r
      obtain ⟨W⟩ := W
      refine (hov _ _ _ (hi _ r)).trans ?_
      rw [SpaceRep.objOf_eq]
      rfl
    refine ⟨R, _, d, i, f0, hd, he0, ?_, ?_⟩
    · have hinv (W : Scheme.{0}) (l : W ⟶ ξ.of.obj.curve.total) :
          i.hom.app (op W) (i.inv.app (op W) l) = l := by
        change (i.inv.app (op W) ≫ i.hom.app (op W)) l = l
        rw [i.inv_hom_id_app]
        rfl
      refine ⟨eqToIso (schemeStackHom_eq_of_obj_eq _ _ fun W l => ?_)⟩
      have he : (R.bicategoricalEquivalence.hom.app ⟨op W⟩).toFunctor.obj
          ⟨⟨i.inv.app (op W) l⟩⟩ = R.objOf (i.inv.app (op W) l) := by
        rw [SpaceRep.objOf_eq]
        exact R.bicategoricalEquivalence_hom_app_obj (op W) ⟨⟨i.inv.app (op W) l⟩⟩
      change ((D.F.app ⟨op W⟩).toFunctor.obj ((R.bicategoricalEquivalence.hom.app ⟨op W⟩).toFunctor.obj
        ⟨⟨i.inv.app (op W) l⟩⟩).fst).down.as = l ≫ f0
      rw [he]
      refine (ev _ _ _ (hi _ (i.inv.app (op W) l))).symm.trans ?_
      rw [hinv]
      rfl
    · obtain ⟨eR, _⟩ := exists_iso_relativeDifferentials (R := ℂ) Y.over.left Y.structureMap rfl
      refine h v ⟨eqToIso hv.symm⟩ E₀ ⟨?_⟩
      have eD : E₀.dual.obj ≅ cotangent.obj :=
        (ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalNatIso.app cotangent).symm
      exact eD ≪≫ eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ Y.over.left) ≪≫
        eR.symm ≪≫ Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso Y.structureMap
  -- fibre acyclicity of the family over the point
  let π' : StackOver.Hom (StackOver.mk U (π.vcomp (stableMapDMRealization Y n β).toBase))
      (stableMapDMRealization Y n β) := StackOver.Hom.mk' π (fun T x => rfl)
  have hπ' : π'.left = π := StackOver.Hom.toStrongTrans_mk' _ _
  obtain ⟨R0, D0, d0, e0, f0, hd0, he0, ⟨cell⟩, hvan⟩ := pd π'.left hπ'
  have hac : StackFibreAcyclic (pulledFamily (B := Pt₀) π' p.left)
      (dmStackFibreProduct_isDeligneMumford π'.left p.left D.hU D.hM hSdm) hSdm
      ((Sheaf.modulePullback (Ret[U]) (Ret[(pulledSource (B := Pt₀) π' p.left).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π'.left p.left) D.hU
          (dmStackFibreProduct_isDeligneMumford π'.left p.left D.hU D.hM hSdm))).obj
        ((Sheaf.modulePullback (Ret[Y']) (Ret[U])
          (inducedEtaleRingedToposMorphism D.F hYdm D.hU)).obj S.X₁)) := by
    let ι0 : StackInGroupoids.Hom (schemeStack D0) U :=
      (HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
          (schemeStack D0).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space) ≫
        R0.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π'.left p.left
    let hD0dm := schemeStack_isDeligneMumford D0
    have cell' := Bicategory.associator
        (HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
          (schemeStack D0).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space)
        (R0.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0} π'.left p.left) D.F ≪≫
      Bicategory.whiskerLeftIso
        (HodgeAtoms.Stack.ofPresheafHom e0.symm.hom :
          (schemeStack D0).toSchPseudofunctor ⟶
            CategoryTheory.Pseudofunctor.ofPresheaf.{1} R0.space)
        (Bicategory.associator R0.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π'.left p.left) D.F) ≪≫ cell
    have eN0 := (normalChartEtaleModulePullbackComparison f0).app E₀.obj ≪≫
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f0)
        hYdm hD0dm)).mapIso eV ≪≫
      (etaleModuleTwoIso cell'.symm hYdm hD0dm).app S.X₁ ≪≫
      (etaleModuleCompIso D.F ι0 hYdm D.hU hD0dm).app S.X₁
    have := hd0
    exact stackFibreAcyclic_pulledFamily_of_point π' D.hU D.hM hSdm _ p.left R0 D0 d0 e0 he0
      _ (isFiniteLocallyFree_schemePullback f0 E₀.property) eN0 hvan
  -- the index complex and its dual
  have hP : IsProperStack π'.left := by
    rw [hπ']
    exact hProper
  have hQ : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      π'.left := by
    rw [hπ']
    exact hFlatFP
  have hF2 : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
      ∃ (Rk : SpaceRep π'.left s) (Dk : Scheme.{0}) (dk : Dk ⟶ Spec (.of k))
        (e : Rk.space ≅ yoneda.obj Dk),
        e.hom ≫ yoneda.map dk = Rk.toBase ∧ IsProper dk ∧
          topologicalKrullDim Dk ≤ 1 ∧
          Limits.IsZero ((Scheme.Modules.cohomologyFunctor Dk 1).obj
            (SheafOfModules.unit Dk.ringCatSheaf)) := by
    rw [hπ']
    exact hFibre2
  obtain ⟨⟨Dc, hD0, hDfree, ⟨eKD⟩⟩, W, hW, ⟨eW⟩⟩ :=
    exists_index_bundle_of_fibreAcyclic (Y := Over.mk Y.structureMap) π' D.F D.hU D.hM hP hQ hF2
      S hS hV hA hB genA hgenA genB hgenB p.left hSdm hac
  have hz := isZero_homology_pullback_dual_of_bundle p.left D.hM hSdm _ Dc hD0 hDfree eKD W hW eW
  -- the resolution is the dual of the index complex
  have hOSC := (stableMapObstructionComplexWith_iff ..).mp D.valid.2.2.2.2.2
  obtain ⟨-, ⟨eRel⟩, -, _hbc, _hproj, _hPres, eED, _hcomm⟩ := hOSC
  let := (derivedSheafMonoidalClosed (Ret[M])).some
  have := singlePullbackIsIsoOfFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism D.F hYdm D.hU) S.X₁ hV
  have eQ := eED ≪≫ eRel ≪≫
    eqToIso (relativeMapObstructionComplex_eq D.F π hYdm D.hU D.hM Ω)
  have eK : (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π'.left D.hM D.hU)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
          ((Sheaf.modulePullback (Ret[Y']) (Ret[U])
            (inducedEtaleRingedToposMorphism D.F hYdm D.hU)).obj S.X₁)) ≅ ?_ := by
    rw [hπ']
    exact (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)).mapIso
      (((asIso (ringedToposSinglePullbackComparison
          (inducedEtaleRingedToposMorphism D.F hYdm D.hU) 0 S.X₁)).symm ≪≫
        eqToIso (by rw [dmStackDerivedPullback_eq D.F hYdm D.hU])) ≪≫
        (dmStackDerivedPullback D.F hYdm D.hU).mapIso eres)
  exact hz.of_iso ((DerivedCategory.homologyFunctor _ (-1)).mapIso
    ((dmStackDerivedPullback p.left D.hM hSdm).mapIso
      (eQ ≪≫ ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[M])).mapIso eK.op)))

end HodgeAtoms
