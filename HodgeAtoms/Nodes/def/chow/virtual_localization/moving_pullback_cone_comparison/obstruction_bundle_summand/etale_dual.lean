module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.etale_sections_pairing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.perfect_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame_at_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_global_sections_pointwise_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_bidual

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- On the small étale site, the module of the dual of a bundle is the dual of the
module of the bundle. -/
theorem coneSpecialization_etalePairing {Z : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (N : StackFiniteLocallyFreeModule Z) :
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom
    ∃ d : R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅
        (R.obj (stackFiniteLocallyFree_toEtale N)).dual,
    ∃ q : ∀ U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor,
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U) →
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U) → globalFunctions U.V.obj,
      (∀ (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
          (S : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
          (T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)) (j : U.V.obj.Elements),
        let y := etaleElemToCoGroth U j
        let s := S.1 j
        let t := T.1 j
        (q U S T).1 j = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (((N.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))) ⊗ₘ
        (((stackFiniteLocallyFree_dual N).pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app ((stackFiniteLocallyFree_dual N).pullback y).obj).val.app (op ⊤)
          (((stackFiniteLocallyFree_dual N).pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)))) ≫ flfEval (N.pullback y))) ∧
      ∀ (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
        (S : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
        (T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)),
        evaluateSheafDualSection (structureSheafCommRing Z.toSchPseudofunctor)
          (R.obj (stackFiniteLocallyFree_toEtale N)) U
          (stackFiniteLocallyFree_toEtaleSection N (op U) T)
          (d.hom.val.app (op U)
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op U) S)) =
        ((toSheafify (etaleTopology Z.toSchPseudofunctor) (structurePresheaf Z.toSchPseudofunctor)).app
          (op U)).hom (q U S T) := by
  intro R
  classical
  let J := etaleTopology Z.toSchPseudofunctor
  let C := structureSheafCommRing Z.toSchPseudofunctor
  let R₀ := structurePresheaf Z.toSchPseudofunctor
  let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom
  obtain ⟨q, hq, qa, qa', qs, qs', qn, qb⟩ := exists_dual_etale_sections_pairing_eval N
  -- the functions on an étale object are the sections of the structure sheaf
  have hr : Presheaf.IsSheaf J (R₀ ⋙ forget₂ CommRingCat RingCat) := structurePresheaf_isSheaf Z
  have hc : Presheaf.IsSheaf J R₀ :=
    Presheaf.isSheaf_of_isSheaf_comp J _ (forget₂ CommRingCat RingCat) hr
  let α (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
      globalFunctions U.V.obj →+* C.obj.obj (op U) := ((toSheafify J R₀).app (op U)).hom
  have hα (U) : Function.Bijective (α U) := by
    have : IsIso (toSheafify J R₀) := isIso_toSheafify J hc
    exact ConcreteCategory.bijective_of_isIso ((toSheafify J R₀).app (op U))
  have hαn {U V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor} (f : V ⟶ U)
      (r : globalFunctions U.V.obj) :
      α V (globalFunctionsMap f.φ.hom r) = C.obj.map f.op (α U r) :=
    congrArg (fun k => k.hom r) ((toSheafify J R₀).naturality f.op)
  have hαc (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (r : globalFunctions U.V.obj) :
      ((structureSheafComparison Z).hom.hom.app (op U)).hom (α U r) =
        ((toSheafify J (R₀ ⋙ forget₂ CommRingCat RingCat)).app (op U)).hom r := by
    have h := structureSheafComparison_hom_inv_app_apply hZ hr hc U (α U r)
    have h1 : (isoSheafify J hc).inv.app (op U) (α U r) = r :=
      congrArg (fun k => (k.app (op U)).hom r) (isoSheafify J hc).hom_inv_id
    have h2 := congrArg (fun z => ((isoSheafify J hr).hom.app (op U)).hom z) (h.trans h1)
    refine Eq.trans ?_ h2
    exact (congrArg (fun k => (k.app (op U)).hom
      (((structureSheafComparison Z).hom.hom.app (op U)).hom (α U r)))
      (isoSheafify J hr).inv_hom_id).symm
  -- the étale module of a bundle has the compatible sections as its sections
  let θ (F : StackFiniteLocallyFreeModule Z) (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier U) ≃+
        ↥((toComm.obj (stackFiniteLocallyFree_toEtale F)).val.obj (op U)) :=
    { Equiv.ofBijective (stackFiniteLocallyFree_toEtaleSection F (op U))
        (stackFiniteLocallyFree_toEtaleSection_bijective F (op U)) with
      map_add' := stackFiniteLocallyFree_toEtaleSection_add F (op U) }
  have θs (F : StackFiniteLocallyFreeModule Z) (U) (r : globalFunctions U.V.obj) (s) :
      θ F U (r • s) = α U r • θ F U s := by
    refine (stackFiniteLocallyFree_toEtaleSection_smul F (op U) r s).trans ?_
    exact congrArg (fun z : ↥((structureSheaf Z.toSchPseudofunctor).obj.obj (op U)) =>
      z • stackFiniteLocallyFree_toEtaleSection F (op U) s) (hαc U r).symm
  have θn (F : StackFiniteLocallyFreeModule Z)
      {U V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor} (f : V ⟶ U) (s) :
      θ F V (etaleGlobalSectionsRestrict F.carrier f s) =
        (toComm.obj (stackFiniteLocallyFree_toEtale F)).val.map f.op (θ F U s) :=
    stackFiniteLocallyFree_toEtaleSection_naturality F f.op s
  have θs' (F : StackFiniteLocallyFreeModule Z) (U) (r : globalFunctions U.V.obj) (x) :
      (θ F U).symm (α U r • x) = r • (θ F U).symm x := by
    apply (θ F U).injective
    rw [θs, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have θn' (F : StackFiniteLocallyFreeModule Z)
      {U V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor} (f : V ⟶ U) (x) :
      (θ F V).symm ((toComm.obj (stackFiniteLocallyFree_toEtale F)).val.map f.op x) =
        etaleGlobalSectionsRestrict F.carrier f ((θ F U).symm x) := by
    apply (θ F V).injective
    rw [θn, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let D := stackFiniteLocallyFree_dual N
  let v (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
      (s : ↥((toComm.obj (stackFiniteLocallyFree_toEtale D)).val.obj (op U)))
      (x : ↥((toComm.obj (stackFiniteLocallyFree_toEtale N)).val.obj (op U))) : ↥(C.obj.obj (op U)) :=
    α U (q U ((θ D U).symm s) ((θ N U).symm x))
  let b (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
      (s : ↥((toComm.obj (stackFiniteLocallyFree_toEtale D)).val.obj (op U))) :
      (toComm.obj (stackFiniteLocallyFree_toEtale N)).val.obj (op U) ⟶
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf C)).val.obj (op U) :=
    ModuleCat.ofHom
      (X := ↥((toComm.obj (stackFiniteLocallyFree_toEtale N)).val.obj (op U)))
      (Y := ↥((SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf C)).val.obj (op U)))
      { toFun := v U s
        map_add' := fun x y => by
          change α U _ = α U _ + α U _
          rw [map_add, qa', map_add]
        map_smul' := fun r x => by
          obtain ⟨r, rfl⟩ := (hα U).2 r
          change α U _ = α U r * α U _
          rw [θs', qs', map_mul] }
  -- the frames of the bundle on the charts of an atlas
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hZ.exists_etale_atlas
  let E := N.pullback (schemePointObject p₀)
  obtain ⟨𝒱, h𝒱⟩ :=
    (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  let X : ULift.{1, 0} 𝒱.I₀ → AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    fun j => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j.down) (𝒱.f j.down) (𝒱.map_prop j.down)
  have hX : J.CoversTop X :=
    atlas_open_charts_coversTop hZ U₀ p₀ hEt₀ hSurj₀ (ULift.{1, 0} 𝒱.I₀) (fun j => 𝒱.X j.down)
      (fun j => 𝒱.f j.down) (fun j => 𝒱.map_prop j.down) (fun t => by
        obtain ⟨i, w, hw⟩ := 𝒱.exists_eq t
        exact ⟨ULift.up i, w, hw⟩)
  let M := toComm.obj (stackFiniteLocallyFree_toEtale N)
  let L := toComm.obj (stackFiniteLocallyFree_toEtale D)
  let O := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf C)
  suffices h : ∃ e : L ≅ (ihom M).obj O, ∀ (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
      (s : L.val.obj (op V)) (x : M.val.obj (op V)),
      (M.ihomObjEquiv O V (e.hom.val.app (op V) s)).val.app (op (Over.mk (𝟙 V))) x = b V s x by
    obtain ⟨e,he⟩ := h
    refine ⟨e,q,hq,?_⟩
    intro U S T
    refine (evaluateSheafDualSection_eq M U _ _).trans
      ((he U (θ D U S) (θ N U T)).trans ?_)
    change α U (q U ((θ D U).symm (θ D U S)) ((θ N U).symm (θ N U T))) = α U (q U S T)
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine iso_ihom_of_section_pairing_eval C (toComm.obj (stackFiniteLocallyFree_toEtale N))
    (toComm.obj (stackFiniteLocallyFree_toEtale D))
    (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf C)) b ?_ ?_ ?_ X hX ?_
  · intro U s t x
    change α U _ = α U _ + α U _
    rw [map_add, qa, map_add]
  · intro U r s x
    obtain ⟨r, rfl⟩ := (hα U).2 r
    change α U _ = α U r * α U _
    rw [θs', qs, map_mul]
  · intro U V f s x
    refine Eq.trans ?_ (hαn f _)
    change α V _ = α V _
    rw [θn', θn', qn]
  · intro i
    obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 i.down
    have : Finite I := hI
    let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f i.down)).obj E).obj ≅
        (FiniteLocallyFreeSheaf.free (𝒱.X i.down) I).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ e ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm
    obtain ⟨m, hm⟩ := sections_from_frame_at_point N (Nat.card I) U₀ p₀ hEt₀ (𝒱.X i.down)
      (𝒱.f i.down) (𝒱.map_prop i.down) I hI (Finite.equivFin I) ⟨ObjectProperty.isoMk _ e'⟩
    refine ⟨Nat.card I, fun k => θ N (X i) (m k), fun V f => ?_⟩
    let t := fun k => etaleGlobalSectionsRestrict N.carrier f (m k)
    have ht : ∀ j : V.V.obj.Elements,
        (∃ (I : Type) (_ : Finite I),
          Nonempty ((N.pullback (etaleElemToCoGroth V j)).obj ≅ SheafOfModules.free I)) ∧
        ∃ b : Module.Basis (Fin (Nat.card I))
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj
              (op (etaleElemToCoGroth V j)))
          (N.carrier.val.obj (op (etaleElemToCoGroth V j))), ∀ k, b k = (t k).1 j := by
      intro j
      let j' := (NatTrans.mapElements f.φ.hom).obj j
      let ψ := etaleSiteHomToCoGroth f j
      obtain ⟨b₀, hb₀, ⟨tr⟩⟩ := hm j'
      obtain ⟨b₁, hb₁⟩ := sections_from_frame_transport N (Nat.card I) U₀ p₀ hEt₀ (𝒱.X i.down)
        (𝒱.f i.down) (𝒱.map_prop i.down) j' ⟨tr⟩ _ ψ b₀
      refine ⟨⟨ULift (Fin (Nat.card I)), inferInstance, ⟨?_⟩⟩, b₁, fun k =>
        (hb₁ k).trans (congrArg _ (hb₀ k))⟩
      exact (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
          ((stackFiniteLocallyFree_trans N ψ).symm ≪≫
            (FiniteLocallyFreeSheaf.pullback ψ.base).mapIso tr) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫
        (Scheme.Modules.pullback ψ.base).mapIso (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)) ≪≫
        SheafOfModules.pullbackObjFreeIso ψ.base.toRingCatSheafHom _
    have hcomb := etaleGlobalSections_combination_bijective N V t (fun j => (ht j).2)
    have hperf := qb V t ht
    constructor
    · intro x
      obtain ⟨c, hc'⟩ := hcomb.2 ((θ N V).symm x)
      refine ⟨fun k => α V (c k), ?_⟩
      have h1 : θ N V (∑ k, c k • t k) = x :=
        (congrArg (θ N V) hc').trans ((θ N V).apply_symm_apply x)
      have h2 : θ N V (∑ k, c k • t k) = ∑ k, θ N V (c k • t k) :=
        map_sum (θ N V).toAddMonoidHom (fun k => c k • t k) Finset.univ
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h2.symm.trans h1)
      exact ((θs N V (c k) (t k)).trans (congrArg (α V (c k) • ·) (θn N f (m k)))).symm
    · let a : (Fin (Nat.card I) → globalFunctions V.V.obj) ≃
          (Fin (Nat.card I) → ↥(C.obj.obj (op V))) :=
        Equiv.piCongrRight fun _ => Equiv.ofBijective (α V) (hα V)
      have h1 := a.bijective.comp (hperf.comp (θ D V).symm.bijective)
      have h2 : (fun s : ↥((toComm.obj (stackFiniteLocallyFree_toEtale D)).val.obj (op V)) =>
          fun k => v V s ((toComm.obj (stackFiniteLocallyFree_toEtale N)).val.map f.op
            (θ N (X i) (m k)))) =
          a ∘ (fun s => fun k => q V s (t k)) ∘ (θ D V).symm := by
        funext s k
        change α V (q V _ ((θ N V).symm _)) = α V (q V _ (t k))
        rw [θn', AddEquiv.symm_apply_apply]
      exact h2.symm ▸ h1

theorem stackFiniteLocallyFree_toEtale_dual_iso_of_isDeligneMumford {Z : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (N : StackFiniteLocallyFreeModule Z) :
    Nonempty ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅
      SheafOfModules.dual.{1} ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale N))) := by
  obtain ⟨d,-⟩ := coneSpecialization_etalePairing hZ N
  exact ⟨d⟩


/-- If the étale module of the dual of a bundle `N` is `P`, then the étale module of `N` is the dual
of `P`. -/
theorem stackFiniteLocallyFree_toEtale_iso_dual {Z : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (N : StackFiniteLocallyFreeModule Z)
    {P : DifferentialStackModules Z}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual) := by
  obtain ⟨b⟩ := stackFiniteLocallyFree_bidual_toEtale_nonempty_iso N
  obtain ⟨d⟩ := stackFiniteLocallyFree_toEtale_dual_iso_of_isDeligneMumford hZ
    (stackFiniteLocallyFree_dual N)
  exact ⟨(SheafOfModules.restrictScalars (structureSheafComparison Z).hom).mapIso b.symm ≪≫ d ≪≫
    asIso ((MonoidalClosed.pre ε.inv).app (SheafOfModules.unit
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))))⟩

end HodgeAtoms.Stack
