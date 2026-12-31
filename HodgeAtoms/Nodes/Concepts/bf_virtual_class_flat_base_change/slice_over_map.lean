module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pullback of modules along an étale morphism `f : Z' ⟶ Z` between étale charts of a
Deligne–Mumford stack `X` commutes with the chart-slice module comparison `normalChartSliceModules`
and restriction along `Over.map f`. -/
theorem chartSlice_overMap_iso {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {Z' Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : Z' ⟶ Z) :
    let g := algebraicSpaceStackMap (EtaleSiteHom.φ f)
    let hZ := algebraicSpace_isDeligneMumford Z.V
    let hZ' := algebraicSpace_isDeligneMumford Z'.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    Nonempty (normalChartSliceModules hX Z ⋙
        Sheaf.modulePullback (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace Z'.V).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hZ hZ') ≅
      SheafOfModules.overMap.{u + 1} (ringCatSheaf R) f ⋙ normalChartSliceModules hX Z') := by
  intro g hZ hZ' R
  let Y := ofAlgSpace Z.V
  let Y' := ofAlgSpace Z'.V
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology Y.toSchPseudofunctor
  let K' := etaleTopology Y'.toSchPseudofunctor
  have hg : IsRepresentableWith (HoldsViaSome @Etale) g :=
    (isEtaleSpaceHom_iff (EtaleSiteHom.φ f)).1 (etaleSiteHom_isEtale X hX f)
  let Fg : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    etalePostcompFunctor g hg
  let FZ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor ⥤ Over Z :=
    sliceChartFunctor hX Z
  let FZ' : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor ⥤ Over Z' :=
    sliceChartFunctor hX Z'
  have : Fg.IsContinuous K' K := etalePostcomp_isContinuous hZ hZ' g hg
  have := sliceChartDense hX Z
  have := sliceChartDense hX Z'
  have : (Fg ⋙ FZ).IsContinuous K' (J.over Z) :=
    Functor.isContinuous_comp Fg FZ K' K (J.over Z)
  have : (FZ' ⋙ Over.map f).IsContinuous K' (J.over Z) :=
    Functor.isContinuous_comp FZ' (Over.map f) K' (J.over Z') (J.over Z)
  -- Step 1: underlying space compatibility of `sliceMap` with `etalePostcompFunctor`.
  have hSliceMap : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      eqToHom (etalePostcompFunctor_obj_underlying g hg Q).symm ≫ sliceMap (Fg.obj Q) =
        sliceMap Q ≫ EtaleSiteHom.φ f := by
    intro Q
    have hEq : ∀ {A B : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (h : A = B),
        eqToHom (congrArg AlgebraicSpaceEtaleObject.V h) ≫ sliceMap B = sliceMap A := by
      rintro A _ rfl
      exact Category.id_comp _
    have hObj : Fg.obj Q =
        (⟨Q.V, Q.v.vcomp g, compositionRepresentableEtale Q.v g Q.isEtale hg⟩ :
          AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
      etalePostcompFunctor_obj g hg Q
    refine (hEq hObj.symm).trans ?_
    apply ObjectProperty.hom_ext
    ext T x
    rfl
  -- Step 2: lift the identity on underlying spaces to a natural isomorphism
  -- `FZ' ⋙ Over.map f ≅ Fg ⋙ FZ`.
  have hLift : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      ∃ ℓ : sliceChartObj Z' Q ⟶ sliceChartObj Z (Fg.obj Q),
        EtaleSiteHom.φ ℓ = eqToHom (etalePostcompFunctor_obj_underlying g hg Q).symm ∧
        ℓ ≫ sliceChartArrow hX Z (Fg.obj Q) = sliceChartArrow hX Z' Q ≫ f := by
    intro Q
    exact etaleSite_overLift (sliceChartArrow hX Z' Q ≫ f) (sliceChartArrow hX Z (Fg.obj Q))
      (eqToHom (etalePostcompFunctor_obj_underlying g hg Q).symm)
      (by
        change eqToHom (etalePostcompFunctor_obj_underlying g hg Q).symm ≫
            sliceMap (Fg.obj Q) = sliceMap Q ≫ EtaleSiteHom.φ f
        exact hSliceMap Q)
  let ℓ : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      sliceChartObj Z' Q ⟶ sliceChartObj Z (Fg.obj Q) :=
    fun Q => (hLift Q).choose
  have hℓ_φ : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      EtaleSiteHom.φ (ℓ Q) = eqToHom (etalePostcompFunctor_obj_underlying g hg Q).symm :=
    fun Q => (hLift Q).choose_spec.1
  have hℓ_tri : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      ℓ Q ≫ sliceChartArrow hX Z (Fg.obj Q) = sliceChartArrow hX Z' Q ≫ f :=
    fun Q => (hLift Q).choose_spec.2
  have hℓ_iso : ∀ Q : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor, IsIso (ℓ Q) := by
    intro Q
    have : IsIso (EtaleSiteHom.φ (ℓ Q)) := by
      rw [hℓ_φ Q]
      exact (eqToIso (etalePostcompFunctor_obj_underlying g hg Q).symm).isIso_hom
    exact etaleSiteHom_isIso_of_underlying_isIso (ℓ Q)
  have hUniq : ∀ {A B C : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {a b : A ⟶ B} (h : B ⟶ C),
      EtaleSiteHom.φ a = EtaleSiteHom.φ b → a ≫ h = b ≫ h → a = b := by
    intro A B C a b h hφ hcomp
    refine EtaleSiteHom.ext_α hφ (fun T x => ?_)
    have hα_comp : (EtaleSiteHom.α (a ≫ h) T x).hom ≍ (EtaleSiteHom.α (b ≫ h) T x).hom := by
      rw [hcomp]
    have hL : (EtaleSiteHom.α (a ≫ h) T x).hom =
        (EtaleSiteHom.α a T x).hom ≫
          (EtaleSiteHom.α h T ((EtaleSiteHom.φ a).hom.app T x)).hom :=
      EtaleSiteHom.comp_α_hom a h T x
    have hR : (EtaleSiteHom.α (b ≫ h) T x).hom =
        (EtaleSiteHom.α b T x).hom ≫
          (EtaleSiteHom.α h T ((EtaleSiteHom.φ b).hom.app T x)).hom :=
      EtaleSiteHom.comp_α_hom b h T x
    have hy : (EtaleSiteHom.φ a).hom.app T x = (EtaleSiteHom.φ b).hom.app T x :=
      congrArg (fun m : A.V ⟶ B.V => m.hom.app T x) hφ
    have hCancel : ∀ {y₁ y₂ : B.V.obj.obj T} (hy : y₁ = y₂)
        (u₁ : (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁)))
        (u₂ : (A.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
          (B.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₂))),
        u₁ ≫ (EtaleSiteHom.α h T y₁).hom ≍ u₂ ≫ (EtaleSiteHom.α h T y₂).hom → u₁ ≍ u₂ := by
      rintro y₁ _ rfl u₁ u₂ heq
      exact heq_of_eq ((cancel_mono (EtaleSiteHom.α h T y₁).hom).1 (eq_of_heq heq))
    exact hCancel hy _ _ (by rw [← hL, ← hR]; exact hα_comp)
  have hCompEqToHom : ∀ {A₁ A₂ B₁ B₂ : AlgSpace.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (u : A₁ ⟶ B₁) (v : A₂ ⟶ B₂), HEq v u → u ≫ eqToHom hB = eqToHom hA ≫ v := by
    rintro A₁ _ B₁ _ rfl rfl u v h
    cases h
    simp
  let e : FZ' ⋙ Over.map f ≅ Fg ⋙ FZ :=
    NatIso.ofComponents
      (fun Q =>
        Over.isoMk (@asIso _ _ _ _ (ℓ Q) (hℓ_iso Q)) (hℓ_tri Q))
      (fun {Q₁ Q₂} u => by
        apply Over.OverMorphism.ext
        change sliceChartMorphism hX Z' u ≫ ℓ Q₂ = ℓ Q₁ ≫ sliceChartMorphism hX Z (Fg.map u)
        refine hUniq (sliceChartArrow hX Z (Fg.obj Q₂)) ?_ ?_
        · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ, hℓ_φ Q₁, hℓ_φ Q₂]
          change EtaleSiteHom.φ u ≫
              eqToHom (etalePostcompFunctor_obj_underlying g hg Q₂).symm =
            eqToHom (etalePostcompFunctor_obj_underlying g hg Q₁).symm ≫
              EtaleSiteHom.φ (Fg.map u)
          exact hCompEqToHom
            (etalePostcompFunctor_obj_underlying g hg Q₁).symm
            (etalePostcompFunctor_obj_underlying g hg Q₂).symm
            (EtaleSiteHom.φ u) (EtaleSiteHom.φ (Fg.map u))
            (etalePostcompFunctor_map_φ g hg u)
        · rw [Category.assoc, hℓ_tri Q₂, ← Category.assoc, sliceChartTriangle hX Z' u,
            Category.assoc, sliceChartTriangle hX Z (Fg.map u), hℓ_tri Q₁])
  -- Step 3: compare the two composite ring-sheaf morphisms via `toSheafify`.
  let φg : ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor) ⟶
      (Fg.sheafPushforwardContinuous RingCat.{u + 1} K' K).obj
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) :=
    (etalePostcompRingCatIso hZ hZ' g hg).hom
  let ψZ : ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor) ⟶
      (FZ.sheafPushforwardContinuous RingCat.{u + 1} K (J.over Z)).obj
        (ringCatSheaf (R.over Z)) :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX Z).inv
  let ψZ' : ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor) ⟶
      (FZ'.sheafPushforwardContinuous RingCat.{u + 1} K' (J.over Z')).obj
        (ringCatSheaf (R.over Z')) :=
    (sheafCompose K' (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hX Z').inv
  let ψf : (ringCatSheaf R).over Z' ⟶
      ((Over.map f).sheafPushforwardContinuous RingCat.{u + 1} (J.over Z') (J.over Z)).obj
        ((ringCatSheaf R).over Z) :=
    (Sheaf.pushforwardOverMapIso (ringCatSheaf R) f).inv
  let τ₁ : ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor) ⟶
      ((Fg ⋙ FZ).sheafPushforwardContinuous RingCat.{u + 1} K' (J.over Z)).obj
        (ringCatSheaf (R.over Z)) :=
    φg ≫ (Fg.sheafPushforwardContinuous RingCat.{u + 1} K' K).map ψZ
  let τ₂ : ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor) ⟶
      ((FZ' ⋙ Over.map f).sheafPushforwardContinuous RingCat.{u + 1} K' (J.over Z)).obj
        (ringCatSheaf (R.over Z)) :=
    ψZ' ≫ (FZ'.sheafPushforwardContinuous RingCat.{u + 1} K' (J.over Z')).map ψf
  have hRingEq :
      τ₁ ≫ (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat.{u + 1} K' (J.over Z)).app
        (ringCatSheaf (R.over Z)) = τ₂ := by
    have hY'sheaf : Presheaf.IsSheaf K' (structurePresheaf Y'.toSchPseudofunctor) :=
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
        (structurePresheaf_isSheaf Y')
    have hMapEqToHom : ∀ {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (k : A ⟶ B) (hV : A.V = B.V) (hk : EtaleSiteHom.φ k = eqToHom hV)
        (hR : CommRingCat.of (globalFunctions A.V.obj) =
          CommRingCat.of (globalFunctions B.V.obj))
        (s : globalFunctions A.V.obj),
        ((structurePresheaf X.toSchPseudofunctor).map k.op).hom ((eqToHom hR).hom s) = s := by
      intro A B k hV hk hR s
      change globalFunctionsMap (EtaleSiteHom.φ k).hom ((eqToHom hR).hom s) = s
      rw [hk]
      have gen : ∀ {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂)
          (hR' : CommRingCat.of (globalFunctions V₁.obj) =
            CommRingCat.of (globalFunctions V₂.obj))
          (s : globalFunctions V₁.obj),
          globalFunctionsMap (eqToHom h).hom ((eqToHom hR').hom s) = s := by
        rintro V₁ _ rfl hR' s
        rw [eqToHom_refl, eqToHom_refl]
        exact globalFunctionsMap_id_apply s
      exact gen hV hR s
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext Q
    apply RingCat.hom_ext
    ext x
    have hx : (toSheafify K' (structurePresheaf Y'.toSchPseudofunctor)).app Q
        ((isoSheafify K' hY'sheaf).inv.app Q x) = x :=
      ConcreteCategory.congr_hom ((isoSheafify K' hY'sheaf).app Q).inv_hom_id x
    rw [← hx]
    set s : globalFunctions Q.unop.V.obj := (isoSheafify K' hY'sheaf).inv.app Q x
    have hL1 : (φg.hom.app Q).hom
          ((toSheafify K' (structurePresheaf Y'.toSchPseudofunctor)).app Q s) =
        ((toSheafify K (structurePresheaf Y.toSchPseudofunctor)).app (op (Fg.obj Q.unop))).hom
          ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s) :=
      etalePostcompRingCatIso_hom_app_toSheafify hZ hZ' g hg Q.unop s
    have hL2 : (ψZ.hom.app (op (Fg.obj Q.unop))).hom
          ((toSheafify K (structurePresheaf Y.toSchPseudofunctor)).app (op (Fg.obj Q.unop))
            ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s)) =
        (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
          (op (sliceChartObj Z (Fg.obj Q.unop)))
          ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s) :=
      normalChartSliceStructureIso_inv_toSheafify hX Z (Fg.obj Q.unop)
        ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s)
    have hNat : (R.obj.map (ℓ Q.unop).op).hom
          ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
            (op (sliceChartObj Z (Fg.obj Q.unop)))
            ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s)) =
        (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
          (op (sliceChartObj Z' Q.unop))
          (((structurePresheaf X.toSchPseudofunctor).map (ℓ Q.unop).op).hom
            ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s)) :=
      (ConcreteCategory.congr_hom
        ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).naturality (ℓ Q.unop).op)
        ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s)).symm
    have hCancel : ((structurePresheaf X.toSchPseudofunctor).map (ℓ Q.unop).op).hom
          ((eqToHom (etalePostcomp_structurePresheaf_obj g hg Q.unop)).hom s) = s :=
      hMapEqToHom (ℓ Q.unop)
        (etalePostcompFunctor_obj_underlying g hg Q.unop).symm
        (hℓ_φ Q.unop)
        (etalePostcomp_structurePresheaf_obj g hg Q.unop) s
    have hR1 : (ψZ'.hom.app Q).hom
          ((toSheafify K' (structurePresheaf Y'.toSchPseudofunctor)).app Q s) =
        (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app
          (op (sliceChartObj Z' Q.unop)) s :=
      normalChartSliceStructureIso_inv_toSheafify hX Z' Q.unop s
    change (R.obj.map (ℓ Q.unop).op).hom
        ((ψZ.hom.app (op (Fg.obj Q.unop))).hom
          ((φg.hom.app Q).hom
            ((toSheafify K' (structurePresheaf Y'.toSchPseudofunctor)).app Q s))) =
      (ψZ'.hom.app Q).hom
        ((toSheafify K' (structurePresheaf Y'.toSchPseudofunctor)).app Q s)
    rw [hL1, hL2, hNat, hCancel, hR1]
  -- Step 4: assemble the natural isomorphism of module functors.
  obtain ⟨ePull⟩ := etaleModulePullback_iso_pushforward hZ hZ' g hg
  have hModZ : normalChartSliceModules hX Z = SheafOfModules.pushforward.{u + 1} ψZ :=
    normalChartSliceModules_eq_pushforward hX Z
  have hModZ' : normalChartSliceModules hX Z' = SheafOfModules.pushforward.{u + 1} ψZ' :=
    normalChartSliceModules_eq_pushforward hX Z'
  have hOver : SheafOfModules.overMap.{u + 1} (ringCatSheaf R) f =
      SheafOfModules.pushforward.{u + 1} ψf := rfl
  refine ⟨?_⟩
  calc
    normalChartSliceModules hX Z ⋙
        Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
          (structureSheafCommRing Y'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hZ hZ')
      ≅ normalChartSliceModules hX Z ⋙ SheafOfModules.pushforward.{u + 1} φg :=
        Functor.isoWhiskerLeft (normalChartSliceModules hX Z) ePull
    _ ≅ SheafOfModules.pushforward.{u + 1} ψZ ⋙ SheafOfModules.pushforward.{u + 1} φg :=
        eqToIso (congrArg (· ⋙ SheafOfModules.pushforward.{u + 1} φg) hModZ)
    _ ≅ SheafOfModules.pushforward.{u + 1} τ₁ :=
        SheafOfModules.pushforwardComp.{u + 1} φg ψZ
    _ ≅ SheafOfModules.pushforward.{u + 1} τ₂ :=
        SheafOfModules.pushforwardCongr₂.{u + 1} τ₁ e hRingEq
    _ ≅ SheafOfModules.pushforward.{u + 1} ψf ⋙ SheafOfModules.pushforward.{u + 1} ψZ' :=
        (SheafOfModules.pushforwardComp.{u + 1} ψZ' ψf).symm
    _ ≅ SheafOfModules.overMap.{u + 1} (ringCatSheaf R) f ⋙ normalChartSliceModules hX Z' :=
        eqToIso (congrArg₂ (· ⋙ ·) hOver.symm hModZ'.symm)

end HodgeAtoms.Stack
