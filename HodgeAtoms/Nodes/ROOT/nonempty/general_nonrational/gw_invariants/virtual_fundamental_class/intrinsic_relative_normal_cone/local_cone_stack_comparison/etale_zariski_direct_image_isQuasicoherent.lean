module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import TauCeti.AlgebraicGeometry.Modules.Localization
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.Algebra.Module.RingEquivTransport

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u


/-- The ring identification `Γ(P, W) ≃+* O(G(W))` for an open `W` of `P`, where `G`
is the identity-chart functor from opens to the small étale site. -/
def etaleZariskiRingEquiv (P : Scheme.{u}) (W : P.Opens) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    Γ(P, W) ≃+* ((structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj.obj
      (op (G.obj W))) :=
  (P.restrictFunctorΓ.app (op W)).symm.commRingCatIsoToRingEquiv.trans
    (schemeEtaleRingEquiv P W.ι)

/-- The value of `etaleZariskiRingEquiv`: restrict to the open, take the represented section, and
apply the sheafification unit at `G(W)`. -/
private theorem etaleZariskiRingEquiv_apply (P : Scheme.{u}) (W : P.Opens) (x : Γ(P, W)) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    etaleZariskiRingEquiv P W x =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj W))
        ((representedGlobalSectionsEvaluation W.toScheme).symm
          (P.restrictFunctorΓ.inv.app (op W) x)) := by
  intro Y chart G
  exact schemeEtaleRingEquiv_apply P W.ι _

/-- Restriction in the direct image of an étale module is restriction in the module
along the identity-chart functor. -/
theorem etaleDirectImageMap_apply (P : Scheme.{u})
    (H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    ∀ {W V : P.Opens} (i : W ⟶ V)
      (t : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op V))),
      (schemeEtaleZariskiModulePresheaf P H).map i.op t = H.val.map (G.map i).op t := by
  intro chart G W V i t
  exact SchemeEtaleZariski.etaleZariskiDirectImage_map P H
    (AsSmall.equiv.functor.op.map i.op) t

/-- The sections of the Zariski direct image of an étale module are its sections on
the corresponding étale object, semilinearly over the ring identification. -/
theorem etaleDirectImageSectionsEquiv (P : Scheme.{u})
    (H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (X : P.Opens) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    letI : RingHomInvPair (etaleZariskiRingEquiv P X).toRingHom
        (etaleZariskiRingEquiv P X).symm.toRingHom :=
      RingHomInvPair.of_ringEquiv (etaleZariskiRingEquiv P X)
    letI : RingHomInvPair (etaleZariskiRingEquiv P X).symm.toRingHom
        (etaleZariskiRingEquiv P X).toRingHom :=
      RingHomInvPair.of_ringEquiv_symm (etaleZariskiRingEquiv P X)
    ∃ β : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op X)) ≃ₛₗ[(etaleZariskiRingEquiv P X).toRingHom]
        ↑(H.val.obj (op (G.obj X))),
      ∀ (t : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op X))), β t = t := by
  intro chart G
  haveI : RingHomInvPair (etaleZariskiRingEquiv P X).toRingHom
      (etaleZariskiRingEquiv P X).symm.toRingHom :=
    RingHomInvPair.of_ringEquiv (etaleZariskiRingEquiv P X)
  haveI : RingHomInvPair (etaleZariskiRingEquiv P X).symm.toRingHom
      (etaleZariskiRingEquiv P X).toRingHom :=
    RingHomInvPair.of_ringEquiv_symm (etaleZariskiRingEquiv P X)
  refine ⟨LinearEquiv.ofLinearMap
    (⟨⟨id, ?_⟩, ?_⟩ : (schemeEtaleZariskiModulePresheaf P H).obj (op X) →ₛₗ[(etaleZariskiRingEquiv P X).toRingHom]
      H.val.obj (op (G.obj X)))
    (⟨⟨id, ?_⟩, ?_⟩ : H.val.obj (op (G.obj X)) →ₛₗ[(etaleZariskiRingEquiv P X).symm.toRingHom]
      (schemeEtaleZariskiModulePresheaf P H).obj (op X)) ?_ ?_, fun t => rfl⟩
  · intro x y
    exact SchemeEtaleZariski.etaleZariskiDirectImage_add P H
      (op (AsSmall.equiv.functor.obj X)) x y
  · intro a m
    have h : ∀ t : ↑(H.val.obj (op (G.obj X))),
        @SMul.smul ((ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (op (AsSmall.equiv.functor.obj X)))
          (((CategoryTheory.Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj H).val.obj
            (op (AsSmall.equiv.functor.obj X))) _ (ULift.up a) t =
          @SMul.smul _ ↑(H.val.obj (op (G.obj X))) _ ((etaleZariskiRingEquiv P X) a) t :=
      by
        intro t
        rw [etaleZariskiRingEquiv_apply P X]
        exact SchemeEtaleZariski.etaleZariskiDirectImage_smul P H
          (op (AsSmall.equiv.functor.obj X)) (ULift.up a) t
    exact h m
  · intro x y
    exact (SchemeEtaleZariski.etaleZariskiDirectImage_add P H
      (op (AsSmall.equiv.functor.obj X)) x y).symm
  · intro r m
    have h : ∀ t : ↑(H.val.obj (op (G.obj X))),
        @SMul.smul ((ringCatSheaf (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (op (AsSmall.equiv.functor.obj X)))
          (((CategoryTheory.Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).obj H).val.obj
            (op (AsSmall.equiv.functor.obj X))) _ (ULift.up ((etaleZariskiRingEquiv P X).symm r)) t =
          @SMul.smul _ ↑(H.val.obj (op (G.obj X))) _ ((etaleZariskiRingEquiv P X) ((etaleZariskiRingEquiv P X).symm r)) t :=
      by
        intro t
        rw [etaleZariskiRingEquiv_apply P X]
        exact SchemeEtaleZariski.etaleZariskiDirectImage_smul P H
          (op (AsSmall.equiv.functor.obj X)) (ULift.up ((etaleZariskiRingEquiv P X).symm r)) t
    have hr : (etaleZariskiRingEquiv P X) ((etaleZariskiRingEquiv P X).symm r) = r :=
      RingEquiv.apply_symm_apply _ r
    rw [hr] at h
    exact (h m).symm
  · apply LinearMap.ext
    intro x
    rfl
  · apply LinearMap.ext
    intro x
    rfl

/-- A Zariski module whose universe-lifted presheaf is the Zariski direct image
of a finite locally free etale module is quasi-coherent. -/
@[blueprint "etale_zariski_direct_image_isQuasicoherent"]
theorem etaleZariskiDirectImageIsQuasicoherent
    {P : Scheme.{u}}
    {H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) H)
    (Ω : P.Modules)
    (e : Nonempty (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P H)) :
    Ω.IsQuasicoherent := by
  obtain ⟨eiso⟩ := e
  haveI : H.IsFinitePresentation := hH.2
  have hHqc : H.IsQuasicoherent := inferInstance
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
  let θ : ∀ W : P.Opens, Γ(P, W) ≃+* ((structureSheafCommRing Y).obj.obj (op (G.obj W))) :=
    fun W => etaleZariskiRingEquiv P W
  haveI : ∀ X : P.Opens, RingHomInvPair (θ X).toRingHom (θ X).symm.toRingHom :=
    fun X => RingHomInvPair.of_ringEquiv (θ X)
  haveI : ∀ X : P.Opens, RingHomInvPair (θ X).symm.toRingHom (θ X).toRingHom :=
    fun X => RingHomInvPair.of_ringEquiv_symm (θ X)
  have hβ : ∀ X : P.Opens, ∃ β : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op X)) ≃ₛₗ[(θ X).toRingHom]
      ↑(H.val.obj (op (G.obj X))), ∀ (t : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op X))), β t = t :=
    fun X => etaleDirectImageSectionsEquiv P H X
  have hmap : ∀ {W V : P.Opens} (i : W ⟶ V)
      (t : ↑((schemeEtaleZariskiModulePresheaf P H).obj (op V))),
      (schemeEtaleZariskiModulePresheaf P H).map i.op t =
        H.val.map (G.map i).op t :=
    etaleDirectImageMap_apply P H
  have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y)
    (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat) (forget RingCat)).1
    (structurePresheaf_isSheaf (schemeStack P))
  have hSheaf : Presheaf.IsSheaf (etaleTopology Y) (structurePresheaf Y) :=
    (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology Y)
      (structurePresheaf Y) (forget CommRingCat)).2 h1
  let isoSheaf : structurePresheaf Y ≅ (structureSheafCommRing Y).obj :=
    @asIso _ _ _ _ (toSheafify (etaleTopology Y) (structurePresheaf Y))
      (isIso_toSheafify (etaleTopology Y) hSheaf)
  -- Naturality of `θ`.
  have hθnat : ∀ {W V : P.Opens} (i : W ⟶ V) (a : Γ(P, V)),
      θ W ((P.presheaf.map i.op).hom a) =
        ((structureSheafCommRing Y).obj.map (G.map i).op).hom (θ V a) := by
    intro W V i a
    let eΓinv : ∀ X : P.Opens, Γ(P, X) ≃+* Γ((P.restrictFunctor ⋙ Over.forget P).obj X, ⊤) :=
      fun X => (P.restrictFunctorΓ.app (op X)).symm.commRingCatIsoToRingEquiv
    let eRepInv : ∀ X : P.Opens, Γ((P.restrictFunctor ⋙ Over.forget P).obj X, ⊤) ≃+*
        ↑((structurePresheaf Y).obj (op (G.obj X))) :=
      fun X => (representedGlobalSectionsEvaluation
        ((P.restrictFunctor ⋙ Over.forget P).obj X)).symm
    let eSheaf : ∀ X : P.Opens, ↑((structurePresheaf Y).obj (op (G.obj X))) ≃+*
        ↑((structureSheafCommRing Y).obj.obj (op (G.obj X))) :=
      fun X => (isoSheaf.app (op (G.obj X))).commRingCatIsoToRingEquiv
    have hθ : ∀ (X : P.Opens) (x : Γ(P, X)), θ X x = eSheaf X (eRepInv X (eΓinv X x)) :=
      fun X x => etaleZariskiRingEquiv_apply P X x
    let j : (P.restrictFunctor ⋙ Over.forget P).obj W ⟶
        (P.restrictFunctor ⋙ Over.forget P).obj V :=
      (P.restrictFunctor ⋙ Over.forget P).map i
    have step1 : eΓinv W ((P.presheaf.map i.op).hom a) =
        j.appTop.hom (eΓinv V a) := by
      have hnat := congrArg (fun g => g.hom a) (P.restrictFunctorΓ.inv.naturality i.op)
      simp only [CommRingCat.comp_apply] at hnat
      exact hnat
    have htransport : ∀ y : Γ((P.restrictFunctor ⋙ Over.forget P).obj V, ⊤),
        globalFunctionsMap (yoneda.map j)
            ((representedGlobalSectionsEvaluation
              ((P.restrictFunctor ⋙ Over.forget P).obj V)).symm y) =
          (representedGlobalSectionsEvaluation
            ((P.restrictFunctor ⋙ Over.forget P).obj W)).symm (j.appTop.hom y) := by
      intro y
      apply Subtype.ext
      funext k
      rw [globalFunctionsMap_apply_val]
      change (k.val ≫ j).appTop y = k.val.appTop (j.appTop y)
      rw [Scheme.Hom.comp_appTop]
      rfl
    have hφ : (EtaleSiteHom.φ (G.map i).op.unop).hom = yoneda.map j := rfl
    have step2 : ∀ y : Γ((P.restrictFunctor ⋙ Over.forget P).obj V, ⊤),
        eRepInv W (j.appTop.hom y) =
          ((structurePresheaf Y).map (G.map i).op).hom (eRepInv V y) := by
      intro y
      exact (htransport y).symm.trans (by
        rw [structurePresheaf_map_hom, hφ]
        rfl)
    have step3 : ∀ s : ↑((structurePresheaf Y).obj (op (G.obj V))),
        eSheaf W (((structurePresheaf Y).map (G.map i).op).hom s) =
          ((structureSheafCommRing Y).obj.map (G.map i).op).hom (eSheaf V s) := by
      intro s
      have hnat := congrArg (fun g => g.hom s) (isoSheaf.hom.naturality (G.map i).op)
      simp only [CommRingCat.comp_apply] at hnat
      exact hnat
    calc θ W ((P.presheaf.map i.op).hom a)
        = eSheaf W (eRepInv W (eΓinv W ((P.presheaf.map i.op).hom a))) := hθ W _
      _ = eSheaf W (eRepInv W (j.appTop.hom (eΓinv V a))) := by rw [step1]
      _ = eSheaf W (((structurePresheaf Y).map (G.map i).op).hom
            (eRepInv V (eΓinv V a))) := by rw [step2]
      _ = ((structureSheafCommRing Y).obj.map (G.map i).op).hom
            (eSheaf V (eRepInv V (eΓinv V a))) := step3 _
      _ = ((structureSheafCommRing Y).obj.map (G.map i).op).hom (θ V a) := by
          rw [hθ]
  -- Affine opens give affine étale objects under `G`.
  have hAff : ∀ W : P.Opens, IsAffineOpen W → IsAffineEtaleObject (G.obj W) := by
    intro W hW
    refine ⟨(P.restrictFunctor ⋙ Over.forget P).obj W, ?_, ⟨Iso.refl _⟩⟩
    exact hW
  rw [AlgebraicGeometry.Scheme.Modules.isQuasicoherent_iff_isLocalizedModule]
  intro U hU f
  let D := P.basicOpen f
  have hD : IsAffineOpen D := hU.basicOpen f
  have hle : D ≤ U := P.basicOpen_le f
  let i : D ⟶ U := homOfLE hle
  have key : ∀ (V W : AlgebraicSpaceEtaleObject Y) (φ : W ⟶ V),
      IsAffineEtaleObject V → IsAffineEtaleObject W →
      letI : Algebra ((structureSheafCommRing Y).obj.obj (op V))
          ((structureSheafCommRing Y).obj.obj (op W)) :=
        ((structureSheafCommRing Y).obj.map φ.op).hom.toAlgebra
      letI : Module ((structureSheafCommRing Y).obj.obj (op V)) (H.val.obj (op W)) :=
        Module.compHom _ ((structureSheafCommRing Y).obj.map φ.op).hom
      ∀ [IsScalarTower ((structureSheafCommRing Y).obj.obj (op V))
          ((structureSheafCommRing Y).obj.obj (op W)) (H.val.obj (op W))],
        IsBaseChange ((structureSheafCommRing Y).obj.obj (op W))
          (show H.val.obj (op V) →ₗ[(structureSheafCommRing Y).obj.obj (op V)]
            H.val.obj (op W) from (H.val.map φ.op).hom) := by
    intro V W φ hV hW _
    exact etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford P) hHqc hV hW φ
  letI : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj U)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj D))) :=
    ((structureSheafCommRing Y).obj.map (G.map i).op).hom.toAlgebra
  letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj U)))
      (H.val.obj (op (G.obj D))) :=
    Module.compHom _ ((structureSheafCommRing Y).obj.map (G.map i).op).hom
  haveI : IsScalarTower ((structureSheafCommRing Y).obj.obj (op (G.obj U)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj D))) (H.val.obj (op (G.obj D))) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  have hBC := key (G.obj U) (G.obj D) (G.map i) (hAff U hU) (hAff D hD)
  letI : Algebra Γ(P, U) ((structureSheafCommRing Y).obj.obj (op (G.obj D))) :=
    ((θ D).toRingHom.comp (P.presheaf.map i.op).hom).toAlgebra
  haveI hLocΓ : IsLocalization (Submonoid.powers f)
      ((structureSheafCommRing Y).obj.obj (op (G.obj D))) := by
    haveI := hU.isLocalization_basicOpen f
    exact (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers f) (θ D)).mp
      inferInstance
  haveI hLocEtale : IsLocalization (Submonoid.powers (θ U f))
      ((structureSheafCommRing Y).obj.obj (op (G.obj D))) := by
    refine IsLocalization.of_ringEquiv_left (M₁ := Submonoid.powers f) (θ U).symm ?_ ?_
    · rw [Submonoid.map_powers]
      simp
    · intro x
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      change (CommRingCat.Hom.hom ((structureSheafCommRing Y).obj.map (G.map i).op)) x =
        (θ D) ((CommRingCat.Hom.hom (P.presheaf.map i.op)) ((θ U).symm x))
      rw [hθnat i ((θ U).symm x)]
      simp
  have hLocModEtale : IsLocalizedModule (Submonoid.powers (θ U f))
      (show H.val.obj (op (G.obj U)) →ₗ[(structureSheafCommRing Y).obj.obj (op (G.obj U))]
        H.val.obj (op (G.obj D)) from (H.val.map (G.map i).op).hom) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers (θ U f)) _ _).mpr hBC
  haveI := hLocModEtale
  obtain ⟨βU, hβU⟩ := hβ U
  obtain ⟨βD, hβD⟩ := hβ D
  let eUiso : (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val).obj (op U) ≅
      (schemeEtaleZariskiModulePresheaf P H).obj (op U) :=
    ⟨eiso.hom.app (op U), eiso.inv.app (op U),
      congrArg (fun f => f.app (op U)) eiso.hom_inv_id,
      congrArg (fun f => f.app (op U)) eiso.inv_hom_id⟩
  let eDiso : (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val).obj (op D) ≅
      (schemeEtaleZariskiModulePresheaf P H).obj (op D) :=
    ⟨eiso.hom.app (op D), eiso.inv.app (op D),
      congrArg (fun f => f.app (op D)) eiso.hom_inv_id,
      congrArg (fun f => f.app (op D)) eiso.inv_hom_id⟩
  let αU : ↑(Ω.val.obj (op U)) ≃ₗ[↑(P.ringCatSheaf.obj.obj (op U))]
      ↑((schemeEtaleZariskiModulePresheaf P H).obj (op U)) :=
    ULift.moduleEquiv.symm.trans eUiso.toLinearEquiv
  let αD : ↑(Ω.val.obj (op D)) ≃ₗ[↑(P.ringCatSheaf.obj.obj (op D))]
      ↑((schemeEtaleZariskiModulePresheaf P H).obj (op D)) :=
    ULift.moduleEquiv.symm.trans eDiso.toLinearEquiv
  let eM : ↑(Ω.val.obj (op U)) ≃+ ↑(H.val.obj (op (G.obj U))) :=
    { toFun := fun m => βU (αU m)
      invFun := fun n => αU.symm (βU.symm n)
      left_inv := fun m => by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun n => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun x y => by
        show βU (αU (x + y)) = βU (αU x) + βU (αU y)
        rw [map_add, map_add] }
  let eN : ↑(Ω.val.obj (op D)) ≃+ ↑(H.val.obj (op (G.obj D))) :=
    { toFun := fun m => βD (αD m)
      invFun := fun n => αD.symm (βD.symm n)
      left_inv := fun m => by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun n => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun x y => by
        show βD (αD (x + y)) = βD (αD x) + βD (αD y)
        rw [map_add, map_add] }
  have eM_apply : ∀ m, eM m = βU (αU m) := fun m => rfl
  have eN_apply : ∀ m, eN m = βD (αD m) := fun m => rfl
  refine Stacks.IsLocalizedModule.of_ringEquiv (p := Submonoid.powers (θ U f))
    (p' := Submonoid.powers f) (θ U) ?_
    (show H.val.obj (op (G.obj U)) →ₗ[(structureSheafCommRing Y).obj.obj (op (G.obj U))]
      H.val.obj (op (G.obj D)) from (H.val.map (G.map i).op).hom)
    (Ω.basicOpenRestrict f) eM eN ?_ ?_ ?_
  · intro s'
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (θ U).injective (by rw [map_pow]; exact hn)⟩
  · intro r m
    calc eM (r • m) = βU (r • αU m) := by
          show βU (αU (r • m)) = βU (r • αU m)
          congr 1
          exact map_smul αU r m
      _ = ((θ U) r) • eM m := map_smulₛₗ βU.toLinearMap r (αU m)
  · intro r m
    calc eN (r • m) = βD (αD (((P.presheaf.map i.op).hom r) • m)) := rfl
      _ = βD (((P.presheaf.map i.op).hom r) • αD m) := by
          congr 1
          exact αD.toLinearMap.map_smul _ m
      _ = ((θ D) ((P.presheaf.map i.op).hom r)) • βD (αD m) :=
          map_smulₛₗ βD.toLinearMap ((P.presheaf.map i.op).hom r) (αD m)
      _ = ((θ U) r) • eN m := by
          rw [hθnat i r]
          rfl
  · intro m
    have hαnat : αD ((Ω.presheaf.map i.op) m) =
        ((schemeEtaleZariskiModulePresheaf P H).map i.op).hom (αU m) := by
      let mU : ↑(Ω.val.obj (op U)) := m
      have hn := congrArg (fun g => g.hom (ULift.up mU)) (eiso.hom.naturality i.op)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      exact hn
    have step1 : eN (Ω.basicOpenRestrict f m) =
        βD (αD ((Ω.presheaf.map i.op) m)) := by
      rw [AlgebraicGeometry.Scheme.Modules.basicOpenRestrict_apply]
      rfl
    have step2 : βD (αD ((Ω.presheaf.map i.op) m)) =
        βD (((schemeEtaleZariskiModulePresheaf P H).map i.op).hom (αU m)) := by
      rw [hαnat]
    have step3 : βD (((schemeEtaleZariskiModulePresheaf P H).map i.op).hom (αU m)) =
        (H.val.map (G.map i).op).hom (βU (αU m)) := by
      have h1 : βD (((schemeEtaleZariskiModulePresheaf P H).map i.op).hom (αU m)) =
          ((schemeEtaleZariskiModulePresheaf P H).map i.op).hom (αU m) := hβD _
      rw [h1, hβU]
      exact hmap i (αU m)
    exact step1.trans (step2.trans step3)
end HodgeAtoms.Stack
