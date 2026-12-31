module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.space_rep_modification

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms






section ConormalQuotientHelpers

private lemma dmConormalKernelSection_inj_surj {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
    let K := cotangentKernelInSourceRing.{u + 1} φ
    Function.Injective (dmConormalKernelInclusion i hX hF V) ∧
    ∀ a : (dmConormalAmbientRing i hX hF).obj.obj (op V),
      φ.hom.app (op V) a = 0 →
      ∃ x : K.val.obj (op V), dmConormalKernelInclusion i hX hF V x = a := by
  intro φ K
  let J := etaleTopology F.toSchPseudofunctor
  let A := dmConormalAmbientRing i hX hF
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let fM := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ
  let ev : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤
      ModuleCat.{u + 1} ((ringCatSheaf A).obj.obj (op V)) :=
    SheafOfModules.evaluation (ringCatSheaf A) (op V)
  let : ev.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let : PreservesLimit (parallelPair fM 0) ev := inferInstance
  let kIso : ev.obj K ≅ kernel (ev.map fM) := PreservesKernel.iso ev fM
  have hki : kIso.hom ≫ kernel.ι (ev.map fM) = ev.map (kernel.ι fM) := by
    dsimp only [kIso]
    rw [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι fM ev
  have hInc : ∀ x : K.val.obj (op V),
      dmConormalKernelInclusion i hX hF V x = (ev.map (kernel.ι fM)) x := fun x => by
    rw [dmConormalKernelInclusion_def]; rfl
  constructor
  · intro x₁ x₂ h
    rw [hInc, hInc, ← hki] at h
    have hmono : Mono (kIso.hom ≫ kernel.ι (ev.map fM)) := mono_comp _ _
    exact (ModuleCat.mono_iff_injective _).mp hmono h
  · intro a ha
    let a' : (ringCatSheaf A).obj.obj (op V) := a
    have ha' : (ev.map fM) a' = 0 := ha
    let l : ModuleCat.of ((ringCatSheaf A).obj.obj (op V)) ((ringCatSheaf A).obj.obj (op V)) ⟶
        kernel (ev.map fM) :=
      kernel.lift (ev.map fM) (ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ a')) (by
        apply ModuleCat.hom_ext
        ext
        change (ev.map fM) ((1 : (ringCatSheaf A).obj.obj (op V)) • a') = 0
        rw [one_smul]
        exact ha')
    refine ⟨kIso.inv (l 1), ?_⟩
    rw [hInc (kIso.inv (l 1)), ← hki]
    have h1 : (kIso.hom ≫ kernel.ι (ev.map fM)) (kIso.inv (l 1)) =
        (kernel.ι (ev.map fM)) (l 1) := by
      change (kernel.ι (ev.map fM)) ((kIso.inv ≫ kIso.hom) (l 1)) = _
      rw [Iso.inv_hom_id]; rfl
    erw [h1]
    have h2 : (l ≫ kernel.ι (ev.map fM)) 1 = a' := by
      have hl : l ≫ kernel.ι (ev.map fM) = ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ a') := by
        dsimp only [l]
        exact kernel.lift_ι (ev.map fM) (ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ a')) _
      rw [hl]
      exact one_smul _ a'
    exact h2

private abbrev dmStructureKer {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ) :
    Ideal ((dmConormalAmbientRing i hX hF).obj.obj U) :=
  RingHom.ker ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app U).hom

private lemma dmStructureKer_map {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {U₁ U₂ : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ} (f : U₁ ⟶ U₂)
    (a : (dmConormalAmbientRing i hX hF).obj.obj U₁)
    (ha : a ∈ dmStructureKer hX hF i U₁) :
    (dmConormalAmbientRing i hX hF).obj.map f a ∈ dmStructureKer hX hF i U₂ := by
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  change φ.hom.app U₂ ((dmConormalAmbientRing i hX hF).obj.map f a) = 0
  have hnat := congrArg (fun m => m a) (φ.hom.naturality f)
  dsimp only [types_comp_apply] at hnat
  change φ.hom.app U₂ ((dmConormalAmbientRing i hX hF).obj.map f a) =
    (structureSheafCommRing F.toSchPseudofunctor).obj.map f (φ.hom.app U₁ a) at hnat
  rw [hnat, ha, map_zero]

private lemma dmStructureKer_sq_map {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {U₁ U₂ : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ} (f : U₁ ⟶ U₂)
    (a : (dmConormalAmbientRing i hX hF).obj.obj U₁)
    (ha : a ∈ (dmStructureKer hX hF i U₁) ^ 2) :
    (dmConormalAmbientRing i hX hF).obj.map f a ∈ (dmStructureKer hX hF i U₂) ^ 2 := by
  have hsub : Ideal.map ((dmConormalAmbientRing i hX hF).obj.map f).hom
      (dmStructureKer hX hF i U₁) ≤ dmStructureKer hX hF i U₂ := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact dmStructureKer_map hX hF i f r hr
  have hsub2 : Ideal.map ((dmConormalAmbientRing i hX hF).obj.map f).hom
      ((dmStructureKer hX hF i U₁) ^ 2) ≤ (dmStructureKer hX hF i U₂) ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hsub 2
  exact hsub2 (Ideal.mem_map_of_mem _ ha)

private def dmQuotRingPresheaf {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) :
    (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ ⥤ RingCat.{u + 1} where
  obj U := RingCat.of ((dmConormalAmbientRing i hX hF).obj.obj U ⧸ dmStructureKer hX hF i U)
  map {U₁ U₂} f := RingCat.ofHom
    (Ideal.Quotient.lift (dmStructureKer hX hF i U₁)
      ((Ideal.Quotient.mk (dmStructureKer hX hF i U₂)).comp
        ((dmConormalAmbientRing i hX hF).obj.map f).hom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (dmStructureKer_map hX hF i f a ha)))
  map_id U := by
    ext a
    change Ideal.Quotient.mk _ ((dmConormalAmbientRing i hX hF).obj.map (𝟙 U) a) =
      Ideal.Quotient.mk _ a
    rw [(dmConormalAmbientRing i hX hF).obj.map_id]; rfl
  map_comp {U₁ U₂ U₃} f g := by
    ext a
    change Ideal.Quotient.mk _ ((dmConormalAmbientRing i hX hF).obj.map (f ≫ g) a) =
      Ideal.Quotient.mk _ ((dmConormalAmbientRing i hX hF).obj.map g
        ((dmConormalAmbientRing i hX hF).obj.map f a))
    rw [(dmConormalAmbientRing i hX hF).obj.map_comp]; rfl

private def dmQuotRingMap {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) :
    dmQuotRingPresheaf hX hF i ⟶
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)).obj where
  app U := RingCat.ofHom
    (Ideal.Quotient.lift (dmStructureKer hX hF i U)
      ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app U).hom (fun _ ha => ha))
  naturality {U₁ U₂} f := by
    ext q
    induction q using Submodule.Quotient.induction_on with | _ a =>
    let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
    change φ.hom.app U₂ ((dmConormalAmbientRing i hX hF).obj.map f a) =
      (structureSheafCommRing F.toSchPseudofunctor).obj.map f (φ.hom.app U₁ a)
    exact congrArg (fun m => m a) (φ.hom.naturality f)

private lemma dmQuotRingMap_isLocallyInjective {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) :
    Presheaf.IsLocallyInjective (etaleTopology F.toSchPseudofunctor) (dmQuotRingMap hX hF i) := by
  refine ⟨fun {U} x₁ x₂ hx => ?_⟩
  have hEq : x₁ = x₂ := by
    induction x₁ using Submodule.Quotient.induction_on with | _ a₁ =>
    induction x₂ using Submodule.Quotient.induction_on with | _ a₂ =>
    apply Ideal.Quotient.eq.mpr
    change (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app U (a₁ - a₂) = 0
    rw [map_sub, sub_eq_zero]
    exact hx
  rw [hEq]
  refine (etaleTopology F.toSchPseudofunctor).superset_covering ?_
    ((etaleTopology F.toSchPseudofunctor).top_mem U.unop)
  intro V' k _
  rfl

private lemma dmQuotRingMap_isLocallySurjective {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (hφ : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism i hX hF).structureMap) :
    Presheaf.IsLocallySurjective (etaleTopology F.toSchPseudofunctor) (dmQuotRingMap hX hF i) := by
  refine ⟨fun {U} s => ?_⟩
  have hs := hφ.imageSieve_mem s
  refine (etaleTopology F.toSchPseudofunctor).superset_covering ?_ hs
  intro U' k ⟨a, ha⟩
  exact ⟨Ideal.Quotient.mk (dmStructureKer hX hF i (op U')) a, ha⟩

private abbrev dmKerSqSub {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ) :
    Submodule ((dmConormalAmbientRing i hX hF).obj.obj U)
      ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U) :=
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  Submodule.comap
    ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app U).hom
    ((dmStructureKer hX hF i U) ^ 2)

private lemma dmKerSqSub_ann {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ)
    (r : (dmConormalAmbientRing i hX hF).obj.obj U)
    (hr : r ∈ dmStructureKer hX hF i U)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U) :
    r • x ∈ dmKerSqSub hX hF i U := by
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let kerι := ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app U).hom
  let A := dmConormalAmbientRing i hX hF
  let yA : A.obj.obj U := kerι x
  let ryA : A.obj.obj U := kerι (r • x)
  change ryA ∈ (dmStructureKer hX hF i U) ^ 2
  have hm : ryA = r * yA := (kerι.map_smul r x).trans (smul_eq_mul r yA)
  rw [hm, pow_two]
  have hxI : kerι x ∈ dmStructureKer hX hF i U := by
    have hc := kernel.condition (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)
    exact congrArg (fun m => m.val.app U x) hc
  exact Ideal.mul_mem_mul hr hxI

private lemma dmKerSqSub_map {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {U₁ U₂ : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ} (f : U₁ ⟶ U₂)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U₁)
    (hx : x ∈ dmKerSqSub hX hF i U₁) :
    (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map f x ∈
      dmKerSqSub hX hF i U₂ := by
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let kerι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)
  have hnat := congrArg (fun m => m x) (kerι.val.naturality f)
  dsimp only [types_comp_apply] at hnat
  change kerι.val.app U₂ _ ∈ (dmStructureKer hX hF i U₂) ^ 2
  change kerι.val.app U₂ _ = (dmConormalAmbientRing i hX hF).obj.map f (kerι.val.app U₁ x) at hnat
  erw [hnat]
  exact dmStructureKer_sq_map hX hF i f (kerι.val.app U₁ x) hx

@[instance_reducible]
private def dmKerModSqModule {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ) :
    Module ((dmQuotRingPresheaf hX hF i).obj U)
      ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U ⧸
        dmKerSqSub hX hF i U) where
  smul r q :=
    Quotient.liftOn₂ r q
      (fun a x => Submodule.Quotient.mk (a • x))
      (fun a₁ x₁ a₂ x₂ ha hx => by
        rw [Submodule.Quotient.eq]
        have ha' : a₁ - a₂ ∈ dmStructureKer hX hF i U :=
          Ideal.Quotient.eq.mp (Quotient.sound ha)
        have hx' : x₁ - x₂ ∈ dmKerSqSub hX hF i U :=
          (Submodule.Quotient.eq _).mp (Quotient.sound hx)
        have hdecomp : a₁ • x₁ - a₂ • x₂ = (a₁ - a₂) • x₁ + a₂ • (x₁ - x₂) := by
          rw [sub_smul, smul_sub]; abel
        rw [hdecomp]
        exact Submodule.add_mem _ (dmKerSqSub_ann hX hF i U (a₁ - a₂) ha' x₁)
          (Submodule.smul_mem _ a₂ hx'))
  one_smul q := by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change Submodule.Quotient.mk ((1 : (dmConormalAmbientRing i hX hF).obj.obj U) • x) = _
    rw [one_smul]
  mul_smul r₁ r₂ q := by
    induction r₁ using Submodule.Quotient.induction_on with | _ a₁ =>
    induction r₂ using Submodule.Quotient.induction_on with | _ a₂ =>
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change Submodule.Quotient.mk ((a₁ * a₂) • x) = Submodule.Quotient.mk (a₁ • (a₂ • x))
    rw [mul_smul]
  smul_zero r := by
    induction r using Submodule.Quotient.induction_on with | _ a =>
    change Submodule.Quotient.mk (a • (0 : _)) = Submodule.Quotient.mk 0
    rw [smul_zero]
  smul_add r q₁ q₂ := by
    induction r using Submodule.Quotient.induction_on with | _ a =>
    induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
    change Submodule.Quotient.mk (a • (x₁ + x₂)) =
      Submodule.Quotient.mk (a • x₁) + Submodule.Quotient.mk (a • x₂)
    rw [smul_add]; rfl
  add_smul r₁ r₂ q := by
    induction r₁ using Submodule.Quotient.induction_on with | _ a₁ =>
    induction r₂ using Submodule.Quotient.induction_on with | _ a₂ =>
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change Submodule.Quotient.mk ((a₁ + a₂) • x) =
      Submodule.Quotient.mk (a₁ • x) + Submodule.Quotient.mk (a₂ • x)
    rw [add_smul]; rfl
  zero_smul q := by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    change Submodule.Quotient.mk ((0 : (dmConormalAmbientRing i hX hF).obj.obj U) • x) = 0
    rw [zero_smul]; rfl

attribute [local instance] dmKerModSqModule

private def dmKerModSqMapFun {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {U₁ U₂ : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ} (f : U₁ ⟶ U₂) :
    ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U₁ ⧸
      dmKerSqSub hX hF i U₁) →
    ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U₂ ⧸
      dmKerSqSub hX hF i U₂) :=
  let K := cotangentKernelInSourceRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap
  fun q => Quotient.liftOn q
    (fun x => Submodule.Quotient.mk (K.val.map f x))
    (fun x₁ x₂ hx => by
      have hx' : x₁ - x₂ ∈ dmKerSqSub hX hF i U₁ :=
        (Submodule.Quotient.eq _).mp (Quotient.sound hx)
      apply (Submodule.Quotient.eq _).mpr
      erw [← (K.val.map f).hom.map_sub]
      exact dmKerSqSub_map hX hF i f (x₁ - x₂) hx')

private def dmKerModSqPresheaf {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X) :
    PresheafOfModules.{u + 1} (dmQuotRingPresheaf hX hF i) where
  obj U := ModuleCat.of ((dmQuotRingPresheaf hX hF i).obj U)
    ((cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U ⧸
      dmKerSqSub hX hF i U)
  map {U₁ U₂} f :=
    let K := cotangentKernelInSourceRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap
    let R₀ := dmQuotRingPresheaf hX hF i
    ModuleCat.ofHom
      (X := ModuleCat.of (R₀.obj U₁) (K.val.obj U₁ ⧸ dmKerSqSub hX hF i U₁))
      (Y := (ModuleCat.restrictScalars (R₀.map f).hom).obj
        (ModuleCat.of (R₀.obj U₂) (K.val.obj U₂ ⧸ dmKerSqSub hX hF i U₂)))
      { toFun := dmKerModSqMapFun hX hF i f
        map_add' := fun q₁ q₂ => by
          induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
          induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
          have hadd : K.val.map f (x₁ + x₂) = K.val.map f x₁ + K.val.map f x₂ :=
            (K.val.map f).hom.map_add x₁ x₂
          exact congrArg Submodule.Quotient.mk hadd
        map_smul' := fun r q => by
          induction r using Submodule.Quotient.induction_on with | _ a =>
          induction q using Submodule.Quotient.induction_on with | _ x =>
          change Submodule.Quotient.mk (K.val.map f (a • x)) =
            Submodule.Quotient.mk ((dmConormalAmbientRing i hX hF).obj.map f a • K.val.map f x)
          exact congrArg Submodule.Quotient.mk (PresheafOfModules.map_smul K.val f a x) }
  map_id U := by
    let K := cotangentKernelInSourceRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    have hid : K.val.map (𝟙 U) x = x := congrArg (fun m => m x) (K.val.map_id U)
    exact congrArg Submodule.Quotient.mk hid
  map_comp {U₁ U₂ U₃} f g := by
    let K := cotangentKernelInSourceRing.{u + 1} (inducedEtaleRingedToposMorphism i hX hF).structureMap
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    have hcomp : K.val.map (f ≫ g) x = K.val.map g (K.val.map f x) :=
      congrArg (fun m => m x) (K.val.map_comp f g)
    exact congrArg Submodule.Quotient.mk hcomp

private lemma dmConormalModule_eqToHom_injective {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    {y₁ y₂ : (dmConormalModule i hX hF).val.obj (op U)}
    (h : (eqToHom (dmConormalModule_def i hX hF)).val.app (op U) y₁ =
      (eqToHom (dmConormalModule_def i hX hF)).val.app (op U) y₂) : y₁ = y₂ := by
  have h' := congrArg ((eqToIso (dmConormalModule_def i hX hF)).inv.val.app (op U)) h
  have hid := congrArg (fun m => m.val.app (op U)) (eqToIso (dmConormalModule_def i hX hF)).hom_inv_id
  have hid₁ := congrArg (fun m => m y₁) hid
  have hid₂ := congrArg (fun m => m y₂) hid
  exact hid₁.symm.trans (h'.trans hid₂)

private lemma dmConormalClass_add {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x₁ x₂) :
    dmConormalClass i hX hF U (x₁ + x₂) =
      dmConormalClass i hX hF U x₁ + dmConormalClass i hX hF U x₂ := by
  apply dmConormalModule_eqToHom_injective hX hF i U
  rw [map_add, dmConormalClass_def, dmConormalClass_def, dmConormalClass_def]
  exact map_add _ x₁ x₂

private lemma dmConormalClass_sub {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x₁ x₂) :
    dmConormalClass i hX hF U (x₁ - x₂) =
      dmConormalClass i hX hF U x₁ - dmConormalClass i hX hF U x₂ := by
  apply dmConormalModule_eqToHom_injective hX hF i U
  rw [map_sub, dmConormalClass_def, dmConormalClass_def, dmConormalClass_def]
  exact map_sub _ x₁ x₂

private lemma dmConormalClass_smul {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (r : (dmConormalAmbientRing i hX hF).obj.obj (op U)) (x) :
    dmConormalClass i hX hF U (r • x) =
      ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op U) r) •
        dmConormalClass i hX hF U x := by
  let J := etaleTopology F.toSchPseudofunctor
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  apply dmConormalModule_eqToHom_injective hX hF i U
  rw [map_smul, dmConormalClass_def, dmConormalClass_def]
  exact (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app _).val.app (op U)).hom.map_smul r x

private lemma dmConormalClass_nat {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    {U₁ U₂ : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ} (f : U₁ ⟶ U₂) (x) :
    dmConormalClass i hX hF U₂.unop
        ((cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.map f x) =
      (dmConormalModule i hX hF).val.map f (dmConormalClass i hX hF U₁.unop x) := by
  induction U₁ with | op U₁ =>
  induction U₂ with | op U₂ =>
  let J := etaleTopology F.toSchPseudofunctor
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  apply dmConormalModule_eqToHom_injective hX hF i U₂
  have hnatE : (eqToHom (dmConormalModule_def i hX hF)).val.app (op U₂)
        ((dmConormalModule i hX hF).val.map f (dmConormalClass i hX hF U₁ x)) =
      (cotangentKernelInQuotientRing.{u + 1} φ).val.map f
        ((eqToHom (dmConormalModule_def i hX hF)).val.app (op U₁)
          (dmConormalClass i hX hF U₁ x)) :=
    congrArg (fun m => m (dmConormalClass i hX hF U₁ x))
      ((eqToHom (dmConormalModule_def i hX hF)).val.naturality f)
  dsimp only [unop_op]
  rw [hnatE]
  erw [dmConormalClass_def, dmConormalClass_def]
  exact congrArg (fun m => m x)
    (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app _).val.naturality f)

private lemma dmConormalClass_vanishes_on_sq {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (U : (AlgebraicSpaceEtaleObject F.toSchPseudofunctor)ᵒᵖ)
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj U)
    (hx : x ∈ dmKerSqSub hX hF i U) :
    dmConormalClass i hX hF U.unop x = 0 := by
  induction U with | op U =>
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let A := dmConormalAmbientRing i hX hF
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app
      (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let K := cotangentKernelInSourceRing.{u + 1} φ
  let kerι := ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app (op U)).hom
  have hmem : dmConormalKernelInclusion i hX hF U x ∈ (dmStructureKer hX hF i (op U)) ^ 2 := by
    rw [dmConormalKernelInclusion_def]; exact hx
  rw [pow_two] at hmem
  obtain ⟨hInj, hSurj⟩ := dmConormalKernelSection_inj_surj hX hF i U
  have hLift : ∀ a : A.obj.obj (op U), a ∈ dmStructureKer hX hF i (op U) * dmStructureKer hX hF i (op U) →
      ∃ z : K.val.obj (op U), dmConormalKernelInclusion i hX hF U z = a ∧
        dmConormalClass i hX hF U z = 0 := by
    intro a ha
    refine Submodule.mul_induction_on ha (fun r hr s hs => ?_) (fun a₁ a₂ ih₁ ih₂ => ?_)
    ·
      obtain ⟨y, hy⟩ := hSurj s hs
      refine ⟨r • y, ?_, ?_⟩
      · let yA : A.obj.obj (op U) := kerι y
        let ryA : A.obj.obj (op U) := kerι (r • y)
        have hm : ryA = r * yA := (kerι.map_smul r y).trans (smul_eq_mul r yA)
        rw [dmConormalKernelInclusion_def]
        change ryA = r * s
        rw [hm]
        rw [dmConormalKernelInclusion_def] at hy
        exact congrArg (r * ·) hy
      · rw [dmConormalClass_smul, hr, zero_smul]
    ·
      obtain ⟨z₁, hz₁, hc₁⟩ := ih₁
      obtain ⟨z₂, hz₂, hc₂⟩ := ih₂
      refine ⟨z₁ + z₂, ?_, ?_⟩
      · have ha : (kerι (z₁ + z₂) : A.obj.obj (op U)) =
            (kerι z₁ : A.obj.obj (op U)) + (kerι z₂ : A.obj.obj (op U)) :=
          kerι.map_add z₁ z₂
        rw [dmConormalKernelInclusion_def]
        change (kerι (z₁ + z₂) : A.obj.obj (op U)) = a₁ + a₂
        rw [ha]
        rw [dmConormalKernelInclusion_def] at hz₁ hz₂
        exact congrArg₂ (· + ·) hz₁ hz₂
      · rw [dmConormalClass_add, hc₁, hc₂, add_zero]
  obtain ⟨z, hz, hcz⟩ := hLift _ hmem
  rw [hInj hz.symm]
  exact hcz

private theorem dmConormalClass_quotient_of_isLocallySurjective {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (hφ : Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism i hX hF).structureMap)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    (∀ y : (dmConormalModule i hX hF).val.obj (op V),
      ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
        ∃ x, dmConormalClass i hX hF V' x = (dmConormalModule i hX hF).val.map k.op y) ∧
    ∀ x, dmConormalClass i hX hF V x = 0 ↔
      ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
        (dmConormalAmbientRing i hX hF).obj.map k.op (dmConormalKernelInclusion i hX hF V x) ∈
          (RingHom.ker ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app
            (op V')).hom) ^ 2 := by
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.toSchPseudofunctor
  let A := dmConormalAmbientRing i hX hF
  let O_F := structureSheafCommRing F.toSchPseudofunctor
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app (ringCatSheaf O_F)
  letI : (PresheafOfModules.pushforward (F := 𝟭 _) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let K := cotangentKernelInSourceRing.{u + 1} φ
  let α := dmQuotRingMap hX hF i
  let P₀ := dmKerModSqPresheaf hX hF i
  have : Presheaf.IsLocallyInjective J α := dmQuotRingMap_isLocallyInjective hX hF i
  have : Presheaf.IsLocallySurjective J α := dmQuotRingMap_isLocallySurjective hX hF i hφ
  let Q : SheafOfModules.{u + 1} (ringCatSheaf O_F) := (PresheafOfModules.sheafification α).obj P₀
  let toQ : P₀ ⟶ (PresheafOfModules.restrictScalars α).obj Q.val :=
    (PresheafOfModules.sheafificationAdjunction α).unit.app P₀
  let π : K ⟶ (SheafOfModules.pushforward (F := 𝟭 _) ψ).obj Q :=
    { val :=
        { app := fun U =>
            let X_U := K.val.obj U
            let Y_U := ((SheafOfModules.pushforward (F := 𝟭 _) ψ).obj Q).val.obj U
            let fLin : @LinearMap _ _ _ _ (RingHom.id ((ringCatSheaf A).obj.obj U))
                X_U Y_U X_U.isAddCommGroup.toAddCommMonoid Y_U.isAddCommGroup.toAddCommMonoid
                X_U.isModule Y_U.isModule :=
              { toFun := fun x => toQ.app U (Submodule.Quotient.mk x)
                map_add' := fun x₁ x₂ => by
                  change toQ.app U (Submodule.Quotient.mk x₁ + Submodule.Quotient.mk x₂) = _
                  exact map_add (toQ.app U).hom _ _
                map_smul' := fun r x => by
                  let : Module ((dmQuotRingPresheaf hX hF i).obj U)
                      (K.val.obj U ⧸ dmKerSqSub hX hF i U) := dmKerModSqModule hX hF i U
                  exact (toQ.app U).hom.map_smul
                    (Ideal.Quotient.mk (dmStructureKer hX hF i U) r)
                    (Submodule.Quotient.mk x) }
            @ModuleCat.ofHom _ _ X_U Y_U X_U.isAddCommGroup X_U.isModule
              Y_U.isAddCommGroup Y_U.isModule fLin
          naturality := fun {U₁ U₂} f => by
            ext x
            have h := congrArg (fun m => m (Submodule.Quotient.mk x)) (toQ.naturality f)
            exact h } }
  let eMod := eqToIso (dmConormalModule_def i hX hF)
  let α_iso : dmConormalModule i hX hF ⟶ Q :=
    eMod.hom ≫ ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv K Q).symm π
  have hα_class : ∀ (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x : K.val.obj (op U)),
      α_iso.val.app (op U) (dmConormalClass i hX hF U x) =
        toQ.app (op U) (Submodule.Quotient.mk x) := by
    intro U x
    change (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv K Q).symm π).val.app (op U)
      ((eqToHom (dmConormalModule_def i hX hF)).val.app (op U) (dmConormalClass i hX hF U x)) = _
    rw [dmConormalClass_def]
    have h := ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv K Q).apply_symm_apply π
    rw [Adjunction.homEquiv_unit] at h
    exact congrArg (fun m => m.val.app (op U) x) h
  let β_pre : P₀ ⟶ (PresheafOfModules.restrictScalars α).obj (dmConormalModule i hX hF).val :=
    { app := fun U =>
        let X_U := P₀.obj U
        let Y_U := ((PresheafOfModules.restrictScalars α).obj (dmConormalModule i hX hF).val).obj U
        let fLin : @LinearMap _ _ _ _ (RingHom.id ((dmQuotRingPresheaf hX hF i).obj U))
            X_U Y_U X_U.isAddCommGroup.toAddCommMonoid Y_U.isAddCommGroup.toAddCommMonoid
            X_U.isModule Y_U.isModule :=
          { toFun := fun q => Quotient.liftOn q
              (fun x => dmConormalClass i hX hF U.unop x)
              (fun x₁ x₂ hx => by
                have hx' : x₁ - x₂ ∈ dmKerSqSub hX hF i U :=
                  (Submodule.Quotient.eq _).mp (Quotient.sound hx)
                have h0 := dmConormalClass_vanishes_on_sq hX hF i U (x₁ - x₂) hx'
                rw [dmConormalClass_sub, sub_eq_zero] at h0
                exact h0)
            map_add' := fun q₁ q₂ => by
              induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
              induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
              exact dmConormalClass_add hX hF i U.unop x₁ x₂
            map_smul' := fun r q => by
              induction r using Submodule.Quotient.induction_on with | _ a =>
              induction q using Submodule.Quotient.induction_on with | _ x =>
              induction U with | op U =>
              exact dmConormalClass_smul hX hF i U a x }
        @ModuleCat.ofHom _ _ X_U Y_U X_U.isAddCommGroup X_U.isModule
          Y_U.isAddCommGroup Y_U.isModule fLin
      naturality := fun {U₁ U₂} f => by
        induction U₁ with | op U₁ =>
        induction U₂ with | op U₂ =>
        ext q
        induction q using Submodule.Quotient.induction_on with | _ x =>
        exact dmConormalClass_nat hX hF i f x }
  let β_iso : Q ⟶ dmConormalModule i hX hF :=
    ((PresheafOfModules.sheafificationAdjunction α).homEquiv P₀ (dmConormalModule i hX hF)).symm β_pre
  have hβ_toQ : ∀ (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x : K.val.obj (op U)),
      β_iso.val.app (op U) (toQ.app (op U) (Submodule.Quotient.mk x)) =
        dmConormalClass i hX hF U x := by
    intro U x
    have h := ((PresheafOfModules.sheafificationAdjunction α).homEquiv P₀ (dmConormalModule i hX hF)).apply_symm_apply β_pre
    exact congrArg (fun m => m.app (op U) (Submodule.Quotient.mk x)) h
  have hαβ : α_iso ≫ β_iso = 𝟙 (dmConormalModule i hX hF) := by
    apply (cancel_epi eMod.inv).mp
    apply ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).homEquiv K _).injective
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Uop
    cases Uop with | op U =>
    ext x
    have hec : eMod.inv.val.app (op U)
        ((eqToHom (dmConormalModule_def i hX hF)).val.app (op U) (dmConormalClass i hX hF U x)) =
        dmConormalClass i hX hF U x :=
      congrArg (fun m => m.val.app (op U) (dmConormalClass i hX hF U x)) eMod.hom_inv_id
    change β_iso.val.app (op U) (α_iso.val.app (op U)
      (eMod.inv.val.app (op U) (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app K).val.app (op U) x))) =
      eMod.inv.val.app (op U) (((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) ψ).unit.app K).val.app (op U) x)
    rw [← dmConormalClass_def, hec, hα_class U x, hβ_toQ U x]
  have htoQ_surj : Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P₀.presheaf) :=
    inferInstance
  have htoQ_inj : Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P₀.presheaf) :=
    inferInstance
  constructor
  · intro y
    let q : Q.val.obj (op V) := α_iso.val.app (op V) y
    have hmem : Presheaf.imageSieve (CategoryTheory.toSheafify J P₀.presheaf) q ∈ J V :=
      htoQ_surj.imageSieve_mem q
    refine ⟨_, hmem, ?_⟩
    intro V' k hk
    rcases hk with ⟨z, hz⟩
    induction z using Submodule.Quotient.induction_on with | _ x =>
    refine ⟨x, ?_⟩
    have hnat : Q.val.map k.op q =
        α_iso.val.app (op V') ((dmConormalModule i hX hF).val.map k.op y) :=
      (congrArg (fun m => m y) (α_iso.val.naturality k.op)).symm
    have hz' : toQ.app (op V') (Submodule.Quotient.mk x) =
        α_iso.val.app (op V') ((dmConormalModule i hX hF).val.map k.op y) :=
      hz.trans hnat
    have hβ := congrArg (β_iso.val.app (op V')) hz'
    rw [hβ_toQ V' x] at hβ
    have hcomp : β_iso.val.app (op V')
        (α_iso.val.app (op V') ((dmConormalModule i hX hF).val.map k.op y)) =
        (dmConormalModule i hX hF).val.map k.op y :=
      congrArg (fun m => m.val.app (op V') ((dmConormalModule i hX hF).val.map k.op y)) hαβ
    exact hβ.trans hcomp
  · intro x
    constructor
    · intro hx0
      have hq0 : toQ.app (op V) (Submodule.Quotient.mk x) = 0 := by
        rw [← hα_class V x, hx0, map_zero]; rfl
      have hq0' : (CategoryTheory.toSheafify J P₀.presheaf).app (op V)
          (Submodule.Quotient.mk x : P₀.presheaf.obj (op V)) =
          (CategoryTheory.toSheafify J P₀.presheaf).app (op V) (0 : P₀.presheaf.obj (op V)) := by
        rw [map_zero]
        exact hq0
      have hmem := htoQ_inj.equalizerSieve_mem (X := op V)
        (Submodule.Quotient.mk x : P₀.presheaf.obj (op V)) (0 : P₀.presheaf.obj (op V)) hq0'
      refine ⟨_, hmem, ?_⟩
      intro V' k hk
      have hk' : Submodule.Quotient.mk (K.val.map k.op x) =
          (0 : K.val.obj (op V') ⧸ dmKerSqSub hX hF i (op V')) := by
        change P₀.presheaf.map k.op (Submodule.Quotient.mk x) = P₀.presheaf.map k.op 0 at hk
        rw [map_zero] at hk
        exact hk
      have hS' : K.val.map k.op x ∈ dmKerSqSub hX hF i (op V') :=
        (Submodule.Quotient.mk_eq_zero _).mp hk'
      have hnat := congrArg (fun m => m x)
        ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.naturality k.op)
      dsimp only [types_comp_apply] at hnat
      rw [dmConormalKernelInclusion_def]
      change A.obj.map k.op _ ∈ (dmStructureKer hX hF i (op V')) ^ 2
      erw [← hnat]
      exact hS'
    · rintro ⟨R, hR, hloc⟩
      let CF_T := (SheafOfModules.toSheaf _ ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).obj
        (dmConormalModule i hX hF)
      have hS_sep := (isSheaf_iff_isSheaf_of_type J CF_T.obj).mp CF_T.property R hR
      refine hS_sep.isSeparatedFor
        (fun V' k _ => (0 : (dmConormalModule i hX hF).val.obj (op V')))
        (dmConormalClass i hX hF V x) (0 : (dmConormalModule i hX hF).val.obj (op V)) ?_
        (fun V' k _ => ((dmConormalModule i hX hF).val.map k.op).hom.map_zero)
      intro V' k hk
      have hnatC : (dmConormalModule i hX hF).val.map k.op (dmConormalClass i hX hF V x) =
          dmConormalClass i hX hF V' (K.val.map k.op x) :=
        (dmConormalClass_nat hX hF i k.op x).symm
      have hnatK := congrArg (fun m => m x)
        ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.naturality k.op)
      dsimp only [types_comp_apply] at hnatK
      have hmemS : K.val.map k.op x ∈ dmKerSqSub hX hF i (op V') := by
        change ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app (op V'))
          (K.val.map k.op x) ∈ (dmStructureKer hX hF i (op V')) ^ 2
        change ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 _) ψ)).val.app (op V'))
          (K.val.map k.op x) = A.obj.map k.op _ at hnatK
        rw [hnatK]
        have hloc' := hloc k hk
        rw [dmConormalKernelInclusion_def] at hloc'
        exact hloc'
      change (dmConormalModule i hX hF).val.map k.op (dmConormalClass i hX hF V x) = 0
      rw [hnatC]
      exact dmConormalClass_vanishes_on_sq hX hF i (op V') (K.val.map k.op x) hmemS

end ConormalQuotientHelpers


section ClosedImmersionLocallySurjectiveHelpers

open Polynomial
attribute [local instance] CategoryTheory.uliftCategory

private lemma exists_monic_polynomial_map_eq {A B : Type u} [CommRing A] [CommRing B]
    (π : A →+* B) (hπ : Function.Surjective π) (f : B[X]) (hf : f.Monic) :
    ∃ fLift : A[X], fLift.Monic ∧ fLift.map π = f := by
  classical
  by_cases hSub : Subsingleton A
  · have : Subsingleton B := Function.Surjective.subsingleton hπ
    exact ⟨0, Polynomial.monic_of_subsingleton 0, Subsingleton.elim _ _⟩
  · haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp hSub
    let liftCoeff : ℕ → A := fun n =>
      if n = f.natDegree then 1
      else if n < f.natDegree then (hπ (f.coeff n)).choose
      else 0
    let fLift : A[X] := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (liftCoeff i)
    have hcoeff : ∀ n, fLift.coeff n = liftCoeff n := by
      intro n
      have hsum : fLift.coeff n = ∑ i ∈ Finset.range (f.natDegree + 1),
          (Polynomial.monomial i (liftCoeff i)).coeff n :=
        map_sum (Polynomial.lcoeff A n) _ _
      rw [hsum]
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ≤ f.natDegree
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hbn; simp [hbn]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
      · rw [Finset.sum_eq_zero]
        · have hne : n ≠ f.natDegree := fun h => hn (le_of_eq h)
          have hlt : ¬ n < f.natDegree := fun h => hn (le_of_lt h)
          simp [liftCoeff, hne, hlt]
        · intro b hb
          have hbn : b ≠ n := fun h => hn (Nat.lt_succ_iff.mp (h ▸ Finset.mem_range.mp hb))
          simp [hbn]
    have hdeg : fLift.natDegree = f.natDegree := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => ?_)
        rw [hcoeff]
        have hne : n ≠ f.natDegree := ne_of_gt hn
        have hlt : ¬ n < f.natDegree := not_lt_of_gt hn
        simp [liftCoeff, hne, hlt]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hcoeff]
        simp [liftCoeff]
    refine ⟨fLift, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]
      simp [liftCoeff]
    · ext n
      rw [Polynomial.coeff_map, hcoeff]
      by_cases h1 : n = f.natDegree
      · subst h1; simp [liftCoeff, hf.leadingCoeff]
      · by_cases h2 : n < f.natDegree
        · simp [liftCoeff, h1, h2, (hπ (f.coeff n)).choose_spec]
        · have hgt : f.natDegree < n := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h1)
          simp [liftCoeff, h1, h2, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma standardEtalePair_lift_surjective {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C]
    (π : A →+* B) (hπ : Function.Surjective π)
    [Algebra B C] [Algebra.Etale B C]
    (Q : Ideal C) [Q.IsPrime] :
    ∃ (h : C) (_ : h ∉ Q) (D : Type u) (_ : CommRing D) (_ : Algebra A D)
      (_ : Algebra.Etale A D) (q : D →+* Localization.Away h),
      Function.Surjective q ∧
      q.comp (algebraMap A D) = (algebraMap B (Localization.Away h)).comp π := by
  haveI : Algebra.FinitePresentation B C := inferInstance
  haveI : Algebra.IsEtaleAt B Q := inferInstance
  obtain ⟨h, hhQ, hStd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) Q
  obtain ⟨P⟩ := hStd.1
  obtain ⟨fLift, hfLift_monic, hfLift_map⟩ := exists_monic_polynomial_map_eq π hπ P.f P.monic_f
  obtain ⟨gLift, hgLift_map⟩ := Polynomial.map_surjective π hπ P.g
  let PLift : StandardEtalePair A :=
    { f := fLift
      monic_f := hfLift_monic
      g := gLift * Polynomial.derivative fLift
      cond := ⟨gLift, 0, 1, by simp [mul_comm]⟩ }
  letI : Algebra A (Localization.Away h) :=
    RingHom.toAlgebra ((algebraMap B (Localization.Away h)).comp π)
  have haeval : ∀ p : A[X], Polynomial.aeval P.x p = Polynomial.aeval P.x (p.map π) := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have hHasMap : PLift.HasMap P.x := by
    refine ⟨?_, ?_⟩
    · change Polynomial.aeval P.x fLift = 0
      rw [haeval fLift, hfLift_map]
      exact P.hasMap.1
    · change IsUnit (Polynomial.aeval P.x (gLift * Polynomial.derivative fLift))
      rw [map_mul, haeval gLift, hgLift_map, haeval (Polynomial.derivative fLift),
        ← Polynomial.derivative_map, hfLift_map]
      exact P.hasMap.2.mul P.hasMap.isUnit_derivative_f
  let qAlg : PLift.Ring →ₐ[A] Localization.Away h := PLift.lift P.x hHasMap
  have hqSurj : Function.Surjective qAlg := by
    have hSub : ∀ r : B, ∃ d : PLift.Ring, qAlg d = algebraMap B (Localization.Away h) r := by
      intro r
      obtain ⟨a, rfl⟩ := hπ r
      exact ⟨algebraMap A PLift.Ring a, qAlg.commutes a⟩
    have hPoly : ∀ p : B[X], ∃ d : PLift.Ring, qAlg d = Polynomial.aeval P.x p := by
      intro p
      obtain ⟨pLift, rfl⟩ := Polynomial.map_surjective π hπ p
      refine ⟨Polynomial.aeval PLift.X pLift, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, PLift.lift_X, haeval pLift]
    intro y
    obtain ⟨z, rfl⟩ := P.lift_bijective.surjective y
    induction z using Submodule.Quotient.induction_on with | _ poly =>
    induction poly using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      exact ⟨d₁ + d₂, by rw [map_add, hd₁, hd₂]; exact (map_add (P.lift P.x P.hasMap) _ _).symm⟩
    | monomial n c =>
      obtain ⟨dc, hdc⟩ := hPoly c
      -- We need an element of PLift.Ring mapping to (aeval P.x P.g)⁻¹
      obtain ⟨df', hdf'⟩ := hPoly (Polynomial.derivative P.f)
      let yLift : PLift.Ring := Ideal.Quotient.mk _ Polynomial.X
      have hyLift_mul : qAlg (yLift * df') * Polynomial.aeval P.x P.g = 1 := by
        have h1 : Polynomial.aeval PLift.X PLift.g * yLift = 1 := PLift.aeval_X_g_mul_mk_X
        have h2 := congrArg qAlg h1
        rw [map_mul, map_one, ← Polynomial.aeval_algHom_apply, PLift.lift_X] at h2
        change (Polynomial.aeval P.x (gLift * Polynomial.derivative fLift)) * qAlg yLift = 1 at h2
        rw [map_mul, haeval gLift, hgLift_map, haeval (Polynomial.derivative fLift),
          ← Polynomial.derivative_map, hfLift_map] at h2
        rw [map_mul, hdf']
        linear_combination h2
      have hInv : qAlg (yLift * df') = ↑(P.hasMap.2.unit⁻¹) := by
        apply P.hasMap.2.mul_right_cancel
        rw [hyLift_mul]
        exact (P.hasMap.2.val_inv_mul).symm
      refine ⟨dc * (yLift * df') ^ n, ?_⟩
      rw [map_mul, map_pow, hdc, hInv]
      change _ = P.lift P.x P.hasMap (Ideal.Quotient.mk _ (Polynomial.monomial n c))
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change _ = Polynomial.aevalAeval P.x ↑(P.hasMap.2.unit⁻¹) (Polynomial.C c * Polynomial.X ^ n)
      simp [Polynomial.aevalAeval]
  exact ⟨h, hhQ, PLift.Ring, inferInstance, inferInstance, inferInstance, qAlg.toRingHom,
    hqSurj, qAlg.comp_algebraMap⟩

private lemma structureMap_eval_on_sectionPair {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (sp : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V))
    (t₀ : globalFunctions W.V.obj) :
    ∃ a : (dmConormalAmbientRing i hX hF).obj.obj (op V),
      (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op V) a =
        ((sheafificationAdjunction (etaleTopology F.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
          (structurePresheaf F.toSchPseudofunctor)).app (op V)
          (globalFunctionsMap sp.1.hom t₀) := by
  let g := inducedEtaleGeometricMorphism i hX hF
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology F.toSchPseudofunctor
  let Y := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)
  let id_sh : Y.obj.obj (op W) := (toSheafify J (yoneda.obj W)).app (op W) (𝟙 W)
  let ι_W : (sectionPairFunctor i hX hF).obj W ⟶ g.L.obj Y :=
    (g.adj.unit.app Y).hom.app (op W) id_sh
  let p_L : (g.L.obj Y).obj.obj (op V) := ι_W.hom.app (op V) sp
  let t : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W) :=
    ((sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
      (structurePresheaf X.toSchPseudofunctor)).app (op W) t₀
  refine ⟨dmConormalPulledBackFunction i hX hF p_L t, ?_⟩
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  -- φ (dmConormalPulledBackFunction p_L t) = cotangentPulledBackRingSections g φ p_L t
  have h1 := (cotangentPulledBackRingSections_exists g φ p_L).choose_spec t
  have h2 := (cotangentPulledBackRingSections_exists g (𝟙 (dmConormalAmbientRing i hX hF)) p_L).choose_spec t
  change cotangentPulledBackRingSections g φ p_L t = _ at h1
  change cotangentPulledBackRingSections g (𝟙 (dmConormalAmbientRing i hX hF)) p_L t = _ at h2
  have hcomp : φ.hom.app (op V) (dmConormalPulledBackFunction i hX hF p_L t) =
      cotangentPulledBackRingSections g φ p_L t := by
    erw [dmConormalPulledBackFunction_def]
    change φ.hom.app (op V) (cotangentPulledBackRingSections g (𝟙 (dmConormalAmbientRing i hX hF)) p_L t) = _
    rw [h1, h2]
    let FsA := (sheafCompose K (forget CommRingCat.{u + 1})).obj (dmConormalAmbientRing i hX hF)
    let FsF := (sheafCompose K (forget CommRingCat.{u + 1})).obj (structureSheafCommRing F.toSchPseudofunctor)
    let m : FsA ⟶ FsF := (sheafCompose K (forget CommRingCat.{u + 1})).map φ
    have hnat : ∀ (x : (g.R.obj FsA).obj.obj (op W)),
        m.hom.app (op V) (evaluateDirectImageSection (F := FsA) g p_L x) =
          evaluateDirectImageSection (F := FsF) g p_L ((g.R.map m).hom.app (op W) x) := by
      intro x
      unfold evaluateDirectImageSection
      rw [← yonedaEquiv_symm_naturality_right]
      erw [(sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right_symm
        _ (g.R.map m)]
      erw [g.adj.homEquiv_naturality_right_symm _ m]
      rfl
    have htr : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ φ =
        (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _
          (𝟙 (dmConormalAmbientRing i hX hF)) ≫ (Sheaf.ringedDirectImage g).map φ := by
      rw [← (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv_naturality_right
        (𝟙 (dmConormalAmbientRing i hX hF)) φ]
      erw [Category.id_comp]
    rw [htr]
    exact hnat _
  rw [hcomp, h1]
  have htrφ : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ φ =
      structureSheafRingMap i hX hF :=
    ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _).apply_symm_apply _
  rw [htrφ]
  have hval : (structureSheafRingMap i hX hF).hom.app (op W) t =
      sectionwiseValue i hX hF W t₀ := by
    let sm : (presheafToSheaf J CommRingCat.{u + 1}).obj (structurePresheaf X.toSchPseudofunctor) ⟶
        (Sheaf.ringedDirectImage g).obj (structureSheafCommRing F.toSchPseudofunctor) :=
      structureSheafRingMap i hX hF
    have hsm : ((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor)
        ((Sheaf.ringedDirectImage g).obj (structureSheafCommRing F.toSchPseudofunctor))) sm =
        (sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
          (structurePresheaf X.toSchPseudofunctor) ≫ (sheafToPresheaf J CommRingCat.{u + 1}).map sm :=
      (sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv_unit _ _ sm
    have hsm2 : (((sheafificationAdjunction J CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor)
        ((Sheaf.ringedDirectImage g).obj (structureSheafCommRing F.toSchPseudofunctor))) sm).app (op W) t₀ =
        sectionwiseValue i hX hF W t₀ := by
      dsimp only [sm, structureSheafRingMap]
      rw [Equiv.apply_symm_apply]
      rfl
    exact (congrArg (fun m => m.app (op W) t₀) hsm).symm.trans hsm2
  rw [hval]
  -- Now evaluateDirectImageSection g p_L (sectionwiseValue i hX hF W t₀) = (sectionwiseValue ...).hom.app (op V) sp
  let FsF := (sheafCompose K (forget CommRingCat.{u + 1})).obj (structureSheafCommRing F.toSchPseudofunctor)
  let f : (sectionPairFunctor i hX hF).obj W ⟶ FsF := sectionwiseValue i hX hF W t₀
  let h : g.L.obj Y ⟶ FsF := (g.adj.homEquiv Y FsF).symm
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) (g.R.obj FsF)).symm
      (yonedaEquiv.symm f))
  have hfac : ι_W ≫ h = f := by
    have h1 := (g.adj.homEquiv Y FsF).apply_symm_apply
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) (g.R.obj FsF)).symm
        (yonedaEquiv.symm f))
    rw [Adjunction.homEquiv_unit] at h1
    have h2 := congrArg (fun m => m.hom.app (op W) id_sh) h1
    have h3 : (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
        (g.R.obj FsF)).symm (yonedaEquiv.symm f)).hom.app (op W) id_sh = f := by
      have ha := ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
        (g.R.obj FsF)).apply_symm_apply (yonedaEquiv.symm f)
      rw [Adjunction.homEquiv_unit] at ha
      refine (congrArg (fun m => m.app (op W) (𝟙 W)) ha).trans ?_
      exact congrArg (fun m => m f) ((g.R.obj FsF).obj.map_id (op W))
    exact h2.trans h3
  exact congrArg (fun m => m.hom.app (op V) sp) hfac


private lemma shrink_to_affineOpen {K : Type u} [Field K] {S : Scheme.{u}}
    (p : Spec (CommRingCat.of K) ⟶ S) :
    ∃ (W : S.Opens) (_ : IsAffine W.toScheme) (p' : Spec (CommRingCat.of K) ⟶ W.toScheme),
      p' ≫ W.ι = p := by
  let k₀ : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨W, hWaff, hmem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p k₀) trivial
  have hrange : Set.range p ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : z = k₀ := Subsingleton.elim z k₀
    rw [hz]
    exact hmem
  exact ⟨W, hWaff, IsOpenImmersion.lift W.ι p hrange, IsOpenImmersion.lift_fac _ _ _⟩

private lemma ulift_discrete_eq_charts {α : Type u} (x : ULift.{u + 1} (Discrete α)) :
    x = ULift.up (Discrete.mk x.down.as) := by
  cases x with | up x =>
  cases x with | mk x => rfl

private lemma globalFunctionsMap_surjective_of_specMap {D C : Type u} [CommRing D] [CommRing C]
    (q : D →+* C) (hq : Function.Surjective q) :
    Function.Surjective (globalFunctionsMap (yoneda.map (Spec.map (CommRingCat.ofHom q)))) := by
  let f : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of D) := Spec.map (CommRingCat.ofHom q)
  have hsq : f.appTop.hom.comp (representedGlobalSectionsEvaluation (Spec (CommRingCat.of D))).toRingHom =
      (representedGlobalSectionsEvaluation (Spec (CommRingCat.of C))).toRingHom.comp
        (globalFunctionsMap (yoneda.map f)) := by
    ext s
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change Scheme.Γ.map f.op (s.1 (Functor.elementsMk (yoneda.obj _) (op _) (𝟙 _))) =
      (globalFunctionsMap (yoneda.map f) s).1 (Functor.elementsMk (yoneda.obj _) (op _) (𝟙 _))
    rw [globalFunctionsMap_apply_val]
    exact s.2 (j := Functor.elementsMk (yoneda.obj _) (op _) (𝟙 _))
      (j' := Functor.elementsMk (yoneda.obj _) (op _) (𝟙 _ ≫ f))
      { hom := f.op, map_val := by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp }
  have hfSurj : Function.Surjective f.appTop.hom := by
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)
    intro y
    obtain ⟨d, hd⟩ := hq ((Scheme.ΓSpecIso (CommRingCat.of C)).hom y)
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of D)).inv d, ?_⟩
    have h1 := congrArg (fun m => m d) hnat
    dsimp only [types_comp_apply] at h1
    change (Scheme.ΓSpecIso (CommRingCat.of C)).inv (q d) =
      f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of D)).inv d) at h1
    rw [← h1]
    change (Scheme.ΓSpecIso (CommRingCat.of C)).inv (q d) = y
    rw [hd]
    exact congrArg (fun m => m y) (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id
  intro s
  obtain ⟨r, hr⟩ := hfSurj (representedGlobalSectionsEvaluation _ s)
  refine ⟨(representedGlobalSectionsEvaluation _).symm r, ?_⟩
  apply (representedGlobalSectionsEvaluation _).injective
  have h1 := congrArg (fun m => m ((representedGlobalSectionsEvaluation _).symm r)) hsq
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at h1
  exact h1.symm.trans hr

private def ofPresheafHom_comp_iso {P Q R : Scheme.{u}ᵒᵖ ⥤ Type u} (a : P ⟶ Q) (b : Q ⟶ R) :
    @Iso ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P) ⟶
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R))
      (Pseudofunctor.StrongTrans.homCategory
        (F := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P)
        (G := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom a) (ofPresheafHom b))
      (ofPresheafHom (a ≫ b)) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun {x₁ x₂} m => by
        cases x₁ with | up x₁ => cases x₂ with | up x₂ =>
        cases x₁ with | mk x₁ => cases x₂ with | mk x₂ =>
        have h := Discrete.eq_of_hom m; subst h; rfl)))
    (fun _ => by apply Cat.Hom₂.ext; ext _; rfl)

private def strongTrans_iso_ofPresheafHom {P Q : Scheme.{u}ᵒᵖ ⥤ Type u}
    (f : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).StrongTrans
         (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q)) :
    @Iso ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P) ⟶
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q))
      (Pseudofunctor.StrongTrans.homCategory
        (F := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P)
        (G := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q))
      f (ofPresheafHom (homOfStrongTrans f)) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun c => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => eqToIso (ulift_discrete_eq_charts ((f.app c).toFunctor.obj x)))
      (fun {x₁ x₂} m => by
        cases x₁ with | up x₁ => cases x₂ with | up x₂ =>
        cases x₁ with | mk x₁ => cases x₂ with | mk x₂ =>
        have h := Discrete.eq_of_hom m; subst h; rfl)))
    (fun _ => by apply Cat.Hom₂.ext; ext _; exact Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma closedImmersion_scheme_lift {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {i : StackInGroupoids.Hom F X} (hi : Stack.IsClosedImmersion i)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (x : Points V.V.obj) :
    ∃ (W_obj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (V_obj : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (k : V_obj ⟶ V)
      (sp : ((sectionPairFunctor i hX hF).obj W_obj).obj.obj (op V_obj)),
      (∃ y : Points V_obj.V.obj, Points.map k.φ.hom y = x) ∧
      Function.Surjective (globalFunctionsMap sp.1.hom) := by
  -- 1. Represent x by an algebraically closed field point tV : T ⟶ V.V.
  obtain ⟨⟨K₀, hK₀, x₀⟩, hx₀⟩ := x.exists_rep
  obtain ⟨k_field, hk_field, ⟨eK₀⟩⟩ := hK₀
  letI : Field k_field := hk_field.toField
  let K : Type u := AlgebraicClosure k_field
  let T : Scheme.{u} := Spec (CommRingCat.of K)
  have hTField : IsSpecOfField T := ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl T⟩⟩
  let eK_ring : k_field ⟶ CommRingCat.of K :=
    @CommRingCat.ofHom k_field (CommRingCat.of K) k_field.commRing _
      { toFun := algebraMap k_field K
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
  let eK : T ⟶ K₀ := Spec.map eK_ring ≫ eK₀.inv
  let tV : V.V.obj.obj (op T) := V.V.obj.map eK.op x₀
  let tV_hom : yoneda.obj T ⟶ V.V.obj := yonedaEquiv.symm tV
  have hxT : Points.mk ⟨T, hTField, tV⟩ = x := by
    rw [← hx₀]
    exact Points.sound ⟨T, hTField, 𝟙 T, eK, by simp [tV]⟩
  -- 2. Lift i(V.v(tV)) to an affine étale chart W₀ of X.
  obtain ⟨U_X, a_X, haEt, haSurj⟩ := hX.exists_etale_atlas
  let gx : StackInGroupoids.Hom (schemeStack T) X :=
    ((ofPresheafHom tV_hom).vcomp V.v).vcomp i
  obtain ⟨y_lift, ⟨ey⟩⟩ := etaleSurjective_geomPointLift a_X haEt haSurj K gx
  let s_UX : T ⟶ U_X := yoneda.preimage (homOfStrongTrans y_lift)
  have hsUX_obj : (y_lift.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      ULift.up (Discrete.mk s_UX) := by
    have hpre : yoneda.map s_UX = homOfStrongTrans y_lift := yoneda.map_preimage _
    have happ := congrArg (fun φ : yoneda.obj T ⟶ yoneda.obj U_X => φ.app (op T) (𝟙 T)) hpre
    have hs1 : (yoneda.map s_UX).app (op T) (𝟙 T) = s_UX := Category.id_comp s_UX
    have h2 : pt (yoneda.obj U_X) ((y_lift.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) = s_UX :=
      happ.symm.trans hs1
    rcases h : (y_lift.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) with ⟨⟨s'⟩⟩
    rw [h] at h2
    exact congrArg (fun z => ULift.up (Discrete.mk z)) h2
  obtain ⟨W₀, hW₀aff, s, hs⟩ := shrink_to_affineOpen s_UX
  haveI : IsAffine W₀.toScheme := hW₀aff
  let w : StackInGroupoids.Hom (schemeStack W₀.toScheme) X :=
    (ofPresheafHom (yoneda.map W₀.ι)).vcomp a_X
  have hwEt : IsRepresentableWith (HoldsViaSome @Etale) w :=
    compositionRepresentableEtale _ a_X
      ((isEtaleSpaceHom_iff (AlgSpace.ofScheme.map W₀.ι)).1 ((schemeYoneda_morphism_isEtale_iff _ _ W₀.ι).mp inferInstance)) haEt
  let x₀_F := (V.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk tV))
  have htV_id : tV_hom.app (op T) (𝟙 T) = tV := Equiv.apply_symm_apply yonedaEquiv tV
  let es : (w.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk s)) ≅
      (i.app ⟨op T⟩).toFunctor.obj x₀_F :=
    (a_X.app ⟨op T⟩).toFunctor.mapIso (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z)) hs)) ≪≫
      (a_X.app ⟨op T⟩).toFunctor.mapIso (eqToIso hsUX_obj.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ey ⟨op T⟩)).app
        (ULift.up (Discrete.mk (𝟙 T))) ≪≫
      (i.app ⟨op T⟩).toFunctor.mapIso
        ((V.v.app ⟨op T⟩).toFunctor.mapIso (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z)) htV_id)))
  -- 3. Pull back i along w : W₀ ⟶ X to get a closed immersion of affine schemes j : Z ↪ W₀.
  obtain ⟨R, hR_ci⟩ := hi.2.2 W₀.toScheme w
  let Z : Scheme.{u} := hR_ci.1.pullback (𝟙 (yoneda.obj W₀.toScheme))
  let j : Z ⟶ W₀.toScheme := hR_ci.1.snd (𝟙 (yoneda.obj W₀.toScheme))
  let eZ_pb : IsPullback (hR_ci.1.fst (𝟙 (yoneda.obj W₀.toScheme))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj W₀.toScheme)) := hR_ci.1.isPullback (𝟙 (yoneda.obj W₀.toScheme))
  have : AlgebraicGeometry.IsClosedImmersion j := hR_ci.2 _ _ _ eZ_pb
  have : IsAffine Z := isAffine_of_isAffineHom j
  have hjSurj : Function.Surjective j.appTop.hom :=
    Scheme.Hom.app_surjective j ⊤ (isAffineOpen_top W₀.toScheme)
  let eZ_inv : R.space ⟶ yoneda.obj Z := eZ_pb.lift (𝟙 R.space) R.toBase (by simp)
  let eZ : yoneda.obj Z ≅ R.space :=
    { hom := hR_ci.1.fst (𝟙 (yoneda.obj W₀.toScheme))
      inv := eZ_inv
      hom_inv_id := eZ_pb.hom_ext
        (by rw [Category.assoc, eZ_pb.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, eZ_pb.lift_snd, eZ_pb.w, Category.comp_id, Category.id_comp])
      inv_hom_id := eZ_pb.lift_fst _ _ _ }
  have hj_map : yoneda.map j = eZ.hom ≫ R.toBase := by
    have hw := eZ_pb.w
    rw [Category.comp_id] at hw
    exact hw.symm
  let Rspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let pr₁ : (ofAlgSpace Rspace).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor :=
    R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i w)
  have hpr₁Et : IsRepresentableWith (HoldsViaSome @Etale) pr₁ :=
    SpaceRep.firstProjection_isRepresentableWith R F.isGroupoid hwEt
  let eZ_alg : AlgSpace.ofScheme.obj Z ≅ Rspace :=
    { hom := ObjectProperty.homMk eZ.hom
      inv := ObjectProperty.homMk eZ.inv
      hom_inv_id := ObjectProperty.hom_ext _ eZ.hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext _ eZ.inv_hom_id }
  have : IsIso eZ.hom := Iso.isIso_hom eZ
  have heZ_rr : yoneda.relativelyRepresentable eZ.hom :=
    fun S f => ⟨S, 𝟙 S, f ≫ eZ.inv, IsPullback.of_vert_isIso ⟨by simp⟩⟩
  have heZ_pb_iso : ∀ {S S' : Scheme.{u}} (g : yoneda.obj S ⟶ R.space)
      (fst : yoneda.obj S' ⟶ yoneda.obj Z) (snd : S' ⟶ S),
      IsPullback fst (yoneda.map snd) eZ.hom g → IsIso snd := by
    intro S S' g fst snd hpb
    have hinv : IsIso (yoneda.map snd) :=
      ⟨⟨hpb.lift (g ≫ eZ.inv) (𝟙 (yoneda.obj S)) (by simp),
        hpb.hom_ext
          (by rw [Category.assoc, hpb.lift_fst, Category.id_comp, ← hpb.w_assoc, eZ.hom_inv_id, Category.comp_id])
          (by rw [Category.assoc, hpb.lift_snd, Category.comp_id, Category.id_comp]),
        hpb.lift_snd _ _ _⟩⟩
    exact isIso_of_fully_faithful yoneda snd
  have heZ_et : IsEtaleSpaceHom eZ_alg.hom :=
    isEtaleSpaceHom_of_etaleAtlas eZ_alg.hom
      ⟨⟨heZ_rr, fun S S' g fst snd hpb => by haveI := heZ_pb_iso g fst snd hpb; infer_instance⟩,
       ⟨heZ_rr, fun S S' g fst snd hpb => by haveI := heZ_pb_iso g fst snd hpb; infer_instance⟩⟩
  -- Actually eZ_alg is an isomorphism so ofPresheafHom eZ.hom is representable etale!
  let z : StackInGroupoids.Hom (schemeStack Z) F := (ofPresheafHom eZ.hom).vcomp pr₁
  have hzEt : IsRepresentableWith (HoldsViaSome @Etale) z :=
    compositionRepresentableEtale _ pr₁ ((isEtaleSpaceHom_iff _).1 heZ_et) hpr₁Et
  let c₁ : Limits.CategoricalPullback (i.app ⟨op T⟩).toFunctor (w.app ⟨op T⟩).toFunctor :=
    ⟨x₀_F, ULift.up (Discrete.mk s), es.symm⟩
  have : (R.equiv (op T)).IsEquivalence := R.isEquivalence (op T)
  let ξObj := (R.equiv (op T)).objPreimage c₁
  let eξ := (R.equiv (op T)).objObjPreimageIso c₁
  let ξ : R.space.obj (op T) := pt R.space ξObj
  have hξObj : ξObj = ULift.up (Discrete.mk ξ) := ulift_discrete_eq_charts ξObj
  let tZ : T ⟶ Z := eZ.inv.app (op T) ξ
  have htZ_eZ : eZ.hom.app (op T) tZ = ξ :=
    congrArg (fun m => m ξ) (congrArg (fun φ : R.space ⟶ R.space => φ.app (op T)) eZ.inv_hom_id)
  have htZ_j : tZ ≫ j = s := by
    have h1 : (yoneda.map j).app (op T) tZ = (eZ.hom ≫ R.toBase).app (op T) tZ :=
      congrArg (fun φ : yoneda.obj Z ⟶ yoneda.obj W₀.toScheme => φ.app (op T) tZ) hj_map
    change tZ ≫ j = R.toBase.app (op T) (eZ.hom.app (op T) tZ) at h1
    rw [h1, htZ_eZ]
    have h2 : R.toBase.app (op T) ξ = pt (yoneda.obj W₀.toScheme) ((R.equiv (op T)).obj ξObj).snd := by
      rw [hξObj]; rfl
    exact h2.trans (hom_eq (yoneda.obj W₀.toScheme) eξ.hom.snd)
  have hztZ : (z.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk tZ)) =
      ((R.equiv (op T)).obj ξObj).fst := by
    rw [hξObj]
    change ((R.equiv (op T)).obj (ULift.up (Discrete.mk (eZ.hom.app (op T) tZ)))).fst = _
    rw [htZ_eZ]
  let ezt : (z.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk tZ)) ≅ x₀_F :=
    eqToIso hztZ ≪≫
      { hom := eξ.hom.fst
        inv := eξ.inv.fst
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.hom_inv_id
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.inv_hom_id }
  let η_Z := spaceRep_modification R eZ.hom j hj_map
  -- 4. Pull back V.v : V ⟶ F along z : Z ⟶ F to get an affine étale scheme C₀ ⟶ Z over V.
  obtain ⟨R₂, π₂, hEt₂⟩ := V.isEtale.2.2 Z z
  let U₂ : Scheme.{u} := π₂.U
  let f₂ : U₂ ⟶ Z := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hf₂_map : yoneda.map f₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
  haveI : Etale f₂ := hEt₂
  let R₂space : AlgSpace.{u} := ⟨R₂.space, R₂.isAlgebraicSpace⟩
  let pr₁₂ : (ofAlgSpace R₂space).toSchPseudofunctor.StrongTrans (ofAlgSpace V.V).toSchPseudofunctor :=
    R₂.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.v z)
  let k₂_trans : StackInGroupoids.Hom (schemeStack U₂) (ofAlgSpace V.V) :=
    (ofPresheafHom π₂.a).vcomp pr₁₂
  let k₂ : yoneda.obj U₂ ⟶ V.V.obj := homOfStrongTrans k₂_trans
  let c₂ : Limits.CategoricalPullback (V.v.app ⟨op T⟩).toFunctor (z.app ⟨op T⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk tV), ULift.up (Discrete.mk tZ), ezt.symm⟩
  have : (R₂.equiv (op T)).IsEquivalence := R₂.isEquivalence (op T)
  let ξ₂Obj := (R₂.equiv (op T)).objPreimage c₂
  let eξ₂ := (R₂.equiv (op T)).objObjPreimageIso c₂
  let ξ₂ : R₂.space.obj (op T) := pt R₂.space ξ₂Obj
  have hξ₂Obj : ξ₂Obj = ULift.up (Discrete.mk ξ₂) := ulift_discrete_eq_charts ξ₂Obj
  have hξ₂Base : R₂.toBase.app (op T) ξ₂ = tZ := by
    have h1 : R₂.toBase.app (op T) ξ₂ = pt (yoneda.obj Z) ((R₂.equiv (op T)).obj ξ₂Obj).snd := by
      rw [hξ₂Obj]; rfl
    exact h1.trans (hom_eq (yoneda.obj Z) eξ₂.hom.snd)
  let ξ₂Map : yoneda.obj T ⟶ R₂.space := yonedaEquiv.symm ξ₂
  let hr₂ := π₂.isEtaleAtlas.relativelyRepresentable
  haveI : Etale (hr₂.snd ξ₂Map) := π₂.isEtaleAtlas.etale_snd ξ₂Map
  have hq₂Surj : Surjective (hr₂.snd ξ₂Map) := π₂.isEtaleAtlas.surjective_snd ξ₂Map
  haveI : LocallyOfFiniteType (hr₂.snd ξ₂Map) := inferInstance
  obtain ⟨z₂₀, -⟩ := hq₂Surj.surj (IsLocalRing.closedPoint K)
  obtain ⟨w₂, hw₂, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (hr₂.snd ξ₂Map) ⟨z₂₀, trivial⟩
  let tU₂ : T ⟶ U₂ := w₂ ≫ yoneda.preimage (hr₂.fst ξ₂Map)
  have hπ₂t : π₂.a.app (op T) tU₂ = ξ₂ := by
    have hmap : yoneda.map tU₂ ≫ π₂.a = ξ₂Map := by
      calc yoneda.map tU₂ ≫ π₂.a
          = yoneda.map w₂ ≫ (yoneda.map (yoneda.preimage (hr₂.fst ξ₂Map)) ≫ π₂.a) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = yoneda.map w₂ ≫ (hr₂.fst ξ₂Map ≫ π₂.a) := by rw [yoneda.map_preimage]
        _ = yoneda.map w₂ ≫ (yoneda.map (hr₂.snd ξ₂Map) ≫ ξ₂Map) := by rw [hr₂.w ξ₂Map]
        _ = (yoneda.map w₂ ≫ yoneda.map (hr₂.snd ξ₂Map)) ≫ ξ₂Map := by rw [Category.assoc]
        _ = yoneda.map (w₂ ≫ hr₂.snd ξ₂Map) ≫ ξ₂Map := by rw [← CategoryTheory.Functor.map_comp]
        _ = ξ₂Map := by rw [hw₂, CategoryTheory.Functor.map_id, Category.id_comp]
    have happ := congrArg (fun φ : yoneda.obj T ⟶ R₂.space => φ.app (op T) (𝟙 T)) hmap
    have hL : (yoneda.map tU₂ ≫ π₂.a).app (op T) (𝟙 T) = π₂.a.app (op T) tU₂ := by
      change π₂.a.app (op T) (𝟙 T ≫ tU₂) = _; rw [Category.id_comp]
    exact hL.symm.trans (happ.trans (Equiv.apply_symm_apply yonedaEquiv ξ₂))
  have hk₂t : k₂.app (op T) tU₂ = tV := by
    have h1 : k₂.app (op T) tU₂ = pt V.V.obj ((R₂.equiv (op T)).obj ξ₂Obj).fst := by
      rw [hξ₂Obj]
      change pt V.V.obj ((R₂.equiv (op T)).obj (ULift.up (Discrete.mk (π₂.a.app (op T) tU₂)))).fst = _
      rw [hπ₂t]
    exact h1.trans (hom_eq V.V.obj eξ₂.hom.fst)
  let η₂ := spaceRep_modification R₂ π₂.a f₂ hf₂_map
  -- Shrink U₂ to an affine open C₀ containing tU₂.
  obtain ⟨C₀, hC₀aff, tC₀, htC₀⟩ := shrink_to_affineOpen tU₂
  haveI : IsAffine C₀.toScheme := hC₀aff
  let f_C : C₀.toScheme ⟶ Z := C₀.ι ≫ f₂
  haveI : Etale f_C := inferInstance
  -- 5. Apply standardEtalePair_lift_surjective to Γ(W₀) ↠ Γ(Z) → Γ(C₀) at the prime Q of tC₀.
  let A := Γ(W₀.toScheme, ⊤)
  let B := Γ(Z, ⊤)
  let C := Γ(C₀.toScheme, ⊤)
  letI : Algebra B C := RingHom.toAlgebra f_C.appTop.hom
  have hEtBC : Algebra.Etale B C := by
    rw [← RingHom.etale_algebraMap]
    have h1 := f_C.etale_appLE (isAffineOpen_top Z) (isAffineOpen_top C₀.toScheme) (by simp)
    have h2 : f_C.appLE ⊤ ⊤ (by simp) = f_C.appTop := by
      rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
      change f_C.app ⊤ ≫ C₀.toScheme.presheaf.map (𝟙 _) = f_C.app ⊤ ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rwa [h2] at h1
  let Q : Ideal C := (C₀.toScheme.isoSpec.hom (tC₀ (IsLocalRing.closedPoint K))).asIdeal
  haveI : Q.IsPrime := (C₀.toScheme.isoSpec.hom (tC₀ (IsLocalRing.closedPoint K))).isPrime
  obtain ⟨h, hhQ, D, _, _, hEtAD, q, hqSurj, hqComm⟩ :=
    standardEtalePair_lift_surjective j.appTop.hom hjSurj Q
  -- Build V'' = Spec (C_h) and W'' = Spec D.
  let V'' : Scheme.{u} := Spec (CommRingCat.of (Localization.Away h))
  let W'' : Scheme.{u} := Spec (CommRingCat.of D)
  let locSpec : V'' ⟶ Spec C := Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away h)))
  have : IsOpenImmersion locSpec :=
    @IsOpenImmersion.of_isLocalization C (Localization.Away h) _ _ _ h _
  let locMap : V'' ⟶ C₀.toScheme := locSpec ≫ C₀.toScheme.isoSpec.inv
  haveI : Etale locMap := inferInstance
  let etSpec : W'' ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A D))
  haveI : Etale etSpec := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    ((RingHom.etale_algebraMap).mpr hEtAD)
  let etMap : W'' ⟶ W₀.toScheme := etSpec ≫ W₀.toScheme.isoSpec.inv
  haveI : Etale etMap := inferInstance
  let φ'' : V'' ⟶ W'' := Spec.map (CommRingCat.ofHom q)
  have hSq : φ'' ≫ etMap = locMap ≫ f_C ≫ j := by
    dsimp only [φ'', etMap, etSpec, locMap, locSpec]
    rw [← Category.assoc]
    erw [← Spec.map_comp]
    have hqComm' : CommRingCat.ofHom (algebraMap A D) ≫ CommRingCat.ofHom q =
        j.appTop ≫ f_C.appTop ≫ CommRingCat.ofHom (algebraMap C (Localization.Away h)) := by
      ext a
      exact congrArg (fun m => m a) hqComm
    erw [hqComm']
    rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    have hnat_j : Spec.map j.appTop ≫ W₀.toScheme.isoSpec.inv = Z.isoSpec.inv ≫ j := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact Scheme.isoSpec_hom_naturality j
    have hnat_fC : Spec.map f_C.appTop ≫ Z.isoSpec.inv = C₀.toScheme.isoSpec.inv ≫ f_C := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact Scheme.isoSpec_hom_naturality f_C
    rw [Category.assoc, Category.assoc, hnat_j, ← Category.assoc (Spec.map f_C.appTop),
      hnat_fC, Category.assoc, Category.assoc]
  -- Lift tC₀ to tV'' : T ⟶ V'' using h ∉ Q.
  have hRangeLoc : Set.range (tC₀ ≫ C₀.toScheme.isoSpec.hom) ⊆ Set.range locSpec := by
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim z _
    rw [hz]
    change C₀.toScheme.isoSpec.hom (tC₀ (IsLocalRing.closedPoint K)) ∈ Set.range locSpec
    erw [PrimeSpectrum.localization_away_comap_range (Localization.Away h) h]
    exact hhQ
  let tV'' : T ⟶ V'' := IsOpenImmersion.lift locSpec (tC₀ ≫ C₀.toScheme.isoSpec.hom) hRangeLoc
  have htV'' : tV'' ≫ locMap = tC₀ := by
    dsimp only [locMap]
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Assemble W_obj, V_obj, k : V_obj ⟶ V, and sp : sectionPairFunctor(W_obj)(V_obj).
  let w'' : StackInGroupoids.Hom (schemeStack W'') X :=
    (ofPresheafHom (yoneda.map etMap)).vcomp w
  have hw''Et : IsRepresentableWith (HoldsViaSome @Etale) w'' :=
    compositionRepresentableEtale _ w
      ((isEtaleSpaceHom_iff (AlgSpace.ofScheme.map etMap)).1 ((schemeYoneda_morphism_isEtale_iff _ _ etMap).mp inferInstance)) hwEt
  let W_obj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W'', w'', hw''Et⟩
  let v''_map : V'' ⟶ Z := locMap ≫ f_C
  haveI : Etale v''_map := inferInstance
  let v'' : StackInGroupoids.Hom (schemeStack V'') F :=
    (ofPresheafHom (yoneda.map v''_map)).vcomp z
  have hv''Et : IsRepresentableWith (HoldsViaSome @Etale) v'' :=
    compositionRepresentableEtale _ z
      ((isEtaleSpaceHom_iff (AlgSpace.ofScheme.map v''_map)).1 ((schemeYoneda_morphism_isEtale_iff _ _ v''_map).mp inferInstance)) hzEt
  let V_obj : AlgebraicSpaceEtaleObject F.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj V'', v'', hv''Et⟩
  -- Build k : V_obj ⟶ V from locMap ≫ C₀.ι ≫ k₂ and η₂ via bicategorical associators/whiskering.
  let kφ : V_obj.V ⟶ V.V := ObjectProperty.homMk (yoneda.map (locMap ≫ C₀.ι) ≫ k₂)
  let e_v''_fac : @Iso ((ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor) _
      (ofPresheafHom (yoneda.map v''_map))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map (locMap ≫ C₀.ι)))
        (ofPresheafHom (yoneda.map f₂))) :=
    eqToIso (congrArg ofPresheafHom (by
      change yoneda.map (locMap ≫ C₀.ι ≫ f₂) = yoneda.map (locMap ≫ C₀.ι) ≫ yoneda.map f₂
      rw [← Category.assoc, CategoryTheory.Functor.map_comp])) ≪≫
    (ofPresheafHom_comp_iso (yoneda.map (locMap ≫ C₀.ι)) (yoneda.map f₂)).symm
  let e_kφ_fac :
      ((ofPresheafHom (yoneda.map (locMap ≫ C₀.ι)) : (ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ (schemeStack U₂).toSchPseudofunctor) ≫
        (k₂_trans : (schemeStack U₂).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor)) ≅
      (CategoryTheory.Pseudofunctor.ofPresheafMap kφ.hom :
        (ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor) :=
    Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map (locMap ≫ C₀.ι)))
      (strongTrans_iso_ofPresheafHom k₂_trans) ≪≫
    ofPresheafHom_comp_iso (yoneda.map (locMap ≫ C₀.ι)) k₂
  let k_iso : @Iso ((ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ F.toSchPseudofunctor) _
      V_obj.v (CategoryTheory.Pseudofunctor.ofPresheafMap kφ.hom ≫
        (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ F.toSchPseudofunctor)) :=
    Bicategory.whiskerRightIso e_v''_fac z ≪≫
    Bicategory.associator (ofPresheafHom (yoneda.map (locMap ≫ C₀.ι)))
      (ofPresheafHom (yoneda.map f₂)) z ≪≫
    Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map (locMap ≫ C₀.ι))) η₂ ≪≫
    (Bicategory.associator (ofPresheafHom (yoneda.map (locMap ≫ C₀.ι))) k₂_trans V.v).symm ≪≫
    Bicategory.whiskerRightIso e_kφ_fac V.v
  let k : V_obj ⟶ V := ⟨kφ, k_iso⟩
  -- Build section pair sp : (W_obj)(V_obj) from φ'' and η_Z via bicategorical associators/whiskering.
  let spφ : V_obj.V ⟶ W_obj.V := ObjectProperty.homMk (yoneda.map φ'')
  let e_sq :
      ((ofPresheafHom (yoneda.map φ'') : (ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ (schemeStack W'').toSchPseudofunctor) ≫
        (ofPresheafHom (yoneda.map etMap) : (schemeStack W'').toSchPseudofunctor ⟶ (schemeStack W₀.toScheme).toSchPseudofunctor)) ≅
      ((ofPresheafHom (yoneda.map v''_map) : (ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor) ≫
        (ofPresheafHom (yoneda.map j) : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack W₀.toScheme).toSchPseudofunctor)) :=
    ofPresheafHom_comp_iso (yoneda.map φ'') (yoneda.map etMap) ≪≫
    eqToIso (congrArg ofPresheafHom (by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hSq,
        ← Category.assoc])) ≪≫
    (ofPresheafHom_comp_iso (yoneda.map v''_map) (yoneda.map j)).symm
  let sp_iso : @Iso ((ofAlgSpace V_obj.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace V_obj.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom spφ.hom) W_obj.v)
      (Pseudofunctor.StrongTrans.vcomp V_obj.v i) :=
    (Bicategory.associator (ofPresheafHom (yoneda.map φ''))
      (ofPresheafHom (yoneda.map etMap)) w).symm ≪≫
    Bicategory.whiskerRightIso e_sq w ≪≫
    Bicategory.associator (ofPresheafHom (yoneda.map v''_map))
      (ofPresheafHom (yoneda.map j)) w ≪≫
    Bicategory.whiskerLeftIso (ofPresheafHom (yoneda.map v''_map)) η_Z ≪≫
    (Bicategory.associator (ofPresheafHom (yoneda.map v''_map)) z i).symm
  let sp : ((sectionPairFunctor i hX hF).obj W_obj).obj.obj (op V_obj) := ⟨spφ, sp_iso⟩
  refine ⟨W_obj, V_obj, k, sp, ?_, globalFunctionsMap_surjective_of_specMap q hqSurj⟩
  refine ⟨Points.mk ⟨T, hTField, tV''⟩, ?_⟩
  rw [← hxT]
  rw [Points.map_mk]
  have hkφt : kφ.hom.app (op T) tV'' = tV := by
    change k₂.app (op T) (tV'' ≫ locMap ≫ C₀.ι) = tV
    rw [← Category.assoc, htV'', htC₀, hk₂t]
  rw [hkφt]

end ClosedImmersionLocallySurjectiveHelpers

section Charts

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)










/-- For a closed immersion `i`, the map `A = i⁻¹ O_X ⟶ O_F` is locally surjective. -/
@[blueprint "dm_closed_immersion_structure_map_locally_surjective"]
theorem isLocallySurjective_structureMap_of_isClosedImmersion
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hi : Stack.IsClosedImmersion i) :
    Sheaf.IsLocallySurjective (inducedEtaleRingedToposMorphism i hX hF).structureMap := by
  let J := etaleTopology F.toSchPseudofunctor
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let ηF := (sheafificationAdjunction J CommRingCat.{u + 1}).unit.app
    (structurePresheaf F.toSchPseudofunctor)
  have hη_surj : Presheaf.IsLocallySurjective J ηF :=
    (inferInstance : Presheaf.IsLocallySurjective J
      (CategoryTheory.toSheafify J (structurePresheaf F.toSchPseudofunctor)))
  refine ⟨fun {V} s => ?_⟩
  -- First refine V along ηF so s is locally in the image of structurePresheaf F.
  refine J.transitive (hη_surj.imageSieve_mem s) _ ?_
  intro V₁ f₁ hf₁
  rcases hf₁ with ⟨s_pre, hs_pre⟩
  -- Show pullback f₁ (imageSieve φ.hom s) ∈ J V₁ via etaleTopology_sieve_mem_of_pointSurj.
  refine etaleTopology_sieve_mem_of_pointSurj
    (fun ⦃W⦄ g _ => etaleSiteHom_isEtale F hF g) (fun x => ?_)
  obtain ⟨W_obj, V_obj, k, sp, ⟨y, hy⟩, hSurj⟩ :=
    closedImmersion_scheme_lift hX hF hi V₁ x
  refine ⟨V_obj, k, ?_, y, hy⟩
  -- k ∈ (imageSieve φ.hom s).pullback f₁ means ∃ a, φ(V_obj) a = O_F.map (k ≫ f₁).op s.
  obtain ⟨t₀, ht₀⟩ := hSurj (globalFunctionsMap k.φ.hom s_pre)
  obtain ⟨a, ha⟩ := structureMap_eval_on_sectionPair hX hF i W_obj V_obj sp t₀
  refine ⟨a, ?_⟩
  rw [ha, ht₀]
  have hnat : ηF.app (op V_obj) (globalFunctionsMap k.φ.hom s_pre) =
      (structureSheafCommRing F.toSchPseudofunctor).obj.map k.op (ηF.app (op V₁) s_pre) :=
    congrArg (fun m => m s_pre) (ηF.naturality k.op)
  rw [hnat, hs_pre]
  exact (congrArg (fun m => m s)
    ((structureSheafCommRing F.toSchPseudofunctor).obj.map_comp f₁.op k.op)).symm

/-- For a closed immersion `i`, the conormal module is `K/K²`: its sections are locally classes of
sections of `K`, and the class of a section of `K` is zero exactly when it lies locally in `K²`. -/
@[blueprint "dm_conormal_module_kernel_mod_square"]
theorem dmConormalClass_quotient
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hi : Stack.IsClosedImmersion i)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    (∀ y : (dmConormalModule i hX hF).val.obj (op V),
      ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
        ∃ x, dmConormalClass i hX hF V' x = (dmConormalModule i hX hF).val.map k.op y) ∧
    ∀ x, dmConormalClass i hX hF V x = 0 ↔
      ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V'⦄ (k : V' ⟶ V), R k →
        (dmConormalAmbientRing i hX hF).obj.map k.op (dmConormalKernelInclusion i hX hF V x) ∈
          (RingHom.ker ((inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app
            (op V')).hom) ^ 2 := by
  exact dmConormalClass_quotient_of_isLocallySurjective hX hF i
    (isLocallySurjective_structureMap_of_isClosedImmersion hX hF hi) V

end Charts

end HodgeAtoms
