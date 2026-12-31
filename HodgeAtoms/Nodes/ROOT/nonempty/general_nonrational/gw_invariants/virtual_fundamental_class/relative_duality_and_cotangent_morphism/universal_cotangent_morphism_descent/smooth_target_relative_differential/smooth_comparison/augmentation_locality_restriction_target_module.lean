module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsEtaleLocalization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import StacksFrontier.CategoryTheory.Sites.Modules.Differentials
import StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsSheafification
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.Differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso_helper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target_ring_compat
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex
open scoped Pseudofunctor.StrongTrans

universe u v w

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

/-- Step 1 (board #60384): changing the source of a ring-sheaf morphism by an
isomorphism does not change its sheaf of relative differentials. -/
private theorem sheafDifferentialPair_sourceIso
    {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {S S' R : Sheaf J CommRingCat.{u}} {α : S ⟶ R} {β : S' ⟶ R}
    (e : S ≅ S') (he : e.hom ≫ β = α) :
    Nonempty ((sheafDifferentialPair α).1 ≅ (sheafDifferentialPair β).1) := by
  have he_pres : e.hom.hom ≫ β.hom = α.hom := congrArg (fun (x : S ⟶ R) => x.hom) he
  have he_inv : e.inv ≫ α = β := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have he_inv_pres : e.inv.hom ≫ α.hom = β.hom := congrArg (fun (x : S' ⟶ R) => x.hom) he_inv
  obtain ⟨f, hf⟩ := (sheafDifferentialPair_universal α (sheafDifferentialPair β).1).2
    (Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase e.hom.hom he_pres
      (sheafDifferentialPair β).2)
  obtain ⟨g, hg⟩ := (sheafDifferentialPair_universal β (sheafDifferentialPair α).1).2
    (Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase e.inv.hom he_inv_pres
      (sheafDifferentialPair α).2)
  have hf' : (sheafDifferentialPair α).2.postcomp f.val =
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase e.hom.hom he_pres
        (sheafDifferentialPair β).2 := hf
  have hg' : (sheafDifferentialPair β).2.postcomp g.val =
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase e.inv.hom he_inv_pres
        (sheafDifferentialPair α).2 := hg
  refine ⟨{ hom := f, inv := g, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply (sheafDifferentialPair_universal α (sheafDifferentialPair α).1).1
    show (sheafDifferentialPair α).2.postcomp (f ≫ g).val =
      (sheafDifferentialPair α).2.postcomp (𝟙 (sheafDifferentialPair α).1.val)
    have hval : (f ≫ g).val = f.val ≫ g.val := rfl
    rw [hval, Stacks.PresheafOfModulesOfCommRing.Derivation'.postcomp_comp, hf',
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase_postcomp, hg',
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase_precompBase]
    exact (Stacks.PresheafOfModulesOfCommRing.Derivation'.postcomp_id _).symm
  · apply (sheafDifferentialPair_universal β (sheafDifferentialPair β).1).1
    show (sheafDifferentialPair β).2.postcomp (g ≫ f).val =
      (sheafDifferentialPair β).2.postcomp (𝟙 (sheafDifferentialPair β).1.val)
    have hval : (g ≫ f).val = g.val ≫ f.val := rfl
    rw [hval, Stacks.PresheafOfModulesOfCommRing.Derivation'.postcomp_comp, hg',
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase_postcomp, hf',
      Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase_precompBase]
    exact (Stacks.PresheafOfModulesOfCommRing.Derivation'.postcomp_id _).symm

/-- Changing the target of a ring-sheaf morphism by an isomorphism, and restricting
scalars along the inverse, does not change its sheaf of relative differentials. -/
private theorem sheafDifferentialPair_targetIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {S R R' : Sheaf J CommRingCat.{w}} (g : S ⟶ R) (c : R ≅ R') :
    Nonempty ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).map c.inv)).obj
      (sheafDifferentialPair g).1 ≅
      (sheafDifferentialPair (g ≫ c.hom)).1) := by
  have hcorep : ∀ {A B : Sheaf J CommRingCat.{w}} (α : A ⟶ B),
      (Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor A B α).CorepresentableBy
        (sheafDifferentialPair α).1 := by
    intro A B α
    refine Stacks.AlgebraicGeometry.SheafOfModules.universalDerivationCorepresentableBy A B α
      (sheafDifferentialPair α).2 (fun F D => ?_)
    obtain ⟨f, hf⟩ := (sheafDifferentialPair_universal α F).2 D
    exact ⟨f, hf, fun f' hf' =>
      (sheafDifferentialPair_universal α F).1 (hf'.trans hf.symm)⟩
  let FC := sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})
  let σ : FC.obj R' ⟶ FC.obj R := FC.map c.inv
  let τ : FC.obj R ⟶ FC.obj R' := FC.map c.hom
  have hτσ : τ ≫ σ = 𝟙 (FC.obj R) := by
    change FC.map c.hom ≫ FC.map c.inv = 𝟙 _
    rw [← FC.map_comp, c.hom_inv_id, FC.map_id]
  have : IsIso τ := inferInstanceAs (IsIso (FC.mapIso c).hom)
  let eRT := (Stacks.SheafOfModules.RestrictScalars.compIso σ τ hτσ).app
    (sheafDifferentialPair g).1
  have h1 : (Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g).CorepresentableBy
      ((SheafOfModules.restrictScalars τ).obj
        ((SheafOfModules.restrictScalars σ).obj (sheafDifferentialPair g).1)) :=
    (hcorep g).ofIsoObj eRT
  have h2 : ((SheafOfModules.restrictScalars τ) ⋙
        Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g).CorepresentableBy
      ((SheafOfModules.restrictScalars σ).obj (sheafDifferentialPair g).1) :=
    (Stacks.CategoryTheory.Functor.CorepresentableBy.compFullyFaithful h1) (Stacks.SheafOfModules.fullyFaithfulRestrictScalarsOfIsIso τ)
  have hg : g ≫ c.hom = (Iso.refl S).hom ≫ (g ≫ c.hom) := (Category.id_comp _).symm
  let eDeriv : (SheafOfModules.restrictScalars τ ⋙
        Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R g) ≅
      Stacks.AlgebraicGeometry.SheafOfModules.derivationsFunctor S R' (g ≫ c.hom) :=
    NatIso.ofComponents
      (fun M => (Stacks.AlgebraicGeometry.SheafOfModules.derivationEquivOfRingDataIso
        (Iso.refl S) c hg M).toIso)
      (fun _ => rfl)
  exact ⟨Stacks.AlgebraicGeometry.SheafOfModules.corepresentableByIso (h2.ofIso eDeriv)
    (hcorep (g ≫ c.hom))⟩

/-- Chart transport of the sheaf of relative differentials: pushing the
differentials of a morphism into the structure sheaf, after slicing at `Z`,
along the slice chart gives the differentials of the chart morphism followed
by the chart structure isomorphism. -/
private theorem sheafDifferentialPair_normalChartSliceIso
    {Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    {A : Sheaf (etaleTopology (schemeStack Y).toSchPseudofunctor) CommRingCat.{u + 1}}
    (α : A ⟶ EtaleRing (schemeStack Y)) :
    let F := sliceChartFunctor hY Z
    let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
    let KV := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    letI := sliceChartDense hY Z
    let αslice := (JY.overPullback CommRingCat.{u + 1} Z).map α
    Nonempty ((normalChartSliceModules hY Z).obj
        (sheafDifferentialPair.{u + 1} αslice).1 ≅
      (sheafDifferentialPair.{u + 1}
        (((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over Z)).map αslice) ≫
          (normalChartSliceStructureIso hY Z).hom)).1) := by
  -- Chart-site transport of the sliced pair. `F` is a dense subsite inclusion, so it is
  -- continuous and cocontinuous, and sheafification commutes with its pushforward.
  letI := sliceChartDense hY Z
  let F := sliceChartFunctor hY Z
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let KV := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
  let αslice := (JY.overPullback CommRingCat.{u + 1} Z).map α
  let b := normalChartSliceStructureIso hY Z
  let Rslice : Sheaf (JY.over Z) RingCat.{u + 1} :=
    ringCatSheaf ((EtaleRing (schemeStack Y)).over Z)
  have hPresheaf :
      ((PresheafOfModules.pushforward (F := F)
          (𝟙 ((F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice).obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αslice.hom)) ≅
      PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over Z)).map αslice).hom := by
    exact PresheafOfModules.isoMk
      (fun T => ModuleCat.restrictScalarsId'App _ rfl
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αslice.hom).obj
          (F.op.obj T)))
      (fun {_ _} _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl)
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    αslice.hom
  have hSheafNat :=
    (TauCeti.SheafOfModules.pushforwardSheafificationNatIso.{u + 1, u + 1}
      (J := KV) (K := JY.over Z) F Rslice).app P
  have hPushId :
      (PresheafOfModules.pushforward
        (TauCeti.SheafOfModules.pushforwardRingIso (J := KV) (K := JY.over Z) F Rslice).inv).obj P =
      (PresheafOfModules.pushforward
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice).obj)).obj P :=
    rfl
  have hPushΩ :
      (SheafOfModules.pushforward
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice))).obj
        (sheafDifferentialPair.{u + 1} αslice).1 ≅
      (sheafDifferentialPair.{u + 1}
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over Z)).map αslice)).1 := by
    refine hSheafNat ≪≫
      (PresheafOfModules.sheafification
        (𝟙 ((F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice).obj)).mapIso
        (eqToIso hPushId ≪≫ hPresheaf)
  let g := (F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over Z)).map αslice
  have hForget :
      (sheafCompose KV (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over Z)).obj
          ((EtaleRing (schemeStack Y)).over Z)) =
      (F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice := rfl
  have hIdPush :
      ((𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).sheafPushforwardContinuous
          RingCat.{u + 1} KV KV).obj
        ((F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice) =
      (F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice := rfl
  let mid : Sheaf KV RingCat.{u + 1} :=
    (F.sheafPushforwardContinuous RingCat.{u + 1} KV (JY.over Z)).obj Rslice
  let SV : Sheaf KV RingCat.{u + 1} :=
    ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
  let φb : SV ⟶
      ((𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).sheafPushforwardContinuous
        RingCat.{u + 1} KV KV).obj mid :=
    (sheafCompose KV (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map b.inv ≫
      eqToHom (hForget.trans hIdPush.symm)
  have hChart :
      (normalChartSliceModules hY Z).obj (sheafDifferentialPair.{u + 1} αslice).1 ≅
      (SheafOfModules.pushforward (F := 𝟭 _) φb).obj (sheafDifferentialPair.{u + 1} g).1 := by
    let hcomp := SheafOfModules.pushforwardComp.{u + 1} (F := 𝟭 _) (G := F) φb (𝟙 mid)
    refine (hcomp.app (sheafDifferentialPair.{u + 1} αslice).1).symm ≪≫ ?_
    exact (SheafOfModules.pushforward (F := 𝟭 _) φb).mapIso hPushΩ
  -- Same-site target transport: the chart ring map is the forgetful image of `b.inv`,
  -- and pushforward along it is restriction of scalars.
  let Ωg := (sheafDifferentialPair.{u + 1} g).1
  let FC := sheafCompose KV (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
  let σR : SV ⟶ mid := FC.map b.inv
  have hφR : φb = σR := (Category.comp_id σR).symm
  have hPushR :
      (SheafOfModules.pushforward (F := 𝟭 _) σR).obj Ωg =
      (SheafOfModules.restrictScalars σR).obj Ωg := rfl
  have hBridge :
      (SheafOfModules.pushforward (F := 𝟭 _) φb).obj Ωg ≅
      (SheafOfModules.restrictScalars σR).obj Ωg :=
    (SheafOfModules.pushforwardCongr (F := 𝟭 _) hφR).app Ωg ≪≫ eqToIso hPushR
  obtain ⟨eTarget⟩ := sheafDifferentialPair_targetIso.{u + 1} g b
  exact ⟨hChart ≪≫ hBridge ≪≫ eTarget⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary module pullback of the degree-zero relative differential
sheaf of `p` along the open restriction `V → Y` is the degree-zero relative
differential sheaf of the restricted map. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_target_module"]
theorem smoothEtaleCotangentAugmentation_restrictionTargetModuleIso
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (hUdm : IsDeligneMumford (schemeStack U.toScheme)) :
    Nonempty ((Sheaf.modulePullback (EtaleRing (schemeStack Y))
        (EtaleRing (schemeStack V.toScheme))
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm)).obj
        (Sigma.fst (sheafDifferentialPair.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap φ))) ≅
      Sigma.fst (sheafDifferentialPair.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
            hUdm hVdm)))) := by
  let Z := schemeEtaleObj Y V.ι
  let J := etaleTopology (schemeStack Y).toSchPseudofunctor
  let K := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  letI : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z) := sliceChartDense hY Z
  let T := J.overPullback CommRingCat.{u + 1} Z ⋙
    (sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u + 1} K (J.over Z)
  let f := φ
  let η := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm
  let ψ := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm
  let γ := T.map f.structureMap ≫ (normalChartSliceStructureIso hY Z).hom
  obtain ⟨j, hj⟩ := OpenCoverDetectsIso.openInverseImageSliceMap V hY hVdm f.structureMap
  let c := (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
    f.geometric η.geometric).app (EtaleRing (schemeStack B))
  have htop : (c ≪≫ j).hom ≫ γ = (f.comp η).structureMap := by
    rw [Iso.trans_hom, Category.assoc, Sheaf.RingedToposMorphism.comp_structureMap]
    exact congrArg (c.hom ≫ ·) hj
  obtain ⟨i, hi⟩ := smoothEtaleCotangentAugmentation_restrictionTargetRingCompat
    p hY hB U V e hVdm hUdm
  have hγ : ((c ≪≫ j).symm ≪≫ i).hom ≫ ψ.structureMap = γ := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    exact (congrArg ((c ≪≫ j).inv ≫ ·) (hi.trans htop.symm)).trans
      (Iso.inv_hom_id_assoc (c ≪≫ j) γ)
  obtain ⟨eSource⟩ := sheafDifferentialPair_sourceIso _ hγ
  obtain ⟨eMod⟩ := modulePullback_open_sliceTransport hY V hVdm
  obtain ⟨eChart⟩ := sheafDifferentialPair_normalChartSliceIso hY (Z := Z) f.structureMap
  exact ⟨eMod.app (sheafDifferentialPair.{u + 1} f.structureMap).1 ≪≫
    (normalChartSliceModules hY Z).mapIso
      (sheafDifferentialPairOverIso.{u + 1} f.structureMap Z) ≪≫ eChart ≪≫ eSource⟩

end HodgeAtoms.Stack
