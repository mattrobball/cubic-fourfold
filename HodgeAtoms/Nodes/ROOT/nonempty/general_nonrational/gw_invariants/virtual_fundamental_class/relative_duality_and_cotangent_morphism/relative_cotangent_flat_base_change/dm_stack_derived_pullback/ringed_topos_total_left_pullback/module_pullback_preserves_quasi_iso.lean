module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso.cone_tensor_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso.tensor_acyclic_symm
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

@[expose] public section

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Tensoring a short exact sequence of sheaves of `A`-modules with flat middle and right terms
on the left by any sheaf of `A`-modules preserves the monomorphism on the left. -/
theorem tensorLeft_mono_of_shortExact_flat
    (A : Sheaf K CommRingCat.{w})
    (sc' : ShortComplex (SheafOfModules.{w} (ringCatSheaf A)))
    (B_A : SheafOfModules.{w} (ringCatSheaf A))
    (hSc' : sc'.ShortExact) (hFlat2 : Flat A sc'.X₂) (hFlat3 : Flat A sc'.X₃) :
    Mono (MonoidalCategory.whiskerLeft B_A sc'.f) := by
  let G0 := (HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf A))
    (ComplexShape.up ℤ) 0).obj B_A
  obtain ⟨r0⟩ := (FlatKResolution.exists A).1 G0
  let E0 : SheafOfModules.{w} (ringCatSheaf A) := r0.P.X 0
  have hFlatE0 : Flat A E0 := r0.flat_terms 0
  let π : E0 ⟶ B_A := r0.toK.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 B_A).hom
  have : Epi (r0.toK.f 0) := r0.termwise_epi 0
  have : Epi π := inferInstance
  let K0 : SheafOfModules.{w} (ringCatSheaf A) := Limits.kernel π
  let κ : K0 ⟶ E0 := Limits.kernel.ι π
  have hκπ : κ ≫ π = 0 := Limits.kernel.condition π
  have hTR_exact : ∀ (X : SheafOfModules.{w} (ringCatSheaf A)), Flat A X →
      Limits.PreservesFiniteLimits (MonoidalCategory.tensorRight X) := by
    intro X hX
    have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft X) := hX.1
    let e : MonoidalCategory.tensorLeft X ≅ MonoidalCategory.tensorRight X :=
      NatIso.ofComponents (fun Y => BraidedCategory.braiding X Y)
        (fun f => BraidedCategory.braiding_naturality_right X f)
    exact Limits.preservesFiniteLimits_of_natIso e
  have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft E0) := hFlatE0.1
  have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorRight sc'.X₂) :=
    hTR_exact sc'.X₂ hFlat2
  have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorRight sc'.X₃) :=
    hTR_exact sc'.X₃ hFlat3
  have : Mono sc'.f := hSc'.mono_f
  have : Epi sc'.g := hSc'.epi_g
  have : Mono (MonoidalCategory.whiskerLeft E0 sc'.f) :=
    Functor.map_mono (MonoidalCategory.tensorLeft E0) sc'.f
  have : Mono (MonoidalCategory.whiskerRight κ sc'.X₃) :=
    Functor.map_mono (MonoidalCategory.tensorRight sc'.X₃) κ
  have : Epi (MonoidalCategory.whiskerRight π sc'.X₁) :=
    Functor.map_epi (MonoidalCategory.tensorRight sc'.X₁) π
  have hKer2 : Limits.IsLimit (Limits.KernelFork.ofι (MonoidalCategory.whiskerRight κ sc'.X₂)
      (by rw [← MonoidalCategory.comp_whiskerRight, hκπ]; simp)) :=
    Limits.isLimitForkMapOfIsLimit' (MonoidalCategory.tensorRight sc'.X₂) hκπ
      (Limits.kernelIsKernel π)
  let scK0 := sc'.map (MonoidalCategory.tensorLeft K0)
  have hExK0 : scK0.Exact :=
    hSc'.exact.map_of_epi_of_preservesCokernel (MonoidalCategory.tensorLeft K0) hSc'.epi_g
      inferInstance
  let eIm : MonoidalCategory.tensorObj K0 sc'.X₁ ⟶ Limits.kernel scK0.g :=
    Limits.kernel.lift scK0.g scK0.f scK0.zero
  have : Epi eIm := by
    have h1 : Epi scK0.toCycles := hExK0.epi_toCycles
    let isoC : scK0.cycles ≅ Limits.kernel scK0.g := scK0.cyclesIsoKernel
    have hfac : scK0.toCycles ≫ isoC.hom = eIm := by
      apply Limits.equalizer.hom_ext
      simp [isoC, eIm]
    rw [← hfac]
    infer_instance
  refine Preadditive.mono_of_cancel_zero _ (fun {T} x hx => ?_)
  let p1 : Limits.pullback x (MonoidalCategory.whiskerRight π sc'.X₁) ⟶ T :=
    Limits.pullback.fst x (MonoidalCategory.whiskerRight π sc'.X₁)
  let p2 : Limits.pullback x (MonoidalCategory.whiskerRight π sc'.X₁) ⟶
      MonoidalCategory.tensorObj E0 sc'.X₁ :=
    Limits.pullback.snd x (MonoidalCategory.whiskerRight π sc'.X₁)
  have : Epi p1 := inferInstance
  have hp : p1 ≫ x = p2 ≫ MonoidalCategory.whiskerRight π sc'.X₁ :=
    Limits.pullback.condition
  have h2 : (p2 ≫ MonoidalCategory.whiskerLeft E0 sc'.f) ≫
      MonoidalCategory.whiskerRight π sc'.X₂ = 0 := by
    rw [Category.assoc, MonoidalCategory.whisker_exchange, ← Category.assoc, ← hp,
      Category.assoc, hx, Limits.comp_zero]
  let zPair := Limits.KernelFork.IsLimit.lift' hKer2 (p2 ≫ MonoidalCategory.whiskerLeft E0 sc'.f) h2
  let z0 : Limits.pullback x (MonoidalCategory.whiskerRight π sc'.X₁) ⟶
      MonoidalCategory.tensorObj K0 sc'.X₂ := zPair.1
  have hz_eq : z0 ≫ MonoidalCategory.whiskerRight κ sc'.X₂ =
      p2 ≫ MonoidalCategory.whiskerLeft E0 sc'.f := zPair.2
  have hz_g : z0 ≫ scK0.g = 0 := by
    rw [← cancel_mono (MonoidalCategory.whiskerRight κ sc'.X₃), Category.assoc,
      Limits.zero_comp]
    change z0 ≫ MonoidalCategory.whiskerLeft K0 sc'.g ≫
      MonoidalCategory.whiskerRight κ sc'.X₃ = 0
    rw [MonoidalCategory.whisker_exchange, ← Category.assoc, hz_eq, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, sc'.zero]
    simp
  let z' : Limits.pullback x (MonoidalCategory.whiskerRight π sc'.X₁) ⟶
      Limits.kernel scK0.g :=
    Limits.kernel.lift scK0.g z0 hz_g
  let q1 : Limits.pullback z' eIm ⟶
      Limits.pullback x (MonoidalCategory.whiskerRight π sc'.X₁) :=
    Limits.pullback.fst z' eIm
  let q2 : Limits.pullback z' eIm ⟶ MonoidalCategory.tensorObj K0 sc'.X₁ :=
    Limits.pullback.snd z' eIm
  have : Epi q1 := inferInstance
  have hq : q1 ≫ z0 = q2 ≫ MonoidalCategory.whiskerLeft K0 sc'.f := by
    have hcond : q1 ≫ z' = q2 ≫ eIm := Limits.pullback.condition
    have hcomp := congrArg (· ≫ Limits.kernel.ι scK0.g) hcond
    simpa [z', eIm, scK0] using hcomp
  have hqp : q1 ≫ p2 = q2 ≫ MonoidalCategory.whiskerRight κ sc'.X₁ := by
    apply (cancel_mono (MonoidalCategory.whiskerLeft E0 sc'.f)).1
    calc
      (q1 ≫ p2) ≫ MonoidalCategory.whiskerLeft E0 sc'.f
        = q1 ≫ (p2 ≫ MonoidalCategory.whiskerLeft E0 sc'.f) := Category.assoc _ _ _
      _ = q1 ≫ (z0 ≫ MonoidalCategory.whiskerRight κ sc'.X₂) := by rw [← hz_eq]
      _ = (q1 ≫ z0) ≫ MonoidalCategory.whiskerRight κ sc'.X₂ := (Category.assoc _ _ _).symm
      _ = (q2 ≫ MonoidalCategory.whiskerLeft K0 sc'.f) ≫ MonoidalCategory.whiskerRight κ sc'.X₂ := by
          rw [hq]
      _ = q2 ≫ (MonoidalCategory.whiskerLeft K0 sc'.f ≫ MonoidalCategory.whiskerRight κ sc'.X₂) :=
          Category.assoc _ _ _
      _ = q2 ≫ (MonoidalCategory.whiskerRight κ sc'.X₁ ≫ MonoidalCategory.whiskerLeft E0 sc'.f) := by
          rw [MonoidalCategory.whisker_exchange]
      _ = (q2 ≫ MonoidalCategory.whiskerRight κ sc'.X₁) ≫ MonoidalCategory.whiskerLeft E0 sc'.f :=
          (Category.assoc _ _ _).symm
  have hzero : (q1 ≫ p1) ≫ x = 0 := calc
    (q1 ≫ p1) ≫ x = q1 ≫ (p1 ≫ x) := Category.assoc _ _ _
    _ = q1 ≫ (p2 ≫ MonoidalCategory.whiskerRight π sc'.X₁) := by rw [hp]
    _ = (q1 ≫ p2) ≫ MonoidalCategory.whiskerRight π sc'.X₁ := (Category.assoc _ _ _).symm
    _ = (q2 ≫ MonoidalCategory.whiskerRight κ sc'.X₁) ≫ MonoidalCategory.whiskerRight π sc'.X₁ := by
        rw [hqp]
    _ = q2 ≫ (MonoidalCategory.whiskerRight κ sc'.X₁ ≫ MonoidalCategory.whiskerRight π sc'.X₁) :=
        Category.assoc _ _ _
    _ = q2 ≫ MonoidalCategory.whiskerRight (κ ≫ π) sc'.X₁ := by
        rw [← MonoidalCategory.comp_whiskerRight]
    _ = q2 ≫ MonoidalCategory.whiskerRight 0 sc'.X₁ := by rw [hκπ]
    _ = 0 := by simp
  rw [← cancel_epi (q1 ≫ p1), hzero, Limits.comp_zero]

/-- For a morphism `ψ : A ⟶ S` of sheaves of commutative rings on `(D, K)`, extension of scalars
followed by restriction of scalars along `ψ` is naturally isomorphic to left tensoring with `S`
viewed as a sheaf of `A`-modules. -/
theorem scalarExtension_comp_pushforward_iso_tensorLeft
    (A S : Sheaf K CommRingCat.{w}) (ψ : A ⟶ S) :
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map ψ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
    haveI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
    haveI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{w}
        (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
    Nonempty (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α ⋙
        SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α ≅
      MonoidalCategory.tensorLeft
        ((SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).obj
          (SheafOfModules.unit (ringCatSheaf S)))) := by
  intro α
  have : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  have : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let E : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf S) :=
    SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α
  let U : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
    SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
  let B_A : SheafOfModules.{w} (ringCatSheaf A) := U.obj (SheafOfModules.unit (ringCatSheaf S))
  let restrictSwap {X Y : Dᵒᵖ} (g : X ⟶ Y) (W : ModuleCat.{w} (S.obj.obj Y)) :
      (ModuleCat.restrictScalars (A.obj.map g).hom).obj
          ((ModuleCat.restrictScalars (ψ.hom.app Y).hom).obj W) ⟶
        (ModuleCat.restrictScalars (ψ.hom.app X).hom).obj
          ((ModuleCat.restrictScalars (S.obj.map g).hom).obj W) :=
    ModuleCat.ofHom
      (X := (ModuleCat.restrictScalars (A.obj.map g).hom).obj
        ((ModuleCat.restrictScalars (ψ.hom.app Y).hom).obj W))
      (Y := (ModuleCat.restrictScalars (ψ.hom.app X).hom).obj
        ((ModuleCat.restrictScalars (S.obj.map g).hom).obj W))
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          let xW : W := x
          change (ψ.hom.app Y (A.obj.map g r)) • xW = (S.obj.map g (ψ.hom.app X r)) • xW
          have hnat : ψ.hom.app X ≫ S.obj.map g = A.obj.map g ≫ ψ.hom.app Y :=
            (ψ.hom.naturality g).symm
          have hnat' : S.obj.map g (ψ.hom.app X r) = ψ.hom.app Y (A.obj.map g r) :=
            congrArg (fun k => k.hom r) hnat
          rw [hnat'] }
  let extPreObjMap (N : PresheafOfModulesOfCommRing.{w} A.obj) {X Y : Dᵒᵖ} (g : X ⟶ Y) :
      (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X) ⟶
        (ModuleCat.restrictScalars (S.obj.map g).hom).obj
          ((ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y)) :=
    ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).symm
      (N.map g ≫
        (ModuleCat.restrictScalars (A.obj.map g).hom).map
          ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N.obj Y)) ≫
        restrictSwap g ((ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y)))
  have homEquiv_eq {X : Dᵒᵖ} {M : ModuleCat.{w} (A.obj.obj X)} {W : ModuleCat.{w} (S.obj.obj X)}
      (u : (ModuleCat.extendScalars (ψ.hom.app X).hom).obj M ⟶ W) (m : M) :
      ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv M W u) m =
        u ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app M m) := by
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
      ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
    rfl
  have extPreObjMap_one_tmul (N : PresheafOfModulesOfCommRing.{w} A.obj)
      {X Y : Dᵒᵖ} (g : X ⟶ Y) (m : N.obj X) :
      extPreObjMap N g ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m) =
        (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N.obj Y) (N.map g m) := by
    have h := congrArg (fun k => k.hom m)
      (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).apply_symm_apply
        (N.map g ≫
          (ModuleCat.restrictScalars (A.obj.map g).hom).map
            ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N.obj Y)) ≫
          restrictSwap g ((ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y))))
    exact (homEquiv_eq (extPreObjMap N g) m).symm.trans h
  let extPreObj (N : PresheafOfModulesOfCommRing.{w} A.obj) :
      PresheafOfModulesOfCommRing.{w} S.obj :=
    { obj := fun X => (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X)
      map := fun {X Y} g => extPreObjMap N g
      map_id := fun X => by
        apply ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).injective
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rw [homEquiv_eq, homEquiv_eq]
        have h1 := extPreObjMap_one_tmul N (𝟙 X) m
        have hid : N.map (𝟙 X) m = m := congrArg (fun k => k.hom m) (N.map_id X)
        rw [hid] at h1
        exact h1
      map_comp := fun {X Y Z} g h => by
        apply ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).injective
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rw [homEquiv_eq, homEquiv_eq]
        have h1 := extPreObjMap_one_tmul N (g ≫ h) m
        have h2 := extPreObjMap_one_tmul N g m
        have h3 := extPreObjMap_one_tmul N h (N.map g m)
        have hcomp : N.map (g ≫ h) m = N.map h (N.map g m) :=
          congrArg (fun k => k.hom m) (N.map_comp g h)
        rw [hcomp] at h1
        have h4 : extPreObjMap N h (extPreObjMap N g
            ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m)) =
            (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Z).hom).unit.app (N.obj Z)
              (N.map h (N.map g m)) := by
          rw [h2, h3]
        exact h1.trans h4.symm }
  let extPre : PresheafOfModules.{w} (ringCatSheaf A).obj ⥤
      PresheafOfModules.{w} (ringCatSheaf S).obj :=
    { obj := extPreObj
      map := fun {N₁ N₂} t =>
        { app := fun X => (ModuleCat.extendScalars (ψ.hom.app X).hom).map (t.app X)
          naturality := fun {X Y} g => by
            apply ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).injective
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro m
            rw [homEquiv_eq, homEquiv_eq]
            have hnat : N₂.map g (t.app X m) = t.app Y (N₁.map g m) :=
              (congrArg (fun k => k.hom m) (t.naturality g)).symm
            have huX : (ModuleCat.extendScalars (ψ.hom.app X).hom).map (t.app X)
                ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N₁.obj X) m) =
                (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N₂.obj X) (t.app X m) :=
              (congrArg (fun k => k.hom m)
                ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.naturality (t.app X))).symm
            have huY : (ModuleCat.extendScalars (ψ.hom.app Y).hom).map (t.app Y)
                ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N₁.obj Y) (N₁.map g m)) =
                (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N₂.obj Y) (t.app Y (N₁.map g m)) :=
              (congrArg (fun k => k.hom (N₁.map g m))
                ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.naturality (t.app Y))).symm
            have h1 := extPreObjMap_one_tmul N₁ g m
            have h2 := extPreObjMap_one_tmul N₂ g (t.app X m)
            change (ModuleCat.extendScalars (ψ.hom.app Y).hom).map (t.app Y)
                (extPreObjMap N₁ g ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N₁.obj X) m)) =
              extPreObjMap N₂ g ((ModuleCat.extendScalars (ψ.hom.app X).hom).map (t.app X)
                ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N₁.obj X) m))
            rw [h1, huX, h2, huY, hnat] }
      map_id := fun N => by
        ext X : 1
        exact (ModuleCat.extendScalars (ψ.hom.app X).hom).map_id (N.obj X)
      map_comp := fun t₁ t₂ => by
        ext X : 1
        exact (ModuleCat.extendScalars (ψ.hom.app X).hom).map_comp (t₁.app X) (t₂.app X) }
  let extAdj : extPre ⊣ PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun N P =>
          { toFun := fun g =>
              { app := fun X =>
                  (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _ (g.app X)
                naturality := fun {X Y} f => by
                  apply ModuleCat.hom_ext
                  apply LinearMap.ext
                  intro m
                  let mY : N.obj Y := N.map f m
                  have hnat : g.app Y (extPreObjMap N f
                      ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m)) =
                      P.map f (g.app X ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m)) :=
                    congrArg
                      (fun k => k.hom ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m))
                      (g.naturality f)
                  have h1 := extPreObjMap_one_tmul N f m
                  have hL := homEquiv_eq (W := P.obj Y) (g.app Y) mY
                  have hR := homEquiv_eq (W := P.obj X) (g.app X) m
                  exact hL.trans ((congrArg (g.app Y).hom h1.symm).trans
                    (hnat.trans (congrArg (P.map f).hom hR.symm))) }
            invFun := fun g =>
              { app := fun X =>
                  ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).symm (g.app X)
                naturality := fun {X Y} f => by
                  apply ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).injective
                  apply ModuleCat.hom_ext
                  apply LinearMap.ext
                  intro m
                  rw [homEquiv_eq, homEquiv_eq]
                  let mY : N.obj Y := N.map f m
                  have hnat : g.app Y mY = P.map f (g.app X m) :=
                    congrArg (fun k => k.hom m) (g.naturality f)
                  have h1 := extPreObjMap_one_tmul N f m
                  have hL : (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv (N.obj X) (P.obj X)).symm (g.app X))
                      ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m) =
                      g.app X m :=
                    (homEquiv_eq (W := P.obj X)
                      (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv (N.obj X) (P.obj X)).symm (g.app X)) m).symm.trans
                      (congrArg (fun k => k.hom m)
                        (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv (N.obj X) (P.obj X)).apply_symm_apply (g.app X)))
                  have hR : (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).homEquiv (N.obj Y) (P.obj Y)).symm (g.app Y))
                      ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N.obj Y) mY) =
                      g.app Y mY :=
                    (homEquiv_eq (W := P.obj Y)
                      (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).homEquiv (N.obj Y) (P.obj Y)).symm (g.app Y)) mY).symm.trans
                      (congrArg (fun k => k.hom mY)
                        (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).homEquiv (N.obj Y) (P.obj Y)).apply_symm_apply (g.app Y)))
                  change (((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).homEquiv (N.obj Y) (P.obj Y)).symm (g.app Y))
                      (extPreObjMap N f ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m)) =
                    P.map f ((((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv (N.obj X) (P.obj X)).symm (g.app X))
                      ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m))
                  rw [h1, hL, hR, hnat] }
            left_inv := fun g => by
              ext X : 1
              exact ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).symm_apply_apply _
            right_inv := fun g => by
              ext X : 1
              exact ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv _ _).apply_symm_apply _ }
        homEquiv_naturality_left_symm := fun f g => by
          ext X : 1
          exact ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv_naturality_left_symm
            (f.app X) (g.app X))
        homEquiv_naturality_right := fun f g => by
          ext X : 1
          exact ((ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).homEquiv_naturality_right
            (f.app X) (g.app X)) }
  let ePullPre : PresheafOfModules.pullback.{w} (F := 𝟭 D) α.hom ≅ extPre :=
    Adjunction.leftAdjointUniq (PresheafOfModules.pullbackPushforwardAdjunction α.hom) extAdj
  let ePreTensor : extPre ⋙ PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom ≅
      MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val :=
    NatIso.ofComponents (fun N =>
      PresheafOfModules.isoMk
        (fun X => (ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).app (N.obj X))
        (fun {X Y} g => by
          apply (cancel_epi ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X))).1
          have hcancel :
              (ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X) ≫
                ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).app (N.obj X)).hom ≫
                  ((MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val).obj N).map g =
              ((MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val).obj N).map g :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _)
                ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv_hom_id_app (N.obj X))).trans
                (Category.id_comp _))
          refine Eq.trans ?_ hcancel.symm
          apply ModuleCat.MonoidalCategory.tensor_ext
          intro s m
          let sS : S.obj.obj X := s
          let sY : S.obj.obj Y := S.obj.map g sS
          let uX : (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X) :=
            (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app X).hom).unit.app (N.obj X) m
          let uY : (ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y) :=
            (ModuleCat.extendRestrictScalarsAdj (ψ.hom.app Y).hom).unit.app (N.obj Y) (N.map g m)
          have hinv := ModuleCat.extendScalarsCompRestrictScalarsIso_inv_app_tmul
            (ψ.hom.app X).hom (N.obj X) s m
          have hhom := ModuleCat.extendScalarsCompRestrictScalarsIso_hom_app_tmul
            (ψ.hom.app Y).hom (N.obj Y) sY (N.map g m)
          have hsmulX : ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X)
              (TensorProduct.tmul (A.obj.obj X) s m) :
                (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X)) = sS • uX := by
            have h1 := ModuleCat.ExtendScalars.smul_tmul (f := (ψ.hom.app X).hom) (M := N.obj X) sS 1 m
            rw [mul_one] at h1
            have hu : (uX : (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X)) =
                (TensorProduct.tmul (A.obj.obj X)
                  (M := (ModuleCat.restrictScalars (ψ.hom.app X).hom).obj (ModuleCat.of (S.obj.obj X) (S.obj.obj X)))
                  (N := N.obj X) (1 : S.obj.obj X) m :
                    (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X)) :=
              ModuleCat.extendRestrictScalarsAdj_unit_app_apply (ψ.hom.app X).hom (N.obj X) m
            exact hinv.trans (h1.symm.trans (congrArg
              (fun v : (ModuleCat.extendScalars (ψ.hom.app X).hom).obj (N.obj X) => sS • v) hu.symm))
          have hsmulY : (sY • uY : (ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y)) =
              TensorProduct.tmul (A.obj.obj Y)
                (M := (ModuleCat.restrictScalars (ψ.hom.app Y).hom).obj (ModuleCat.of (S.obj.obj Y) (S.obj.obj Y)))
                (N := N.obj Y) sY (N.map g m) := by
            have h1 := ModuleCat.ExtendScalars.smul_tmul (f := (ψ.hom.app Y).hom) (M := N.obj Y) sY 1 (N.map g m)
            rw [mul_one] at h1
            have hu : uY = TensorProduct.tmul (A.obj.obj Y)
                (M := (ModuleCat.restrictScalars (ψ.hom.app Y).hom).obj (ModuleCat.of (S.obj.obj Y) (S.obj.obj Y)))
                (N := N.obj Y) (1 : S.obj.obj Y) (N.map g m) :=
              ModuleCat.extendRestrictScalarsAdj_unit_app_apply (ψ.hom.app Y).hom (N.obj Y) (N.map g m)
            exact (congrArg (sY • ·) hu).trans h1
          have hmap_tmul : (extPreObjMap N g
              ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X)
                (TensorProduct.tmul (A.obj.obj X) s m)) :
                (ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y)) = sY • uY := by
            have h1 : extPreObjMap N g
                ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X)
                  (TensorProduct.tmul (A.obj.obj X) s m)) =
                extPreObjMap N g (sS • uX) :=
              congrArg (extPreObjMap N g).hom hsmulX
            have hlin := (extPreObjMap N g).hom.map_smul sS uX
            exact h1.trans (hlin.trans (congrArg (fun v : (ModuleCat.extendScalars (ψ.hom.app Y).hom).obj (N.obj Y) => sY • v)
              (extPreObjMap_one_tmul N g m)))
          have hR := (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
            (M₁ := B_A.val) (M₂ := N) g s m).symm
          change ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app Y).hom).hom.app (N.obj Y))
            (extPreObjMap N g
              ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).inv.app (N.obj X)
                (TensorProduct.tmul (A.obj.obj X) s m))) = _
          exact (congrArg ((ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app Y).hom).hom.app (N.obj Y)).hom
            (hmap_tmul.trans hsmulY)).trans (hhom.trans hR)))
      (fun {N₁ N₂} t => by
        ext X : 1
        exact (ModuleCat.extendScalarsCompRestrictScalarsIso (ψ.hom.app X).hom).hom.naturality (t.app X))
  let shA : PresheafOfModules.{w} (ringCatSheaf A).obj ⥤
      SheafOfModules.{w} (ringCatSheaf A) :=
    PresheafOfModules.sheafification.{w} (R := ringCatSheaf A) (𝟙 (ringCatSheaf A).obj)
  let eSheafPush : PresheafOfModules.sheafification.{w} (R := ringCatSheaf S)
        (𝟙 (ringCatSheaf S).obj) ⋙ U ≅
      PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom ⋙ shA := by
    let p (P : PresheafOfModules.{w} (ringCatSheaf S).obj) :
        (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).obj P ⟶
          (U.obj ((PresheafOfModules.sheafification.{w} (R := ringCatSheaf S)
            (𝟙 (ringCatSheaf S).obj)).obj P)).val :=
      (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).map
        ((PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf S)
          (𝟙 (ringCatSheaf S).obj)).unit.app P)
    have hp_iso : ∀ P, IsIso (shA.map (p P)) := by
      intro P
      change ((MorphismProperty.isomorphisms _).inverseImage shA) (p P)
      rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
      change K.W ((PresheafOfModules.toPresheaf (ringCatSheaf A).obj).map (p P))
      have hto : (PresheafOfModules.toPresheaf (ringCatSheaf A).obj).map (p P) =
          CategoryTheory.toSheafify K P.presheaf := by
        change (PresheafOfModules.toPresheaf (ringCatSheaf S).obj).map
          ((PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf S)
            (𝟙 (ringCatSheaf S).obj)).unit.app P) = _
        exact PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app _ P
      rw [hto]
      exact K.W_toSheafify P.presheaf
    refine (NatIso.ofComponents (fun P =>
      have := hp_iso P
      asIso (shA.map (p P)) ≪≫
        TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf A)
          (U.obj ((PresheafOfModules.sheafification.{w} (R := ringCatSheaf S)
            (𝟙 (ringCatSheaf S).obj)).obj P))) (fun {P Q} g => by
      have := hp_iso P
      have := hp_iso Q
      dsimp
      rw [← Category.assoc, ← Functor.map_comp]
      have hnat : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).map g ≫ p Q =
          p P ≫ (U.map ((PresheafOfModules.sheafification.{w} (R := ringCatSheaf S)
            (𝟙 (ringCatSheaf S).obj)).map g)).val := by
        have h1 := ((PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf S)
          (𝟙 (ringCatSheaf S).obj)).unit.naturality g)
        have h2 := congrArg (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).map h1
        exact (Functor.map_comp _ _ _).symm.trans (h2.trans (Functor.map_comp _ _ _))
      rw [hnat, Functor.map_comp, Category.assoc]
      exact congrArg (shA.map (p P) ≫ ·)
        (TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          (U.map ((PresheafOfModules.sheafification.{w} (R := ringCatSheaf S)
            (𝟙 (ringCatSheaf S).obj)).map g))))).symm
  let eShTensor :
      SheafOfModules.forget (ringCatSheaf A) ⋙
          MonoidalCategory.tensorLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val ⋙
          shA ≅
        MonoidalCategory.tensorLeft B_A :=
    NatIso.ofComponents (fun N => (B_A.tensorUnderlyingIso N).symm)
      (fun {N₁ N₂} t => by
        apply (cancel_epi (B_A.tensorUnderlyingIso N₁).hom).1
        apply (cancel_mono (B_A.tensorUnderlyingIso N₂).hom).1
        have hnat : MonoidalCategory.whiskerLeft B_A t ≫ (B_A.tensorUnderlyingIso N₂).hom =
            (B_A.tensorUnderlyingIso N₁).hom ≫
              shA.map (MonoidalCategory.whiskerLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val t.val) := by
          have h := SheafOfModules.tensorUnderlyingIso_naturality (𝟙 B_A) t
          simpa only [MonoidalCategory.id_tensorHom, SheafOfModules.id_val] using h
        have hL : (B_A.tensorUnderlyingIso N₁).hom ≫
            (shA.map (MonoidalCategory.whiskerLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val t.val) ≫
              (B_A.tensorUnderlyingIso N₂).inv) ≫ (B_A.tensorUnderlyingIso N₂).hom =
            (B_A.tensorUnderlyingIso N₁).hom ≫
              shA.map (MonoidalCategory.whiskerLeft (C := PresheafOfModulesOfCommRing.{w} A.obj) B_A.val t.val) := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hR : (B_A.tensorUnderlyingIso N₁).hom ≫
            ((B_A.tensorUnderlyingIso N₁).inv ≫ MonoidalCategory.whiskerLeft B_A t) ≫
              (B_A.tensorUnderlyingIso N₂).hom =
            MonoidalCategory.whiskerLeft B_A t ≫ (B_A.tensorUnderlyingIso N₂).hom := by
          rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        exact hL.trans (hnat.symm.trans hR.symm))
  exact ⟨Functor.isoWhiskerRight (SheafOfModules.pullbackIso.{w} (F := 𝟭 D) (J := K) (K := K) α) U ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.forget (ringCatSheaf A))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (PresheafOfModules.pullback.{w} (F := 𝟭 D) α.hom) eSheafPush ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.isoWhiskerRight ePullPre _ ≪≫ ePreTensor) shA) ≪≫
    eShTensor⟩

/-- On (C,J), abelian-group presheaves admit weak sheafification and its weak
equivalences are locally bijective; the same sheafification hypotheses hold on
(D,K). Under these hypotheses, a quasi-isomorphism between K-flat complexes with
flat terms pulls back to a quasi-isomorphism. -/
@[blueprint "module_pullback_preserves_quasi_iso"]
theorem modulePullback_preserves_quasiIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [(modulePullback R S φ).PreservesZeroMorphisms]
    (P Q : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (hPflat : ∀ i, Flat R (P.X i)) (hQflat : ∀ i, Flat R (Q.X i))
    (hPk : CochainComplex.IsKFlat P) (hQk : CochainComplex.IsKFlat Q)
    (f : P ⟶ Q) (hf : QuasiIso f) :
    QuasiIso (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  -- Step 1: `modulePullback R S φ` is additive, so it suffices to show its degreewise
  -- application to `M := mappingCone f` is acyclic.
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  have : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  have : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  have hInvExact := moduleInverseImage_exact φ.geometric R
  have hInvAdd : (moduleInverseImage φ.geometric R).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ hInvExact.2
  have hPullAdd : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have : (modulePullback R S φ).Additive := by
    change ((moduleInverseImage φ.geometric R) ⋙
      SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
    infer_instance
  let M := CochainComplex.mappingCone f
  have hM_kflat_flat : CochainComplex.IsKFlat M ∧ ∀ k, Flat R (M.X k) :=
    (FlatKResolution.subcategory_localization.{w, w} R).2.1 f hPk hQk hPflat hQflat
  have hM_acyc : M.Acyclic := (CochainComplex.quasiIso_iff_acyclic_mappingCone f).1 hf
  -- Reduce to showing `((modulePullback R S φ).mapHomologicalComplex (.up ℤ)).obj M` is acyclic.
  have hPullM_acyc :
      (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic := by
    -- Step 2: For every R-module N, N ⊗_R M is acyclic.
    have hTensor_acyc : ∀ (N : SheafOfModules.{w} (ringCatSheaf R)),
        (((MonoidalCategory.tensorLeft N).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic := by
      intro N
      let G := (HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj N
      obtain ⟨r⟩ := (FlatKResolution.exists R).1 G
      have : HasTensor M (CochainComplex.mappingCone r.toK) := fun _ => inferInstance
      have : HasTensor (CochainComplex.mappingCone r.toK) M := fun _ => inferInstance
      have : HasTensor r.P M := fun _ => inferInstance
      have : HasTensor G M := fun _ => inferInstance
      have hCone_acyc : (CochainComplex.mappingCone r.toK).Acyclic :=
        (CochainComplex.quasiIso_iff_acyclic_mappingCone r.toK).1 r.quasi_iso
      have hMCone_acyc : (HomologicalComplex.tensorObj M (CochainComplex.mappingCone r.toK)).Acyclic :=
        hM_kflat_flat.1.acyclic_tensor _ hCone_acyc
      have hConeM_acyc : (HomologicalComplex.tensorObj (CochainComplex.mappingCone r.toK) M).Acyclic :=
        (tensor_acyclic_symm R M (CochainComplex.mappingCone r.toK)).1 hMCone_acyc
      have hq : QuasiIso (HomologicalComplex.tensorHom r.toK (𝟙 M)) :=
        (SheafOfModules.quasiIso_tensorHom_id_iff_acyclic_tensorObj_mappingCone R r.toK M).2 hConeM_acyc
      have hrPM_acyc : (HomologicalComplex.tensorObj r.P M).Acyclic :=
        r.kFlat.acyclic_tensor M hM_acyc
      have hGM_acyc : (HomologicalComplex.tensorObj G M).Acyclic := by
        rw [HomologicalComplex.acyclic_iff] at hrPM_acyc ⊢
        intro i
        have : QuasiIsoAt (HomologicalComplex.tensorHom r.toK (𝟙 M)) i := hq.quasiIsoAt i
        exact (exactAt_iff_of_quasiIsoAt (HomologicalComplex.tensorHom r.toK (𝟙 M)) i).1
          (hrPM_acyc i)
      let eSingle : HomologicalComplex.tensorObj G M ≅
          ((MonoidalCategory.tensorLeft N).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
        ((MonoidalCategory.curriedTensor (SheafOfModules.{w} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso N).app M
      rw [HomologicalComplex.acyclic_iff] at hGM_acyc ⊢
      intro i
      exact (hGM_acyc i).of_iso eSingle
    -- Auxiliary: for every n + 1 = m, 0 → M.cycles n → M.X n → M.cycles m → 0 is short exact.
    have hprev : ∀ k : ℤ, (ComplexShape.up ℤ).prev k = k - 1 := fun k =>
      (ComplexShape.up ℤ).prev_eq' (show (k - 1) + 1 = k by omega)
    have hnext : ∀ k : ℤ, (ComplexShape.up ℤ).next k = k + 1 := fun k =>
      (ComplexShape.up ℤ).next_eq' (show k + 1 = k + 1 by rfl)
    have hCycle_zero : ∀ (n m : ℤ), M.iCycles n ≫ M.toCycles n m = 0 := fun n m => by
      rw [← cancel_mono (M.iCycles m), Category.assoc, HomologicalComplex.toCycles_i,
        HomologicalComplex.iCycles_d, Limits.zero_comp]
    have hCycle_ses : ∀ (n m : ℤ) (hnm : n + 1 = m),
        (ShortComplex.mk (M.iCycles n) (M.toCycles n m) (hCycle_zero n m)).ShortExact := by
      intro n m hnm
      have hEx_m : M.ExactAt m := (HomologicalComplex.acyclic_iff M).1 hM_acyc m
      have hEpi : Epi (M.toCycles n m) :=
        epi_toCycles_of_exactAt hEx_m (by rw [hprev]; omega)
      have hKer : Limits.IsLimit (Limits.KernelFork.ofι (M.iCycles n) (hCycle_zero n m)) := by
        refine Limits.KernelFork.IsLimit.ofι _ _ (fun {W} u hu => M.liftCycles u m (by rw [hnext, hnm]) (by
            rw [← HomologicalComplex.toCycles_i, reassoc_of% hu, Limits.zero_comp]))
          (fun {W} u hu => M.liftCycles_i _ _ _ _)
          (fun {W} u hu m' hm' => by
            rw [← cancel_mono (M.iCycles n), hm', M.liftCycles_i])
      exact ShortComplex.ShortExact.mk'
        ((ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2 ⟨hKer⟩).1
        inferInstance hEpi
    -- Step 3: Every cycle sheaf Z^n(M) is flat over R.
    have hCycles_flat : ∀ (n : ℤ), Flat R (M.cycles n) := by
      have hMono_iCycles : ∀ (N : SheafOfModules.{w} (ringCatSheaf R)) (k : ℤ),
          Mono (MonoidalCategory.whiskerLeft N (M.iCycles k)) := by
        intro N k
        obtain ⟨n, rfl⟩ : ∃ n : ℤ, n + 1 = k := ⟨k - 1, by omega⟩
        have hd_toCycles : M.d (n - 1) n ≫ M.toCycles n (n + 1) = 0 := by
          rw [← cancel_mono (M.iCycles (n + 1)), Category.assoc, HomologicalComplex.toCycles_i,
            M.d_comp_d (n - 1) n (n + 1), Limits.zero_comp]
        have hCoker : Limits.IsColimit (Limits.CokernelCofork.ofπ (M.toCycles n (n + 1)) hd_toCycles) := by
          have hses := hCycle_ses n (n + 1) rfl
          have hEpiPrev : Epi (M.toCycles (n - 1) n) := (hCycle_ses (n - 1) n (by omega)).epi_g
          refine Limits.CokernelCofork.IsColimit.ofπ _ _
            (fun {W} u hu => hses.gIsCokernel.desc (Limits.CokernelCofork.ofπ u (by
              rw [← cancel_epi (M.toCycles (n - 1) n), HomologicalComplex.toCycles_i_assoc, hu,
                Limits.comp_zero])))
            (fun {W} u hu => hses.gIsCokernel.fac _ Limits.WalkingParallelPair.one)
            (fun {W} u hu m hm => by
              have := hses.epi_g
              rw [← cancel_epi (M.toCycles n (n + 1)), hm]
              exact (hses.gIsCokernel.fac (Limits.CokernelCofork.ofπ u (by
                rw [← cancel_epi (M.toCycles (n - 1) n), HomologicalComplex.toCycles_i_assoc, hu,
                  Limits.comp_zero])) Limits.WalkingParallelPair.one).symm)
        have hd_toCyclesN : MonoidalCategory.whiskerLeft N (M.d (n - 1) n) ≫
            MonoidalCategory.whiskerLeft N (M.toCycles n (n + 1)) = 0 := by
          rw [← MonoidalCategory.whiskerLeft_comp, hd_toCycles]
          simp
        have hCokerN : Limits.IsColimit
            (Limits.CokernelCofork.ofπ (MonoidalCategory.whiskerLeft N (M.toCycles n (n + 1)))
              hd_toCyclesN) :=
          Limits.isColimitCoforkMapOfIsColimit' (MonoidalCategory.tensorLeft N) _ hCoker
        have hExN : (((MonoidalCategory.tensorLeft N).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M).ExactAt n :=
          (HomologicalComplex.acyclic_iff _).1 (hTensor_acyc N) n
        let scN := ShortComplex.mk
          (MonoidalCategory.whiskerLeft N (M.d (n - 1) n))
          (MonoidalCategory.whiskerLeft N (M.d n (n + 1))) (by
            rw [← MonoidalCategory.whiskerLeft_comp, M.d_comp_d (n - 1) n (n + 1)]
            simp)
        have hScEx : scN.Exact :=
          (HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (hprev n) (hnext n)).1 hExN
        have hMonoDesc : Mono (Limits.cokernel.desc _ _ scN.zero) :=
          (ShortComplex.exact_iff_mono_cokernel_desc scN).1 hScEx
        let eCok : Limits.cokernel (MonoidalCategory.whiskerLeft N (M.d (n - 1) n)) ≅
            MonoidalCategory.tensorObj N (M.cycles (n + 1)) :=
          Limits.IsColimit.coconePointUniqueUpToIso (Limits.colimit.isColimit _) hCokerN
        have hFac : eCok.hom ≫ MonoidalCategory.whiskerLeft N (M.iCycles (n + 1)) =
            Limits.cokernel.desc _ _ scN.zero := by
          apply Limits.coequalizer.hom_ext
          have h1 : Limits.cokernel.π (MonoidalCategory.whiskerLeft N (M.d (n - 1) n)) ≫
              eCok.hom = MonoidalCategory.whiskerLeft N (M.toCycles n (n + 1)) := by
            exact Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
              (Limits.colimit.isColimit _) hCokerN Limits.WalkingParallelPair.one
          change Limits.cokernel.π _ ≫ eCok.hom ≫ MonoidalCategory.whiskerLeft N (M.iCycles (n + 1)) =
            Limits.cokernel.π _ ≫ Limits.cokernel.desc _ _ scN.zero
          rw [← Category.assoc, h1, Limits.cokernel.π_desc, ← MonoidalCategory.whiskerLeft_comp,
            HomologicalComplex.toCycles_i]
        have hCompMono : Mono (eCok.hom ≫ MonoidalCategory.whiskerLeft N (M.iCycles (n + 1))) := by
          rw [hFac]; exact hMonoDesc
        have hMonoComp : Mono (eCok.inv ≫ (eCok.hom ≫ MonoidalCategory.whiskerLeft N (M.iCycles (n + 1)))) :=
          inferInstance
        simpa using hMonoComp
      intro n
      have hPresMono : (MonoidalCategory.tensorLeft (M.cycles n)).PreservesMonomorphisms := by
        constructor
        intro X Y g hg
        have hMonoX : Mono (MonoidalCategory.whiskerRight (M.iCycles n) X) := by
          have h1 := hMono_iCycles X n
          have hsq : MonoidalCategory.whiskerRight (M.iCycles n) X =
              (BraidedCategory.braiding (M.cycles n) X).hom ≫
                MonoidalCategory.whiskerLeft X (M.iCycles n) ≫
                (BraidedCategory.braiding X (M.X n)).hom := by
            rw [← BraidedCategory.braiding_naturality_left_assoc,
              SymmetricCategory.symmetry, Category.comp_id]
          rw [hsq]
          infer_instance
        have hPresX : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft (M.X n)) :=
          (hM_kflat_flat.2 n).1
        have hMonoG : Mono (MonoidalCategory.whiskerLeft (M.X n) g) :=
          Functor.map_mono (MonoidalCategory.tensorLeft (M.X n)) g
        have hsq : MonoidalCategory.whiskerLeft (M.cycles n) g ≫
              MonoidalCategory.whiskerRight (M.iCycles n) Y =
            MonoidalCategory.whiskerRight (M.iCycles n) X ≫
              MonoidalCategory.whiskerLeft (M.X n) g :=
          MonoidalCategory.whisker_exchange (M.iCycles n) g
        have hCompMono : Mono (MonoidalCategory.whiskerLeft (M.cycles n) g ≫
            MonoidalCategory.whiskerRight (M.iCycles n) Y) := by
          rw [hsq]; infer_instance
        exact mono_of_mono (MonoidalCategory.whiskerLeft (M.cycles n) g)
          (MonoidalCategory.whiskerRight (M.iCycles n) Y)
      have hPresColim : Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft (M.cycles n)) :=
        inferInstance
      have hPresLim : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft (M.cycles n)) :=
        Functor.preservesFiniteLimits_of_preservesMonomorphisms _
      exact ⟨hPresLim, hPresColim⟩
    -- Step 4: Every short exact sequence 0 → A → B → F → 0 of flat R-modules stays short exact
    -- under `modulePullback R S φ`.
    have hPull_ses : ∀ (sc : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))),
        sc.ShortExact → Flat R sc.X₁ → Flat R sc.X₂ → Flat R sc.X₃ →
        (sc.map (modulePullback R S φ)).ShortExact := by
      let A : Sheaf K CommRingCat.{w} := (ringedInverseImage φ.geometric).obj R
      let E : SheafOfModules.{w} (ringCatSheaf A) ⥤ SheafOfModules.{w} (ringCatSheaf S) :=
        SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α
      let U : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf A) :=
        SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α
      let B_A : SheafOfModules.{w} (ringCatSheaf A) := U.obj (SheafOfModules.unit (ringCatSheaf S))
      obtain ⟨eEU⟩ := scalarExtension_comp_pushforward_iso_tensorLeft A S φ.structureMap
      have hUFaithful : U.Faithful := by
        have hcomp : (U ⋙ SheafOfModules.toSheaf (ringCatSheaf A)).Faithful := by
          have heq : U ⋙ SheafOfModules.toSheaf (ringCatSheaf A) =
              SheafOfModules.toSheaf (ringCatSheaf S) := rfl
          rw [heq]
          infer_instance
        exact Functor.Faithful.of_comp U (SheafOfModules.toSheaf (ringCatSheaf A))
      intro sc hSc _ hF2 hF3
      have : Limits.PreservesFiniteLimits (moduleInverseImage φ.geometric R) := hInvExact.1
      have : Limits.PreservesFiniteColimits (moduleInverseImage φ.geometric R) := hInvExact.2
      let sc' := sc.map (moduleInverseImage φ.geometric R)
      have hSc' : sc'.ShortExact := hSc.map_of_exact (moduleInverseImage φ.geometric R)
      have hF2' : Flat A sc'.X₂ := inverseImage_preserves_flat φ.geometric R sc.X₂ hF2
      have hF3' : Flat A sc'.X₃ := inverseImage_preserves_flat φ.geometric R sc.X₃ hF3
      have hMonoTensor : Mono (MonoidalCategory.whiskerLeft B_A sc'.f) :=
        tensorLeft_mono_of_shortExact_flat A sc' B_A hSc' hF2' hF3'
      have hMonoUE : Mono (U.map (E.map sc'.f)) := by
        have hnat : (eEU.hom.app sc'.X₁) ≫ MonoidalCategory.whiskerLeft B_A sc'.f =
            U.map (E.map sc'.f) ≫ eEU.hom.app sc'.X₂ :=
          (eEU.hom.naturality sc'.f).symm
        have hEq : U.map (E.map sc'.f) =
            eEU.hom.app sc'.X₁ ≫ MonoidalCategory.whiskerLeft B_A sc'.f ≫ eEU.inv.app sc'.X₂ := by
          rw [← Category.assoc, hnat, Category.assoc, eEU.hom_inv_id_app]
          exact (Category.comp_id _).symm
        rw [hEq]
        infer_instance
      have hMonoE : Mono (E.map sc'.f) := Functor.mono_of_mono_map U hMonoUE
      have : Epi sc'.g := hSc'.epi_g
      have hEpiE : Epi (E.map sc'.g) := Functor.map_epi E sc'.g
      have hExE : (sc'.map E).Exact :=
        hSc'.exact.map_of_epi_of_preservesCokernel E hSc'.epi_g inferInstance
      exact ShortComplex.ShortExact.mk' hExE hMonoE hEpiE
    -- Step 5: Splicing the pulled-back short exact sequences 0 → Z^n → M^n → Z^{n+1} → 0
    -- shows that `modulePullback R S φ` applied degreewise to M is acyclic.
    rw [HomologicalComplex.acyclic_iff]
    intro n
    have hSesPrev := hPull_ses _ (hCycle_ses (n - 1) n (by omega)) (hCycles_flat (n - 1))
      (hM_kflat_flat.2 (n - 1)) (hCycles_flat n)
    have hSesCurr := hPull_ses _ (hCycle_ses n (n + 1) rfl) (hCycles_flat n)
      (hM_kflat_flat.2 n) (hCycles_flat (n + 1))
    have hSesNext := hPull_ses _ (hCycle_ses (n + 1) (n + 1 + 1) rfl) (hCycles_flat (n + 1))
      (hM_kflat_flat.2 (n + 1)) (hCycles_flat (n + 1 + 1))
    have : Epi ((modulePullback R S φ).map (M.toCycles (n - 1) n)) := hSesPrev.epi_g
    have : Mono ((modulePullback R S φ).map (M.iCycles (n + 1))) := hSesNext.mono_f
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (hprev n) (hnext n)]
    refine ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _
      ((modulePullback R S φ).map (M.toCycles (n - 1) n))
      ((modulePullback R S φ).map (M.iCycles n))
      ((modulePullback R S φ).map (M.toCycles n (n + 1)))
      ((modulePullback R S φ).map (M.iCycles (n + 1)))
      (by
        dsimp [HomologicalComplex.sc']
        rw [← Functor.map_comp, HomologicalComplex.toCycles_i])
      (by
        dsimp [HomologicalComplex.sc']
        rw [← Functor.map_comp, HomologicalComplex.toCycles_i])
      (by
        rw [← Functor.map_comp, hCycle_zero, Functor.map_zero])
      hSesCurr.exact
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  have e : ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ≅
      CochainComplex.mappingCone
        (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
    CochainComplex.mappingCone.mapHomologicalComplexIso f (modulePullback R S φ)
  rw [HomologicalComplex.acyclic_iff] at hPullM_acyc ⊢
  intro i
  exact (hPullM_acyc i).of_iso e

end CategoryTheory.Sheaf
