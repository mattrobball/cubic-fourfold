module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
public import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

set_option backward.isDefEq.respectTransparency false in
/-- A slice inclusion with a pointwise equivalence after the slice extension is an
epimorphism for maps out of the slice extension: every map out of the source slice
lifts uniquely up to isomorphism across the equivalence. -/
theorem exists_strongTrans_of_sliceInclusion_equiv {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {F' G' : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    (hG' : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (G'.obj ⟨T⟩))
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hiF : IsSliceInclusion.{1, 0, w, 1} F iF)
    (eF : sliceExtension F ⟶ F')
    (heF : ∀ T : Scheme.{0}, (eF.app ⟨op T⟩).toFunctor.IsEquivalence)
    (j : G ⟶ (Over.forget S).op.toPseudofunctor.comp G')
    (r : F ⟶ G) :
    ∃ r' : F' ⟶ G',
      Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eF ≫ r') ≅ r ≫ j) ∧
      ∀ r'' : F' ⟶ G',
        Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eF ≫ r'') ≅ r ≫ j) →
        Nonempty (r' ≅ r'') := by
  classical
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  haveI heF' : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ, (eF.app a).toFunctor.IsEquivalence := by
    intro a
    rcases a with ⟨X⟩
    rcases X with ⟨T⟩
    exact heF T
  have wlIso : ∀ {A B : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, 1}}
      {η θ : A ⟶ B} (_e : η ≅ θ),
      abs.whiskerLeft η ≅ abs.whiskerLeft θ := by
    intro A B η θ e
    refine Pseudofunctor.StrongTrans.isoMk
      (fun a => Pseudofunctor.StrongTrans.isoApp e (abs.obj a)) ?_
    intro a b f
    dsimp only [Pseudofunctor.whiskerLeft, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp]
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact e.hom.as.naturality (abs.map f)
  let E := eF.equivalenceOfIsEquivalence
  obtain ⟨L, ⟨hL⟩⟩ := exists_extension_of_sliceInclusion hG' hiF (r ≫ j)
  have hE : eF ≫ (E.inv ≫ L) ≅ L :=
    (Bicategory.associator eF E.inv L).symm ≪≫
      Bicategory.whiskerRightIso E.unit.symm L ≪≫
      Bicategory.leftUnitor L
  have hW : abs.whiskerLeft (eF ≫ (E.inv ≫ L)) ≅ abs.whiskerLeft L :=
    wlIso hE
  have hres : iF ≫ abs.whiskerLeft (eF ≫ (E.inv ≫ L)) ≅ r ≫ j :=
    Bicategory.whiskerLeftIso iF hW ≪≫ hL
  refine ⟨E.inv ≫ L, ⟨hres⟩, ?_⟩
  intro r'' h''
  obtain ⟨h''⟩ := h''
  have hrestrict : iF ≫ abs.whiskerLeft (eF ≫ r'') ≅
      iF ≫ abs.whiskerLeft (eF ≫ (E.inv ≫ L)) :=
    h'' ≪≫ hres.symm
  obtain ⟨e1⟩ := (show Nonempty ((eF ≫ r'') ≅ (eF ≫ (E.inv ≫ L))) from
    ⟨strongTransIsoOfSliceRestriction hiF hrestrict⟩)
  let hcan : r'' ≅ E.inv ≫ L :=
    (Bicategory.leftUnitor r'').symm ≪≫
      Bicategory.whiskerRightIso E.counit.symm r'' ≪≫
      Bicategory.associator E.inv eF r'' ≪≫
      Bicategory.whiskerLeftIso E.inv e1 ≪≫
      (Bicategory.associator E.inv eF (E.inv ≫ L)).symm ≪≫
      Bicategory.whiskerRightIso E.counit (E.inv ≫ L) ≪≫
      Bicategory.leftUnitor (E.inv ≫ L)
  exact ⟨hcan.symm⟩

/-- The universe lift of a composite strong transformation is the composite of the
lifts. -/
theorem liftStrongTrans_vcomp_iso {D : Type u₁} [Bicategory.{w₁, v₁} D]
    {F G H : D ⥤ᵖ Cat.{v, u}} (a : F ⟶ G) (b : G ⟶ H) :
    Nonempty (liftStrongTrans.{w} (a ≫ b) ≅
      liftStrongTrans.{w} a ≫ liftStrongTrans.{w} b) := by
  set_option backward.isDefEq.respectTransparency false in
  have hliftNat_down : ∀ {X Y : D ⥤ᵖ Cat.{v, u}} (η : X ⟶ Y) {s t : D} (f : s ⟶ t)
      (x : (X.comp catULift.{w}).obj s),
      (((liftStrongTrans.{w} η).naturality f).hom.toNatTrans.app x).down =
        (η.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x) := by
    intro X Y η s t f x
    rw [liftStrongTrans_naturality]
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      catULift_mapComp_inv_app, catULift_mapComp_hom_app, catULift_map₂_app,
      Category.comp_id]
    exact Category.id_comp ((η.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x))
  let μ : liftStrongTrans.{w} a ≫ liftStrongTrans.{w} b ≅ liftStrongTrans.{w} (a ≫ b) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun S => (catULift.{w}.mapComp (a.app S) (b.app S)).symm)
      (fun {s t} f => by
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Iso.symm_hom, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        rw [catULift_mapComp_inv_app (a.app t) (b.app t),
          catULift_mapComp_inv_app (a.app s) (b.app s)]
        apply ULift.ext
        have h1 := hliftNat_down (a ≫ b) f x
        have h2 := hliftNat_down a f x
        have h3 := hliftNat_down b f (((liftStrongTrans.{w} a).app s).toFunctor.obj x)
        have hmap :
            (((liftStrongTrans.{w} b).app t).toFunctor.map
              (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x)).down =
              (b.app t).toFunctor.map
                ((((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x).down) :=
          congrArg ULift.down (catULift_map_map (b.app t) _)
        have hmapId :
            (((H.comp catULift.{w}).map f).toFunctor.map
              (𝟙 ((catULift.{w}.map (a.app s) ≫ catULift.{w}.map (b.app s)).toFunctor.obj x))).down =
              𝟙 _ :=
          congrArg ULift.down (((H.comp catULift.{w}).map f).toFunctor.map_id _)
        let m :=
          (((liftStrongTrans.{w} b).app t).toFunctor.map
            (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x)).down ≫
          (((liftStrongTrans.{w} b).naturality f).hom.toNatTrans.app
            (((liftStrongTrans.{w} a).app s).toFunctor.obj x)).down
        calc (𝟙 _ ≫ ((liftStrongTrans.{w} (a ≫ b)).naturality f).hom.toNatTrans.app x).down
            = (((liftStrongTrans.{w} (a ≫ b)).naturality f).hom.toNatTrans.app x).down :=
              Category.id_comp _
          _ = ((a ≫ b).naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x) := h1
          _ = (b.app t).toFunctor.map
                ((a.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x)) ≫
                (b.naturality f).hom.toNatTrans.app
                  ((a.app s).toFunctor.obj (ULiftHom.objDown.{u, w} x)) :=
              Pseudofunctor.StrongTrans.comp_naturality_hom_app a b f (ULiftHom.objDown.{u, w} x)
          _ = m := by
              dsimp only [m]
              rw [hmap, h2, h3]
              rfl
          _ = ((((liftStrongTrans.{w} b).app t).toFunctor.map
                (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x) ≫
                ((liftStrongTrans.{w} b).naturality f).hom.toNatTrans.app
                  (((liftStrongTrans.{w} a).app s).toFunctor.obj x)) ≫
                ((H.comp catULift.{w}).map f).toFunctor.map
                  (𝟙 ((catULift.{w}.map (a.app s) ≫ catULift.{w}.map (b.app s)).toFunctor.obj x))).down :=
              (Category.comp_id m).symm.trans (congrArg (m ≫ ·) hmapId.symm))
  exact ⟨μ.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The family contraction on tautological curves lifts to a map between the stable-map
universal-curve squares, unique up to isomorphism among all such lifts. -/
theorem exists_stackContraction
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B' C' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (π : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y (n + 1) β).X B')
    (π' : StackInGroupoids.Hom C' B')
    {iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (absU : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1})
    (heAbsU : ∀ T : Scheme.{0}, (absU.app ⟨op T⟩).toFunctor.IsEquivalence)
    {iU' : (tautologicalCurve Y (n + 1) β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y (n + 1) β).1)}
    (hiU' : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y (n + 1) β).1 iU')
    (absU' : sliceExtension (tautologicalCurve Y (n + 1) β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p' π').comp catULift.{1})
    (heAbsU' : ∀ T : Scheme.{0}, (absU'.app ⟨op T⟩).toFunctor.IsEquivalence)
    (rho : (tautologicalCurve Y (n + 1) β).1 ⟶ (tautologicalCurve Y n β).1) :
    ∃ r : TauCeti.Stack.twoFiberProduct p' π' ⟶ TauCeti.Stack.twoFiberProduct p π,
      Nonempty (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (absU' ≫ liftStrongTrans.{1} r) ≅
        rho ≫ iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft absU) ∧
      ∀ r₂ : TauCeti.Stack.twoFiberProduct p' π' ⟶ TauCeti.Stack.twoFiberProduct p π,
        Nonempty (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
            (absU' ≫ liftStrongTrans.{1} r₂) ≅
          rho ≫ iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft absU) →
        Nonempty (r ≅ r₂) := by
  classical
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let G' := (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1}
  have hG' : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (G'.obj ⟨T⟩) := by
    intro T
    haveI : IsGroupoid ((TauCeti.Stack.twoFiberProduct p π).obj ⟨T⟩) := inferInstance
    refine ⟨fun {X Y} f => ?_⟩
    haveI : IsIso f.down := IsGroupoid.all_isIso f.down
    refine ⟨⟨ULift.up (inv f.down), ?_, ?_⟩⟩
    · apply ULift.ext
      exact IsIso.hom_inv_id f.down
    · apply ULift.ext
      exact IsIso.inv_hom_id f.down
  haveI heAbsU'full : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (absU'.app a).toFunctor.IsEquivalence := by
    intro a
    rcases a with ⟨X⟩
    rcases X with ⟨T⟩
    exact heAbsU' T
  let wlIso : ∀ {A B : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      {η θ : A ⟶ B} (_e : η ≅ θ),
      abs.whiskerLeft η ≅ abs.whiskerLeft θ := by
    intro A B η θ e
    refine Pseudofunctor.StrongTrans.isoMk
      (fun a => Pseudofunctor.StrongTrans.isoApp e (abs.obj a)) ?_
    intro a b f
    dsimp only [Pseudofunctor.whiskerLeft, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp]
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact e.hom.as.naturality (abs.map f)
  obtain ⟨r', ⟨hr'⟩, huniq⟩ :=
    exists_strongTrans_of_sliceInclusion_equiv hG' hiU' absU' heAbsU'
      (iU ≫ abs.whiskerLeft absU) rho
  let r : TauCeti.Stack.twoFiberProduct p' π' ⟶ TauCeti.Stack.twoFiberProduct p π :=
    unliftStrongTrans.{1} r'
  have hli0 : r' ≅ liftStrongTrans.{1} r :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => liftUnliftStrongTransAppIso r' a)
      (fun {a b} f => liftUnliftStrongTransAppIso_naturality r' f)
  have hwl : abs.whiskerLeft (absU' ≫ liftStrongTrans.{1} r) ≅
      abs.whiskerLeft (absU' ≫ r') :=
    wlIso (Bicategory.whiskerLeftIso absU' hli0.symm)
  have hres : iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1} r) ≅
      rho ≫ iU ≫ abs.whiskerLeft absU :=
    Bicategory.whiskerLeftIso iU' hwl ≪≫ hr'
  refine ⟨r, ⟨hres⟩, ?_⟩
  intro r₂ h₂
  obtain ⟨h₂⟩ := h₂
  let r₂' : (TauCeti.Stack.twoFiberProduct p' π').comp catULift.{1} ⟶
      (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1} :=
    liftStrongTrans.{1} r₂
  have hr₂' : iU' ≫ abs.whiskerLeft (absU' ≫ r₂') ≅
      rho ≫ iU ≫ abs.whiskerLeft absU := h₂
  obtain ⟨r'iso⟩ := huniq r₂' ⟨hr₂'⟩
  have h_u : unliftStrongTrans.{1} r' ≅ unliftStrongTrans.{1} r₂' :=
    unliftStrongTransIso r'iso
  obtain ⟨hu2⟩ : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} r₂) ≅ r₂) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso r₂
  exact ⟨h_u ≪≫ hu2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Associativity and naturality reshuffle the composite of a lifted map without changing
its slice. -/
theorem bicategory_comp_lift_iso {D : Type*} [Bicategory D]
    {X0 X1 X2 X3 X4 Y0 Y1 : D}
    (i : X0 ⟶ X1) (j : X1 ⟶ X2) (rF : X2 ⟶ X4)
    (rL : X2 ⟶ X3) (FL : X3 ⟶ X4)
    (i₀ : Y0 ⟶ Y1) (j₀ : Y1 ⟶ X3)
    (rho : X0 ⟶ Y0)
    (hcomp : Nonempty (rF ≅ rL ≫ FL))
    (hrel : Nonempty (i ≫ j ≫ rL ≅ rho ≫ i₀ ≫ j₀)) :
    Nonempty (i ≫ j ≫ rF ≅ rho ≫ i₀ ≫ (j₀ ≫ FL)) := by
  obtain ⟨hcomp⟩ := hcomp
  obtain ⟨hrel⟩ := hrel
  have h1 : i ≫ j ≫ rF ≅ i ≫ j ≫ (rL ≫ FL) :=
    Bicategory.whiskerLeftIso i (Bicategory.whiskerLeftIso j hcomp)
  have h2a : j ≫ (rL ≫ FL) ≅ (j ≫ rL) ≫ FL :=
    (Bicategory.associator j rL FL).symm
  have h2b : i ≫ ((j ≫ rL) ≫ FL) ≅ (i ≫ j ≫ rL) ≫ FL :=
    (Bicategory.associator i (j ≫ rL) FL).symm
  have h2 : i ≫ j ≫ (rL ≫ FL) ≅ (i ≫ j ≫ rL) ≫ FL :=
    Bicategory.whiskerLeftIso i h2a ≪≫ h2b
  have h3 : (i ≫ j ≫ rL) ≫ FL ≅ (rho ≫ i₀ ≫ j₀) ≫ FL :=
    Bicategory.whiskerRightIso hrel FL
  have h4a : (rho ≫ i₀ ≫ j₀) ≫ FL ≅ rho ≫ (i₀ ≫ j₀) ≫ FL :=
    Bicategory.associator rho (i₀ ≫ j₀) FL
  have h4b : rho ≫ (i₀ ≫ j₀) ≫ FL ≅ rho ≫ i₀ ≫ (j₀ ≫ FL) :=
    Bicategory.whiskerLeftIso rho (Bicategory.associator i₀ j₀ FL)
  exact ⟨h1 ≪≫ h2 ≪≫ h3 ≪≫ h4a ≪≫ h4b⟩

theorem nonempty_whiskerLeft_iso {D : Type*} [Bicategory D] {D' : Type*} [Bicategory D']
    {C : Type*} [Bicategory C] (P : D ⥤ᵖ D') {F G : D' ⥤ᵖ C} {η θ : F ⟶ G}
    (e : η ≅ θ) : Nonempty (P.whiskerLeft η ≅ P.whiskerLeft θ) :=
  ⟨{ hom := P.whiskerLeft₂ e.hom
     inv := P.whiskerLeft₂ e.inv
     hom_inv_id := by
       rw [← Pseudofunctor.whiskerLeft₂_comp, e.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
     inv_hom_id := by
       rw [← Pseudofunctor.whiskerLeft₂_comp, e.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }⟩

theorem nonempty_whiskerLeft_comp_iso {D : Type*} [Bicategory D] {D' : Type*} [Bicategory D']
    {C : Type*} [Bicategory C] (P : D ⥤ᵖ D') {F G H : D' ⥤ᵖ C} (a : F ⟶ G) (b : G ⟶ H) :
    Nonempty (P.whiskerLeft (a ≫ b) ≅ P.whiskerLeft a ≫ P.whiskerLeft b) :=
  ⟨Iso.refl _⟩

/-- Casting a strong transformation along an equality of targets only casts its components
heterogeneously. -/
theorem heq_app_cast {S : Scheme.{0}}
    {A B X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (h : A = B)
    (f : X ⟶ A) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    HEq (f.app T) ((cast (congrArg (fun R => X ⟶ R) h) f).app T) := by
  cases h
  exact HEq.rfl

theorem cast_app_iso_nonempty
    (Y : SmoothProjectiveComplexVariety)
    {U : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (f : U ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
      (((schemeStack Y.scheme).toSchPseudofunctor).comp catULift.{1})) :
    Nonempty ((f.app T) ≅ (cast (congrArg (fun R => U ⟶ R)
      (comp_catULift_eq_universalTargetCodomain Y)) f).app T) :=
  ⟨eqToIso (eq_of_heq (heq_app_cast (comp_catULift_eq_universalTargetCodomain Y) f T))⟩

theorem cast_app_comp_iso {S : Scheme.{0}}
    {U₁ U₀ A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (h : A = B) (f : U₁ ⟶ U₀) (g : U₀ ⟶ A)
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    Nonempty ((cast (congrArg (fun R => U₁ ⟶ R) h) (f ≫ g)).app T ≅
      (f ≫ cast (congrArg (fun R => U₀ ⟶ R) h) g).app T) := by
  cases h
  exact ⟨Iso.refl _⟩

theorem recast_iso_nonempty {S : Scheme.{0}}
    {X A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (h₁ h₂ : A = B) (f g : X ⟶ A) (hf : f = g)
    (Tgt : X ⟶ B)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X) (G := B))
      (cast (congrArg (fun R => X ⟶ R) h₁) f) Tgt) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X) (G := B))
      (cast (congrArg (fun R => X ⟶ R) h₂) g) Tgt) := by
  subst hf
  cases h₁
  cases h₂
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
theorem pseudofunctor_comp_assoc {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    (G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (H : Cat.{0, 1} ⥤ᵖ Cat.{1, 1}) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
  constructor
  · rfl
  · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
      simp [PrelaxFunctor.map₂Iso] <;> rfl

theorem nonempty_whiskerLeft_vcomp_iso {D : Type*} [Bicategory D] {D' : Type*} [Bicategory D']
    {C : Type*} [Bicategory C] (P : D ⥤ᵖ D') {F G H : D' ⥤ᵖ C}
    {rF : F ⟶ H} {rL : F ⟶ G} {FL : G ⟶ H}
    (h : Nonempty (rF ≅ rL ≫ FL)) :
    Nonempty (P.whiskerLeft rF ≅ P.whiskerLeft rL ≫ P.whiskerLeft FL) := by
  obtain ⟨h⟩ := h
  obtain ⟨e1⟩ := nonempty_whiskerLeft_iso P h
  obtain ⟨e2⟩ := nonempty_whiskerLeft_comp_iso P rL FL
  exact ⟨e1 ≪≫ e2⟩

theorem bicategory_assoc_right_iso {D : Type*} [Bicategory D]
    {A B C E F : D} (i : A ⟶ B) (j : B ⟶ C) (rF : C ⟶ E) (FL : E ⟶ F) :
    Nonempty ((i ≫ j ≫ rF) ≫ FL ≅ i ≫ j ≫ (rF ≫ FL)) :=
  ⟨Bicategory.associator i (j ≫ rF) FL ≪≫
    Bicategory.whiskerLeftIso i (Bicategory.associator j rF FL)⟩

theorem bicategory_rho_rightπ_iso {D : Type*} [Bicategory D]
    {U1 U0 M0 M1 T0 T : D}
    (rho : U1 ⟶ U0) (s : U0 ⟶ M0) (k' : M0 ⟶ T0) (r0 : T0 ⟶ T)
    (t : U1 ⟶ M1) (q : M1 ⟶ M0)
    (htheta : Nonempty (rho ≫ s ≅ t ≫ q)) :
    Nonempty (rho ≫ ((s ≫ k') ≫ r0) ≅ t ≫ (q ≫ (k' ≫ r0))) := by
  obtain ⟨htheta⟩ := htheta
  exact ⟨(Bicategory.associator rho (s ≫ k') r0).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.associator rho s k').symm r0 ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso htheta k') r0 ≪≫
    Bicategory.associator (t ≫ q) k' r0 ≪≫
    Bicategory.associator t q (k' ≫ r0)⟩

theorem nonempty_iso_of_lift_restriction {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {F' Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hiF : IsSliceInclusion.{1, 0, 1, 1} F iF)
    (eF : sliceExtension F ⟶ F')
    (heF : ∀ T : Scheme.{0}, (eF.app ⟨op T⟩).toFunctor.IsEquivalence)
    {f₁ f₂ : F' ⟶ Z}
    (h : Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eF ≫ f₁) ≅
      iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (eF ≫ f₂))) :
    Nonempty (f₁ ≅ f₂) := by
  obtain ⟨h⟩ := h
  haveI heF' : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eF.app a).toFunctor.IsEquivalence := by
    intro a
    rcases a with ⟨X⟩
    rcases X with ⟨T⟩
    exact heF T
  let E := eF.equivalenceOfIsEquivalence
  obtain ⟨e1⟩ : Nonempty ((eF ≫ f₁) ≅ (eF ≫ f₂)) :=
    ⟨strongTransIsoOfSliceRestriction hiF h⟩
  let hcan : f₁ ≅ f₂ :=
    (Bicategory.leftUnitor f₁).symm ≪≫
      Bicategory.whiskerRightIso E.counit.symm f₁ ≪≫
      Bicategory.associator E.inv eF f₁ ≪≫
      Bicategory.whiskerLeftIso E.inv e1 ≪≫
      (Bicategory.associator E.inv eF f₂).symm ≪≫
      Bicategory.whiskerRightIso E.counit f₂ ≪≫
      Bicategory.leftUnitor f₂
  exact ⟨hcan⟩

theorem onComparison_unique_nonempty
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (absU : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU absU F)
    (G : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hG : ∀ T, Nonempty
      (((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (absU ≫ liftStrongTrans.{1} G)).app T) ≅
        (universalTargetMorphism Y n β).app T)) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack p q).toSchPseudofunctor)
      (G := (schemeStack Y.scheme).toSchPseudofunctor)) F G) :=
  ((IsUniversalStableMapTargetAbsoluteLift.onComparison_iff
    Y n β p q iU absU F).mp hF).2 G hG



set_option backward.isDefEq.respectTransparency false in
/-- The contraction carries the old absolute target lift to the new one. -/
theorem stackContraction_evaluation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B' C' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (π : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y (n + 1) β).X B')
    (π' : StackInGroupoids.Hom C' B')
    {iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1)}
    (absU : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1})
    {iU' : (tautologicalCurve Y (n + 1) β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y (n + 1) β).1)}
    (absU' : sliceExtension (tautologicalCurve Y (n + 1) β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p' π').comp catULift.{1})
    (rho : (tautologicalCurve Y (n + 1) β).1 ⟶ (tautologicalCurve Y n β).1)
    (r : TauCeti.Stack.twoFiberProduct p' π' ⟶ TauCeti.Stack.twoFiberProduct p π)
    (hrel : Nonempty (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (absU' ≫ liftStrongTrans.{1} r) ≅
      rho ≫ iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft absU))
    (F : StackInGroupoids.Hom (twoFibreProductStack p π) (schemeStack Y.scheme))
    (F' : StackInGroupoids.Hom (twoFibreProductStack p' π') (schemeStack Y.scheme))
    (hOld : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p π iU absU F)
    (hNew : IsUniversalStableMapTargetAbsoluteLift.onComparison Y (n + 1) β
      p' π' iU' absU' F')
    (hEval : Nonempty (rho ≫ universalTargetMorphism Y n β ≅
      universalTargetMorphism Y (n + 1) β)) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack p' π').toSchPseudofunctor)
      (G := (schemeStack Y.scheme).toSchPseudofunctor)) (r ≫ F) F') := by
  classical
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} := (tautologicalCurve Y n β).1
  let U₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} := (tautologicalCurve Y (n + 1) β).1
  have hOld' := (IsUniversalStableMapTargetAbsoluteLift.onComparison_iff
    Y n β p π iU absU F).mp hOld
  dsimp only at hOld'
  obtain ⟨hOldIso, _⟩ := hOld'
  obtain ⟨hrel⟩ := hrel
  obtain ⟨eOld⟩ := hOldIso
  obtain ⟨eEval⟩ := hEval
  have hcomp : Nonempty (liftStrongTrans.{1} (r ≫ F) ≅
      liftStrongTrans.{1} r ≫ liftStrongTrans.{1} F) :=
    liftStrongTrans_vcomp_iso r F
  let leftOld : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (((schemeStack Y.scheme).toSchPseudofunctor).comp catULift.{1}) :=
    iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (absU ≫ liftStrongTrans.{1} F)
  have eOldNew : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (tautologicalCurve Y n β).1)
      (G := universalTargetCodomain Y))
      (cast (congrArg (fun R => (tautologicalCurve Y n β).1 ⟶ R)
        (comp_catULift_eq_universalTargetCodomain Y)) leftOld)
      (universalTargetMorphism Y n β)) := by
    exact recast_iso_nonempty (comp_catULift_eq_universalTargetCodomain Y)
      (comp_catULift_eq_universalTargetCodomain Y)
      leftOld leftOld rfl (universalTargetMorphism Y n β) eOld
  obtain ⟨eOldNew⟩ := eOldNew
  let leftOldAssoc : U₀ ⟶ abs.comp (((schemeStack Y.scheme).toSchPseudofunctor).comp catULift.{1}) :=
    iU ≫ (abs.whiskerLeft absU ≫ abs.whiskerLeft (liftStrongTrans.{1} F))
  let leftArgAssoc : U₁ ⟶ abs.comp (((schemeStack Y.scheme).toSchPseudofunctor).comp catULift.{1}) :=
    iU' ≫ (abs.whiskerLeft absU' ≫ abs.whiskerLeft (liftStrongTrans.{1} (r ≫ F)))
  have hcompL : Nonempty
      (abs.whiskerLeft (liftStrongTrans.{1} (r ≫ F)) ≅
        abs.whiskerLeft (liftStrongTrans.{1} r) ≫
          abs.whiskerLeft (liftStrongTrans.{1} F)) := by
    obtain ⟨hcomp⟩ := hcomp
    obtain ⟨e1⟩ := nonempty_whiskerLeft_iso abs hcomp
    obtain ⟨e2⟩ := nonempty_whiskerLeft_comp_iso abs
      (liftStrongTrans.{1} r) (liftStrongTrans.{1} F)
    exact ⟨e1 ≪≫ e2⟩
  have hrelL : Nonempty
      (iU' ≫ abs.whiskerLeft absU' ≫ abs.whiskerLeft (liftStrongTrans.{1} r) ≅
        rho ≫ iU ≫ abs.whiskerLeft absU) := by
    obtain ⟨e1⟩ := nonempty_whiskerLeft_comp_iso abs absU' (liftStrongTrans.{1} r)
    exact ⟨(Bicategory.whiskerLeftIso iU' e1).symm ≪≫ hrel⟩
  have hleftA : Nonempty (leftArgAssoc ≅ rho ≫ leftOldAssoc) :=
    bicategory_comp_lift_iso iU' (abs.whiskerLeft absU')
      (abs.whiskerLeft (liftStrongTrans.{1} (r ≫ F)))
      (abs.whiskerLeft (liftStrongTrans.{1} r))
      (abs.whiskerLeft (liftStrongTrans.{1} F))
      iU (abs.whiskerLeft absU) rho hcompL hrelL
  obtain ⟨hleft⟩ := hleftA
  let Farg : StackInGroupoids.Hom (twoFibreProductStack p' π') (schemeStack Y.scheme) :=
    r ≫ F
  have hfinal : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack p' π').toSchPseudofunctor)
      (G := (schemeStack Y.scheme).toSchPseudofunctor)) F' Farg) := by
    refine onComparison_unique_nonempty Y (n + 1) β p' π' iU' absU' F' hNew Farg ?_
    intro T
    obtain ⟨eArgOrig⟩ := nonempty_whiskerLeft_comp_iso abs absU'
      (liftStrongTrans.{1} (r ≫ F))
    have hArgOrig : (iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1} (r ≫ F))) ≅
        leftArgAssoc := by
      exact Bicategory.whiskerLeftIso iU' eArgOrig
    obtain ⟨eOldA⟩ := nonempty_whiskerLeft_comp_iso abs absU
      (liftStrongTrans.{1} F)
    have hOldOrigAssoc : leftOld ≅ leftOldAssoc := by
      exact Bicategory.whiskerLeftIso iU eOldA
    obtain ⟨eCast⟩ := cast_app_iso_nonempty Y T (rho ≫ leftOld)
    obtain ⟨eComp⟩ := cast_app_comp_iso (comp_catULift_eq_universalTargetCodomain Y)
      rho leftOld T
    have a1 := Pseudofunctor.StrongTrans.isoApp hArgOrig T
    have a2 := Pseudofunctor.StrongTrans.isoApp hleft T
    have a3 := (Pseudofunctor.StrongTrans.isoApp
      (Bicategory.whiskerLeftIso rho hOldOrigAssoc) T).symm
    have a5 := Pseudofunctor.StrongTrans.isoApp (Bicategory.whiskerLeftIso rho eOldNew) T
    have a6 := Pseudofunctor.StrongTrans.isoApp eEval T
    have c1 := a1 ≪≫ a2 ≪≫ a3 ≪≫ eCast ≪≫ eComp
    have c2 := a5 ≪≫ a6
    exact ⟨c1 ≪≫ c2⟩
  obtain ⟨hfinal⟩ := hfinal
  exact ⟨hfinal.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The contraction's first projection is the stabilization map. -/
theorem stackContraction_fst
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B' C' : StackInGroupoids.{0}}
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (n + 1) β).IsClosedUnderMapObj]
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (π : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom (stableMapDMRealization Y (n + 1) β).X B')
    (π' : StackInGroupoids.Hom C' B')
    (g : StackOver.Hom (stableMapDMRealization Y (n + 1) β)
      (stableMapDMRealization Y n β))
    {iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1)}
    (absU : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p π).comp catULift.{1})
    {iU' : (tautologicalCurve Y (n + 1) β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y (n + 1) β).1)}
    (hiU' : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y (n + 1) β).1 iU')
    (absU' : sliceExtension (tautologicalCurve Y (n + 1) β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p' π').comp catULift.{1})
    (heAbsU' : ∀ T : Scheme.{0}, (absU'.app ⟨op T⟩).toFunctor.IsEquivalence)
    (rho : (tautologicalCurve Y (n + 1) β).1 ⟶ (tautologicalCurve Y n β).1)
    (r : TauCeti.Stack.twoFiberProduct p' π' ⟶ TauCeti.Stack.twoFiberProduct p π)
    (hrel : Nonempty (iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (absU' ≫ liftStrongTrans.{1} r) ≅
      rho ≫ iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft absU))
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iM' : (degreeStableMapProperty Y (n + 1) β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor)
    (qSlice : (degreeStableMapProperty Y (n + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y n β).fullsubcategory)
    (htheta : rho ≫ (tautologicalCurve Y n β).2 ≅
      (tautologicalCurve Y (n + 1) β).2 ≫ liftStrongTrans.{1} qSlice)
    (hπ₀ : Nonempty
      ((iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (absU ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p π))) ≅
        ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM) ≫
          eqToHom (pseudofunctor_comp_assoc
            (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
            (stableMapDMRealization Y n β).X.toSchPseudofunctor catULift.{1})))
    (hπ₁ : Nonempty
      ((iU' ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (absU' ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π'))) ≅
        ((tautologicalCurve Y (n + 1) β).2 ≫ liftStrongTrans.{1} iM') ≫
          eqToHom (pseudofunctor_comp_assoc
            (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
            (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor catULift.{1})))
    (hLiftedCoh : Nonempty
      ((liftStrongTrans.{1} iM' ≫ eqToHom (pseudofunctor_comp_assoc
          (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
          (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor catULift.{1})) ≫
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (liftStrongTrans.{1} g.left) ≅
        liftStrongTrans.{1} qSlice ≫
          (liftStrongTrans.{1} iM ≫ eqToHom (pseudofunctor_comp_assoc
            (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
            (stableMapDMRealization Y n β).X.toSchPseudofunctor catULift.{1})))) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := TauCeti.Stack.twoFiberProduct p' π')
      (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (r ≫ TauCeti.Stack.twoFiberProduct.fst p π)
      (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)) := by
  classical
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} := (tautologicalCurve Y n β).1
  let U₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} := (tautologicalCurve Y (n + 1) β).1
  let Mabs : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
    (stableMapDMRealization Y n β).X.toSchPseudofunctor
  let Mabs' : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
    (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor
  let jU : abs.comp (sliceExtension U₀) ⟶ abs.comp ((TauCeti.Stack.twoFiberProduct p π).comp catULift.{1}) :=
    abs.whiskerLeft absU
  let jU' : abs.comp (sliceExtension U₁) ⟶ abs.comp ((TauCeti.Stack.twoFiberProduct p' π').comp catULift.{1}) :=
    abs.whiskerLeft absU'
  let rL := abs.whiskerLeft (liftStrongTrans.{1} r)
  let FL := abs.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p π))
  let FL2 := abs.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π'))
  let G2 := abs.whiskerLeft (liftStrongTrans.{1} g.left)
  let rF1 := abs.whiskerLeft (liftStrongTrans.{1} (r ≫ TauCeti.Stack.twoFiberProduct.fst p π))
  let rF2 := abs.whiskerLeft (liftStrongTrans.{1}
    (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left))
  let s₀ : U₀ ⟶ ((degreeStableMapProperty Y n β).fullsubcategory).comp catULift.{1} :=
    (tautologicalCurve Y n β).2
  let s₁ : U₁ ⟶ ((degreeStableMapProperty Y (n + 1) β).fullsubcategory).comp catULift.{1} :=
    (tautologicalCurve Y (n + 1) β).2
  let k₀ : ((degreeStableMapProperty Y n β).fullsubcategory).comp catULift.{1} ⟶
      (abs.comp Mabs).comp catULift.{1} := liftStrongTrans.{1} iM
  let k₁ : ((degreeStableMapProperty Y (n + 1) β).fullsubcategory).comp catULift.{1} ⟶
      (abs.comp Mabs').comp catULift.{1} := liftStrongTrans.{1} iM'
  let r₀ : (abs.comp Mabs).comp catULift.{1} ⟶ abs.comp (Mabs.comp catULift.{1}) :=
    eqToHom (pseudofunctor_comp_assoc abs Mabs catULift.{1})
  let r₁ : (abs.comp Mabs').comp catULift.{1} ⟶ abs.comp (Mabs'.comp catULift.{1}) :=
    eqToHom (pseudofunctor_comp_assoc abs Mabs' catULift.{1})
  let qL : ((degreeStableMapProperty Y (n + 1) β).fullsubcategory).comp catULift.{1} ⟶
      ((degreeStableMapProperty Y n β).fullsubcategory).comp catULift.{1} :=
    liftStrongTrans.{1} qSlice
  let iM₀Lift : ((degreeStableMapProperty Y n β).fullsubcategory).comp catULift.{1} ⟶
      abs.comp (Mabs.comp catULift.{1}) := k₀ ≫ r₀
  let iM₁Lift : ((degreeStableMapProperty Y (n + 1) β).fullsubcategory).comp catULift.{1} ⟶
      abs.comp (Mabs'.comp catULift.{1}) := k₁ ≫ r₁
  let leftπ₀ : U₀ ⟶ abs.comp (Mabs.comp catULift.{1}) :=
    iU ≫ abs.whiskerLeft (absU ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p π))
  let rightπ₀ : U₀ ⟶ abs.comp (Mabs.comp catULift.{1}) := (s₀ ≫ k₀) ≫ r₀
  let leftπ₁ : U₁ ⟶ abs.comp (Mabs'.comp catULift.{1}) :=
    iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π'))
  let rightπ₁ : U₁ ⟶ abs.comp (Mabs'.comp catULift.{1}) := (s₁ ≫ k₁) ≫ r₁
  obtain ⟨hπ₀⟩ := hπ₀
  obtain ⟨hπ₁⟩ := hπ₁
  obtain ⟨hLiftedCoh⟩ := hLiftedCoh
  obtain ⟨hrel⟩ := hrel
  have hleftπ₀Iso : leftπ₀ ≅ rightπ₀ := hπ₀
  have hleftπ₁Iso : leftπ₁ ≅ rightπ₁ := hπ₁
  -- first restriction
  have hcompL1 : Nonempty (rF1 ≅ rL ≫ FL) :=
    nonempty_whiskerLeft_vcomp_iso abs
      (liftStrongTrans_vcomp_iso r (TauCeti.Stack.twoFiberProduct.fst p π))
  obtain ⟨hcompL1⟩ := hcompL1
  have hrelL : Nonempty (iU' ≫ jU' ≫ rL ≅ rho ≫ iU ≫ jU) := by
    obtain ⟨e⟩ := nonempty_whiskerLeft_comp_iso abs absU' (liftStrongTrans.{1} r)
    exact ⟨(Bicategory.whiskerLeftIso iU' e).symm ≪≫ hrel⟩
  obtain ⟨hrelL⟩ := hrelL
  obtain ⟨hcore1⟩ := bicategory_comp_lift_iso iU' jU' rF1 rL FL iU jU rho
    ⟨hcompL1⟩ ⟨hrelL⟩
  obtain ⟨eSplit1⟩ := nonempty_whiskerLeft_comp_iso abs absU'
    (liftStrongTrans.{1} (r ≫ TauCeti.Stack.twoFiberProduct.fst p π))
  have hraw1 : (iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
      (r ≫ TauCeti.Stack.twoFiberProduct.fst p π))) ≅ (iU' ≫ jU' ≫ rF1) :=
    Bicategory.whiskerLeftIso iU' eSplit1
  obtain ⟨eJFL⟩ := nonempty_whiskerLeft_comp_iso abs absU
    (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p π))
  have hmid1 : (rho ≫ iU ≫ (jU ≫ FL)) ≅ rho ≫ rightπ₀ := by
    have e1 : iU ≫ (jU ≫ FL) ≅ leftπ₀ :=
      Bicategory.whiskerLeftIso iU eJFL.symm
    have e2 : rho ≫ (iU ≫ (jU ≫ FL)) ≅ rho ≫ leftπ₀ :=
      Bicategory.whiskerLeftIso rho e1
    exact e2 ≪≫ Bicategory.whiskerLeftIso rho hleftπ₀Iso
  obtain ⟨hrho2⟩ := bicategory_rho_rightπ_iso rho s₀ k₀ r₀ s₁ qL ⟨htheta⟩
  have hres1 : Nonempty
      ((iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
          (r ≫ TauCeti.Stack.twoFiberProduct.fst p π))) ≅
        s₁ ≫ (qL ≫ iM₀Lift)) := by
    refine ⟨hraw1 ≪≫ hcore1 ≪≫ hmid1 ≪≫ ?_⟩
    exact hrho2
  -- second restriction
  have hraw2 : (iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
      (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left))) ≅
      iU' ≫ (jU' ≫ (FL2 ≫ G2)) := by
    let hcompF2 := Classical.choice (liftStrongTrans_vcomp_iso
      (TauCeti.Stack.twoFiberProduct.fst p' π') g.left)
    let eW := Classical.choice (nonempty_whiskerLeft_iso abs
      (Bicategory.whiskerLeftIso absU' hcompF2))
    let eS1 := Classical.choice (nonempty_whiskerLeft_comp_iso abs absU'
      (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π') ≫
        liftStrongTrans.{1} g.left))
    let eS2 := Classical.choice (nonempty_whiskerLeft_comp_iso abs
      (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π'))
      (liftStrongTrans.{1} g.left))
    exact Bicategory.whiskerLeftIso iU' eW ≪≫
      Bicategory.whiskerLeftIso iU' (eS1 ≪≫ Bicategory.whiskerLeftIso jU' eS2)
  obtain ⟨eAssocR⟩ := bicategory_assoc_right_iso iU' jU' FL2 G2
  have hsplit2 : (iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
      (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left))) ≅
      (iU' ≫ jU' ≫ FL2) ≫ G2 := hraw2 ≪≫ eAssocR.symm
  obtain ⟨eSplitP1⟩ := nonempty_whiskerLeft_comp_iso abs absU'
    (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p' π'))
  have hleftπ1Assoc : (iU' ≫ jU' ≫ FL2) ≅ leftπ₁ :=
    (Bicategory.whiskerLeftIso iU' eSplitP1).symm
  have hrightπ1Assoc : rightπ₁ ≅ s₁ ≫ iM₁Lift :=
    Bicategory.associator s₁ k₁ r₁
  have hres2 : Nonempty
      ((iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
          (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left))) ≅
        s₁ ≫ (qL ≫ iM₀Lift)) := by
    refine ⟨hsplit2 ≪≫ ?_⟩
    refine Bicategory.whiskerRightIso (hleftπ1Assoc ≪≫ hleftπ₁Iso ≪≫ hrightπ1Assoc) G2 ≪≫ ?_
    refine Bicategory.associator s₁ iM₁Lift G2 ≪≫ ?_
    exact Bicategory.whiskerLeftIso s₁ hLiftedCoh
  obtain ⟨hres1⟩ := hres1
  obtain ⟨hres2⟩ := hres2
  have hres12 : Nonempty
      ((iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
          (r ≫ TauCeti.Stack.twoFiberProduct.fst p π))) ≅
        (iU' ≫ abs.whiskerLeft (absU' ≫ liftStrongTrans.{1}
          (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)))) :=
    ⟨hres1 ≪≫ hres2.symm⟩
  obtain ⟨ebig⟩ := nonempty_iso_of_lift_restriction hiU' absU' heAbsU' hres12
  have hu : unliftStrongTrans.{1} (liftStrongTrans.{1}
      (r ≫ TauCeti.Stack.twoFiberProduct.fst p π)) ≅
      unliftStrongTrans.{1} (liftStrongTrans.{1}
        (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)) :=
    unliftStrongTransIso ebig
  obtain ⟨hu1⟩ : Nonempty
      (unliftStrongTrans.{1} (liftStrongTrans.{1}
        (r ≫ TauCeti.Stack.twoFiberProduct.fst p π)) ≅
        (r ≫ TauCeti.Stack.twoFiberProduct.fst p π)) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso
      (r ≫ TauCeti.Stack.twoFiberProduct.fst p π)
  obtain ⟨hu2⟩ : Nonempty
      (unliftStrongTrans.{1} (liftStrongTrans.{1}
        (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)) ≅
        (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso
      (TauCeti.Stack.twoFiberProduct.fst p' π' ≫ g.left)
  exact ⟨hu1.symm ≪≫ hu ≪≫ hu2⟩

end HodgeAtoms.Stack

