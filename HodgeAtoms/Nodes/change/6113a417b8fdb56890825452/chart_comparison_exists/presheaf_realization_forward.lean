module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restricted_differential_presheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_vanish

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory


set_option backward.isDefEq.respectTransparency false in
private def chartPresheafForwardMapApp
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site) :
    (relativeChartDifferentialPresheaf c.source.object
      (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj (op T) ⟶
      c.ordinaryModule.val.obj (op T) := by
  letI := isIso_toSheafify_structurePresheaf X
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  let F := relativeChartSiteFunctor c.source.object
  let α := (inducedEtaleRingedToposMorphism f hY hX).structureMap
  let Rchart := chartRealizationStructureRingPresheaf
    (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
  let αT := α.hom.app (op (F.obj T))
  letI : Algebra (((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hY hX).geometric).obj
      (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op (F.obj T)))
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T))) :=
    αT.hom.toAlgebra
  let ηInvT : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)) →+*
      Rchart.obj (op T) :=
    (ηIso.inv.app (op (F.obj T))).hom
  letI : Module ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    Module.compHom (c.ordinaryModule.val.obj (op T)) ηInvT
  letI : Module (((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hY hX).geometric).obj
      (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    Module.compHom (c.ordinaryModule.val.obj (op T)) (ηInvT.comp αT.hom)
  letI : IsScalarTower
      (((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hY hX).geometric).obj
        (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op (F.obj T)))
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let der : Derivation
      (((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hY hX).geometric).obj
        (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op (F.obj T)))
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    { toFun := fun x =>
        ordinaryChartDerivationValue c.source.chart c.schemeMap T
          (schemeChartToBase_etale c.source.chart T) (ηInvT x)
      map_add' := fun x y => by
        rw [ηInvT.map_add, ordinaryChartDerivationValue_add]
      map_smul' := fun r x => by
        have hv : ordinaryChartDerivationValue c.source.chart c.schemeMap T
            (schemeChartToBase_etale c.source.chart T) (ηInvT (αT.hom r)) = 0 :=
          ordinaryChartDerivationValue_vanish_structureMap c T r
        change ordinaryChartDerivationValue c.source.chart c.schemeMap T
            (schemeChartToBase_etale c.source.chart T) (ηInvT (αT.hom r * x)) =
          (ηInvT (αT.hom r)) • (show c.ordinaryModule.val.obj (op T) from
            ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) (ηInvT x))
        rw [ηInvT.map_mul, ordinaryChartDerivationValue_mul, hv, smul_zero, add_zero]
      leibniz' := fun x y => by
        change ordinaryChartDerivationValue c.source.chart c.schemeMap T
            (schemeChartToBase_etale c.source.chart T) (ηInvT (x * y)) =
          (ηInvT x) • (show c.ordinaryModule.val.obj (op T) from
            ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) (ηInvT y)) +
          (ηInvT y) • (show c.ordinaryModule.val.obj (op T) from
            ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) (ηInvT x))
        rw [ηInvT.map_mul, ordinaryChartDerivationValue_mul]
      map_one_eq_zero' := by
        change ordinaryChartDerivationValue c.source.chart c.schemeMap T
            (schemeChartToBase_etale c.source.chart T) (ηInvT 1) = 0
        rw [ηInvT.map_one]
        have h := ordinaryChartDerivationValue_mul c T 1 1
        rw [mul_one, one_smul] at h
        exact (add_left_cancel ((add_zero _).trans h)).symm }
  let lmap : ↥(CommRingCat.KaehlerDifferential αT) →ₗ[
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T))]
      c.ordinaryModule.val.obj (op T) :=
    der.liftKaehlerDifferential
  let PT := (relativeChartDifferentialPresheaf c.source.object α).obj (op T)
  exact ModuleCat.ofHom (R := Rchart.obj (op T))
    (X := PT) (Y := c.ordinaryModule.val.obj (op T))
    { toFun := fun ω => lmap ω
      map_add' := fun ω₁ ω₂ => lmap.map_add ω₁ ω₂
      map_smul' := fun r ω => by
        let ω' : ↥(CommRingCat.KaehlerDifferential αT) := ω
        have h := lmap.map_smul ((ηIso.hom.app (op (F.obj T))).hom r) ω'
        change lmap (((ηIso.hom.app (op (F.obj T))).hom r) • ω') = r • lmap ω'
        rw [h]
        change (ηInvT ((ηIso.hom.app (op (F.obj T))).hom r)) • lmap ω' = r • lmap ω'
        have hcancel : ηInvT ((ηIso.hom.app (op (F.obj T))).hom r) = r :=
          congrArg (fun m => (m.app (op (F.obj T))).hom r) ηIso.hom_inv_id
        rw [hcancel] }

set_option backward.isDefEq.respectTransparency false in
private lemma chartPresheafForwardMapApp_apply_d_raw
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site)
    (x : (structureSheafCommRing X.toSchPseudofunctor).obj.obj
      (op ((relativeChartSiteFunctor c.source.object).obj T))) :
    letI := isIso_toSheafify_structurePresheaf X
    let ηIso : structurePresheaf X.toSchPseudofunctor ≅
        (structureSheafCommRing X.toSchPseudofunctor).obj :=
      asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor))
    chartPresheafForwardMapApp c T
        ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
          (X := op ((relativeChartSiteFunctor c.source.object).obj T)) x) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T)
        ((ηIso.inv.app (op ((relativeChartSiteFunctor c.source.object).obj T))).hom x) := by
  let _ := isIso_toSheafify_structurePresheaf X
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  let F := relativeChartSiteFunctor c.source.object
  let α := (inducedEtaleRingedToposMorphism f hY hX).structureMap
  let Rchart := chartRealizationStructureRingPresheaf
    (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
  let R := ((Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism f hY hX).geometric).obj
      (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op (F.obj T))
  let αT := α.hom.app (op (F.obj T))
  let _ : Algebra R ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T))) :=
    αT.hom.toAlgebra
  let ηInvT : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)) →+*
      Rchart.obj (op T) :=
    (ηIso.inv.app (op (F.obj T))).hom
  let _ : Module ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    Module.compHom (c.ordinaryModule.val.obj (op T)) ηInvT
  let _ : Module R (c.ordinaryModule.val.obj (op T)) :=
    Module.compHom (c.ordinaryModule.val.obj (op T)) (ηInvT.comp αT.hom)
  let _ : IsScalarTower R ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T)))
      (c.ordinaryModule.val.obj (op T)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  dsimp only [chartPresheafForwardMapApp]
  exact Derivation.liftKaehlerDifferential_comp_D (R := R) _ x

lemma kaehlerDifferential_restrictScalars_ext
    {A B : CommRingCat.{u + 1}} (f : A ⟶ B) {R : RingCat.{u + 1}}
    (e : R ≅ (forget₂ CommRingCat RingCat).obj B) {M : ModuleCat.{u + 1} R}
    (L₁ L₂ : (ModuleCat.restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential f) ⟶ M)
    (h : ∀ x : B,
      L₁ (CommRingCat.KaehlerDifferential.d x) = L₂ (CommRingCat.KaehlerDifferential.d x)) :
    L₁ = L₂ := by
  let M' : ModuleCat.{u + 1} B := (ModuleCat.restrictScalars e.inv.hom).obj M
  let L₁' : CommRingCat.KaehlerDifferential f ⟶ M' :=
    ModuleCat.ofHom (R := B) (X := CommRingCat.KaehlerDifferential f) (Y := M')
      { toFun := fun ω => L₁ ω
        map_add' := fun ω₁ ω₂ => L₁.hom.map_add ω₁ ω₂
        map_smul' := fun b ω => by
          have hb : e.hom.hom (e.inv.hom b) = b := congrArg (fun m => m.hom b) e.inv_hom_id
          have hsm := L₁.hom.map_smul (e.inv.hom b) ω
          change L₁ ((e.hom.hom (e.inv.hom b)) • ω) = e.inv.hom b • L₁ ω at hsm
          rwa [hb] at hsm }
  let L₂' : CommRingCat.KaehlerDifferential f ⟶ M' :=
    ModuleCat.ofHom (R := B) (X := CommRingCat.KaehlerDifferential f) (Y := M')
      { toFun := fun ω => L₂ ω
        map_add' := fun ω₁ ω₂ => L₂.hom.map_add ω₁ ω₂
        map_smul' := fun b ω => by
          have hb : e.hom.hom (e.inv.hom b) = b := congrArg (fun m => m.hom b) e.inv_hom_id
          have hsm := L₂.hom.map_smul (e.inv.hom b) ω
          change L₂ ((e.hom.hom (e.inv.hom b)) • ω) = e.inv.hom b • L₂ ω at hsm
          rwa [hb] at hsm }
  have hEq : L₁' = L₂' := CommRingCat.KaehlerDifferential.ext h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  exact congrArg (fun m : CommRingCat.KaehlerDifferential f ⟶ M' => m ω) hEq

set_option backward.isDefEq.respectTransparency false in
private lemma chartPresheafForwardMapApp_naturality
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    {T₁ T₂ : c.siteᵒᵖ} (g : T₁ ⟶ T₂) :
    let α := (inducedEtaleRingedToposMorphism f hY hX).structureMap
    let Rchart := chartRealizationStructureRingPresheaf
      (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
    (relativeChartDifferentialPresheaf c.source.object α).map g ≫
        (ModuleCat.restrictScalars (Rchart.map g).hom).map
          (chartPresheafForwardMapApp c T₂.unop) =
      chartPresheafForwardMapApp c T₁.unop ≫ c.ordinaryModule.val.map g := by
  rcases T₁ with ⟨T₁⟩
  rcases T₂ with ⟨T₂⟩
  rcases g with ⟨g⟩
  intro α Rchart
  let _ := isIso_toSheafify_structurePresheaf X
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  let F := relativeChartSiteFunctor c.source.object
  let eT₁ : Rchart.obj (op T₁) ≅
      (forget₂ CommRingCat RingCat).obj
        ((structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj T₁))) :=
    (forget₂ CommRingCat RingCat).mapIso (ηIso.app (op (F.obj T₁)))
  refine kaehlerDifferential_restrictScalars_ext (α.hom.app (op (F.obj T₁))) eT₁ _ _ fun x => ?_
  have hmap : ((relativeChartDifferentialPresheaf c.source.object α).map g.op)
      ((derivation' α.hom).d (X := op (F.obj T₁)) x) =
      (derivation' α.hom).d (X := op (F.obj T₂))
        ((structureSheafCommRing X.toSchPseudofunctor).obj.map (F.map g).op x) :=
    PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      α.hom (F.map g).op x
  change chartPresheafForwardMapApp c T₂
      (((relativeChartDifferentialPresheaf c.source.object α).map g.op)
        ((derivation' α.hom).d (X := op (F.obj T₁)) x)) =
    c.ordinaryModule.val.map g.op
      (chartPresheafForwardMapApp c T₁ ((derivation' α.hom).d (X := op (F.obj T₁)) x))
  rw [hmap, chartPresheafForwardMapApp_apply_d_raw c T₂,
    chartPresheafForwardMapApp_apply_d_raw c T₁, ordinaryChartDerivationValue_nat c g]
  congr 1
  exact ConcreteCategory.congr_hom (ηIso.inv.naturality (F.map g).op) x

set_option backward.isDefEq.respectTransparency false in
def chartPresheafForwardMap
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    relativeChartDifferentialPresheaf c.source.object
        (inducedEtaleRingedToposMorphism f hY hX).structureMap ⟶
      c.ordinaryModule.val where
  app T := chartPresheafForwardMapApp c T.unop
  naturality {_ _} g := chartPresheafForwardMapApp_naturality c g

set_option backward.isDefEq.respectTransparency false in
lemma chartPresheafForwardMap_apply_d
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (T : c.site) (a : globalFunctions T.object.V.obj) :
    (chartPresheafForwardMap c).app (op T)
        ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
          (X := op ((relativeChartSiteFunctor c.source.object).obj T))
          ((toSheafify (etaleTopology X.toSchPseudofunctor)
            (structurePresheaf X.toSchPseudofunctor)).app
            (op ((relativeChartSiteFunctor c.source.object).obj T)) a)) =
      ordinaryChartDerivationValue c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T) a := by
  let _ := isIso_toSheafify_structurePresheaf X
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  change chartPresheafForwardMapApp c T _ = _
  rw [chartPresheafForwardMapApp_apply_d_raw c T]
  congr 1
  exact congrArg (fun m => (m.app (op ((relativeChartSiteFunctor c.source.object).obj T))).hom a)
    ηIso.hom_inv_id

/-! ### Helper 7: Local bijectivity on affine-over-affine refinements -/

lemma bijective_of_kaehler_comparison
    {R A : CommRingCat.{u}} [Algebra R A]
    {E B : CommRingCat.{u + 1}} (α : E ⟶ B)
    {R0 : RingCat.{u + 1}} (eB : R0 ≅ (forget₂ CommRingCat RingCat).obj B)
    (ρ : R0 ≃+* A)
    {M : ModuleCat.{u + 1} R0}
    (fwd : (ModuleCat.restrictScalars eB.hom.hom).obj (CommRingCat.KaehlerDifferential α) ⟶ M)
    (ΦFun : M → Ω[A⁄R])
    (hΦ_bij : Function.Bijective ΦFun)
    (hΦ_add : ∀ m₁ m₂, ΦFun (m₁ + m₂) = ΦFun m₁ + ΦFun m₂)
    (hΦ_smul : ∀ (a : R0) (m : M), ΦFun (a • m) = ρ a • ΦFun m)
    (hΦ_fwd : ∀ a : R0,
      ΦFun (fwd (CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom a))) =
        KaehlerDifferential.D R A (ρ a))
    (hR_vanish : ∀ r : R,
      CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm (algebraMap R A r))) = 0) :
    Function.Bijective fwd := by
  let P := (ModuleCat.restrictScalars eB.hom.hom).obj (CommRingCat.KaehlerDifferential α)
  let _ : Module A P := Module.compHom P ρ.symm.toRingHom
  let _ : Module R P := Module.compHom P (ρ.symm.toRingHom.comp (algebraMap R A))
  let _ : IsScalarTower R A P := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : Algebra E B := α.hom.toAlgebra
  let derP : Derivation R A P :=
    { toFun := fun a =>
        CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm a))
      map_add' := fun a b => by
        change CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm (a + b))) =
          CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm a)) +
          CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm b))
        rw [map_add, map_add]
        exact (KaehlerDifferential.D E B).map_add _ _
      map_smul' := fun r a => by
        rw [Algebra.smul_def]
        change CommRingCat.KaehlerDifferential.d (f := α)
            (eB.hom.hom (ρ.symm (algebraMap R A r * a))) =
          (ρ.symm (algebraMap R A r)) •
            (show P from CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm a)))
        rw [map_mul, map_mul]
        change KaehlerDifferential.D E B
            (eB.hom.hom (ρ.symm (algebraMap R A r)) * eB.hom.hom (ρ.symm a)) =
          (eB.hom.hom (ρ.symm (algebraMap R A r))) •
            KaehlerDifferential.D E B (eB.hom.hom (ρ.symm a))
        rw [(KaehlerDifferential.D E B).leibniz]
        have h0 : KaehlerDifferential.D E B (eB.hom.hom (ρ.symm (algebraMap R A r))) = 0 :=
          hR_vanish r
        rw [h0, smul_zero, add_zero]
      leibniz' := fun a b => by
        change CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm (a * b))) =
          (ρ.symm a) • (show P from CommRingCat.KaehlerDifferential.d (f := α)
            (eB.hom.hom (ρ.symm b))) +
          (ρ.symm b) • (show P from CommRingCat.KaehlerDifferential.d (f := α)
            (eB.hom.hom (ρ.symm a)))
        rw [map_mul, map_mul]
        exact (KaehlerDifferential.D E B).leibniz _ _
      map_one_eq_zero' := by
        change CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm 1)) = 0
        rw [map_one, map_one]
        exact (KaehlerDifferential.D E B).map_one_eq_zero }
  let ψ : Ω[A⁄R] →ₗ[A] P := derP.liftKaehlerDifferential
  have hright : ∀ m : M, fwd (ψ (ΦFun m)) = m := by
    intro m
    apply hΦ_bij.1
    let compL : Ω[A⁄R] →ₗ[A] Ω[A⁄R] :=
      { toFun := fun ω => ΦFun (fwd (ψ ω))
        map_add' := fun ω₁ ω₂ => by
          show ΦFun (fwd (ψ (ω₁ + ω₂))) = ΦFun (fwd (ψ ω₁)) + ΦFun (fwd (ψ ω₂))
          rw [map_add, fwd.hom.map_add, hΦ_add]
        map_smul' := fun a ω => by
          show ΦFun (fwd (ψ (a • ω))) = a • ΦFun (fwd (ψ ω))
          rw [map_smul]
          change ΦFun (fwd (ρ.symm a • ψ ω)) = a • ΦFun (fwd (ψ ω))
          rw [fwd.hom.map_smul, hΦ_smul, RingEquiv.apply_symm_apply] }
    have hcomp_id : compL = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change ΦFun (fwd (ψ (KaehlerDifferential.D R A a))) = KaehlerDifferential.D R A a
      have h1 : ψ (KaehlerDifferential.D R A a) =
          CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm a)) :=
        Derivation.liftKaehlerDifferential_comp_D derP a
      rw [h1, hΦ_fwd (ρ.symm a), RingEquiv.apply_symm_apply]
    exact congrArg (fun L : Ω[A⁄R] →ₗ[A] Ω[A⁄R] => L (ΦFun m)) hcomp_id
  have hleft : ∀ ω : P, ψ (ΦFun (fwd ω)) = ω := by
    let back : P ⟶ P :=
      ModuleCat.ofHom (R := R0) (X := P) (Y := P)
        { toFun := fun ω => ψ (ΦFun (fwd ω))
          map_add' := fun ω₁ ω₂ => by
            show ψ (ΦFun (fwd (ω₁ + ω₂))) = ψ (ΦFun (fwd ω₁)) + ψ (ΦFun (fwd ω₂))
            rw [fwd.hom.map_add, hΦ_add, map_add]
          map_smul' := fun a ω => by
            show ψ (ΦFun (fwd (a • ω))) = a • ψ (ΦFun (fwd ω))
            rw [fwd.hom.map_smul, hΦ_smul, map_smul]
            change ρ.symm (ρ a) • ψ (ΦFun (fwd ω)) = a • ψ (ΦFun (fwd ω))
            rw [RingEquiv.symm_apply_apply] }
    have hback_id : back = 𝟙 P := by
      refine kaehlerDifferential_restrictScalars_ext α eB back (𝟙 P) fun x => ?_
      let a : R0 := eB.inv.hom x
      have ha : eB.hom.hom a = x := congrArg (fun m => m.hom x) eB.inv_hom_id
      change ψ (ΦFun (fwd (CommRingCat.KaehlerDifferential.d (f := α) x))) =
        CommRingCat.KaehlerDifferential.d (f := α) x
      rw [← ha, hΦ_fwd a]
      have h1 : ψ (KaehlerDifferential.D R A (ρ a)) =
          CommRingCat.KaehlerDifferential.d (f := α) (eB.hom.hom (ρ.symm (ρ a))) :=
        Derivation.liftKaehlerDifferential_comp_D derP (ρ a)
      rw [h1, RingEquiv.symm_apply_apply]
    intro ω
    exact congrArg (fun m : P ⟶ P => m ω) hback_id
  exact Function.bijective_iff_has_inverse.mpr ⟨fun m => ψ (ΦFun m), hleft, hright⟩


end HodgeAtoms.Stack
