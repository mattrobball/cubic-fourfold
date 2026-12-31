module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.comparison_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.holomorphic_wedge_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.is_iso.restrict_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.jacobian_chart_frame
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.AlgebraicGeometry.Modules.TildeExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Shift.Adjunction

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The canonical comparison `φ_p : (Ω^p_{Y/ℂ})^{an} → Ω^p_{Y^{an},hol}` for a smooth
separated complex algebraic variety `Y` of relative dimension `m`: the composite of
the analytification exterior-power comparison
`(⋀^p Ω¹)^{an} → ⋀^p (Ω¹)^{an}`, the `p`-th exterior power of the comparison map
`φ₁ : (Ω¹)^{an} → Ω¹_{hol}` from `analytificationComparisonMap`, and the holomorphic
wedge map `⋀^p Ω¹_{hol} → Ω^p_{hol}` from `holomorphicWedgeMap`. On local sections it
sends `a • ((dg₁ ∧ ⋯ ∧ dgₚ) ⊗ 1)|_W` to `a • (d_hol(g₁∘f) ∧ ⋯ ∧ d_hol(gₚ∘f))`, and
for `p = 0` sends `1 ⊗ a` to `a`; these sections generate locally, so it is
determined by this formula. -/
noncomputable def canonicalSheafAnalytificationMap
    (Y : Over (Spec ↧ℂ)) (m p : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)] :
    analytificationOfModule Y m
        ((SheafOfModules.exteriorPower Y.left.sheaf p).obj
          (AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left)) ⟶
      holomorphicFormSheaf m p (ComplexPoint Y) :=
  let a : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying,
      AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
  letI : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  let φ_Y := pointwiseEvaluationRingSheafMorphism Y m a rfl
  letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
  let hCom := analytificationComparisonMap Y m
  let φ₁ : analytificationOfModule Y m L ⟶ holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y) :=
    Classical.choose ((Classical.choose_spec hCom).2.2.exists)
  let e₁ := (SheafOfModules.pullbackExteriorPowerComparison
    (S := Y.left.sheaf)
    (R := TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin m → ℂ))
      (AlgebraicGeometry.ComplexPoint Y))
    (SheafOfModules.pullbackPushforwardAdjunction φ_Y) p).app L
  let e₂ := (SheafOfModules.exteriorPower
    (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin m → ℂ))
      (AlgebraicGeometry.ComplexPoint Y)) p).map φ₁
  let e₃ := (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).2.1
  e₁ ≫ e₂ ≫ e₃

private theorem pullbackObjFreeIso_hom_val_app_unit_freeSection
    {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify K AddCommGrpCat.{0}] [K.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {F : C ⥤ D} [F.IsContinuous J K] [F.Final]
    {S : Sheaf J CommRingCat.{0}} {R : Sheaf K CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      (F.sheafPushforwardContinuous RingCat.{0} J K).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (I : Type) (i : I) (W : Cᵒᵖ) :
    ((SheafOfModules.pullbackObjFreeIso φ I).hom).val.app (F.op.obj W)
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app
        (SheafOfModules.free I)).val.app W
        ((SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf S) i).eval W)) =
      (SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf R) i).eval
        (F.op.obj W) := by
  have h1 : SheafOfModules.ιFree i ≫
      (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (SheafOfModules.free I) ≫
      (SheafOfModules.pushforward φ).map (SheafOfModules.pullbackObjFreeIso φ I).hom =
      SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward φ).map (SheafOfModules.ιFree i) := by
    rw [← (SheafOfModules.pullbackPushforwardAdjunction φ).unit_naturality_assoc,
      ← Functor.map_comp, SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom,
      Functor.map_comp, ← Category.assoc]
    congr 1
    have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
    rw [Adjunction.homEquiv_unit] at hu
    exact hu
  have h2 := ConcreteCategory.congr_hom (congrArg (fun α => α.val.app W) h1)
    (show (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf S)).val.obj W from
      (1 : (TauCeti.SheafOfModules.ringCatSheaf S).obj.obj W))
  refine h2.trans ?_
  change (SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf R) i).val.app
    (F.op.obj W) (φ.hom.app W 1) = _
  rw [map_one]
  rfl

private theorem exteriorPowerFreeIso_hom_val_app_mk
    {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {S : Sheaf J CommRingCat.{0}} (I : Type) [Finite I] [LinearOrder I] (p : ℕ)
    (W : Cᵒᵖ) (s : Set.powersetCard I p) :
    (SheafOfModules.exteriorPowerFreeIso (R := S) I p).hom.val.app W
      ((SheafOfModules.exteriorPowerIso p (SheafOfModules.free I)).inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := S.obj) p).obj
            (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val)).app W
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := S.obj)
              (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val W)
            (fun k => (SheafOfModules.freeSection
              (R := TauCeti.SheafOfModules.ringCatSheaf S)
              (s.val.orderEmbOfFin s.2 k)).eval W)))) =
      (SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf S) s).eval W := by
  have hcomp :
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := S.obj) p).obj
          (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val) ≫
        ((SheafOfModules.exteriorPowerIso p (SheafOfModules.free I)).inv ≫
          (SheafOfModules.exteriorPowerFreeIso (R := S) I p).hom).val =
      (SheafOfModules.presheafExteriorPowerFreeIso (R := S) I p).hom := by
    have he : (SheafOfModules.exteriorPowerIso p (SheafOfModules.free I)).inv ≫
        (SheafOfModules.exteriorPowerFreeIso (R := S) I p).hom =
        (PresheafOfModules.sheafification
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).map
          (SheafOfModules.presheafExteriorPowerFreeIso (R := S) I p).hom ≫
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).counit.app
          (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S)
            (Set.powersetCard I p)) := by
      rw [SheafOfModules.exteriorPowerFreeIso_hom, Iso.inv_hom_id_assoc,
        TauCeti.SheafOfModules.sheafificationIso_hom]
    rw [he]
    exact ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.naturality_assoc _ _).symm.trans
      ((congrArg ((SheafOfModules.presheafExteriorPowerFreeIso (R := S) I p).hom ≫ ·)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).right_triangle_components _)).trans
        (Category.comp_id _))
  let x : ((PresheafOfModulesOfCommRing.exteriorPower (R := S.obj) p).obj
      (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val).obj W :=
    ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := S.obj)
        (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val W)
      (fun k => (SheafOfModules.freeSection
        (R := TauCeti.SheafOfModules.ringCatSheaf S)
        (s.val.orderEmbOfFin s.2 k)).eval W)
  have hpt : (SheafOfModules.exteriorPowerFreeIso (R := S) I p).hom.val.app W
      ((SheafOfModules.exteriorPowerIso p (SheafOfModules.free I)).inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := S.obj) p).obj
            (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val)).app W x)) =
      (SheafOfModules.presheafExteriorPowerFreeIso (R := S) I p).hom.app W x :=
    ConcreteCategory.congr_hom (congrArg (fun α => α.app W) hcomp) x
  exact hpt.trans (SheafOfModules.presheafExteriorPowerFreeIso_hom_app_ιMulti_family
    (R := S) I p W s)

private theorem isIso_pullbackExteriorPowerComparison_free
    {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify K AddCommGrpCat.{0}] [K.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {F : C ⥤ D} [F.IsContinuous J K] [F.Final]
    {S : Sheaf J CommRingCat.{0}} {R : Sheaf K CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      (F.sheafPushforwardContinuous RingCat.{0} J K).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (I : Type) [Finite I] [LinearOrder I] (p : ℕ) :
    IsIso ((SheafOfModules.pullbackExteriorPowerComparison (S := S) (R := R)
      (SheafOfModules.pullbackPushforwardAdjunction φ) p).app
      (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I)) := by
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let c := (SheafOfModules.pullbackExteriorPowerComparison (S := S) (R := R) adj p).app
    (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I)
  let eS := SheafOfModules.exteriorPowerFreeIso (R := S) I p
  let eR := SheafOfModules.exteriorPowerFreeIso (R := R) I p
  let fI := SheafOfModules.pullbackObjFreeIso φ I
  let fP := SheafOfModules.pullbackObjFreeIso φ (Set.powersetCard I p)
  have hsq : c ≫ (SheafOfModules.exteriorPower R p).map fI.hom ≫ eR.hom =
      (SheafOfModules.pullback φ).map eS.hom ≫ fP.hom := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← cancel_epi eS.inv]
    refine Limits.Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := TauCeti.SheafOfModules.ringCatSheaf S)
        (Set.powersetCard I p)) _ _ fun s => ?_
    apply (SheafOfModules.unitHomEquiv _).injective
    ext W
    have heS_inv : eS.inv.val.app W
        ((SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf S) s).eval W) =
        (SheafOfModules.exteriorPowerIso p (SheafOfModules.free I)).inv.val.app W
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := S.obj) p).obj
              (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val)).app W
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := S.obj)
                (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf S) I).val W)
              (fun k => (SheafOfModules.freeSection
                (R := TauCeti.SheafOfModules.ringCatSheaf S)
                (s.val.orderEmbOfFin s.2 k)).eval W))) := by
      rw [← exteriorPowerFreeIso_hom_val_app_mk (S := S) I p W s]
      exact ConcreteCategory.congr_hom (congrArg (fun α => α.val.app W) eS.hom_inv_id) _
    have hlhs :
        eR.hom.val.app (F.op.obj W)
          (((SheafOfModules.exteriorPower R p).map fI.hom).val.app (F.op.obj W)
            (c.val.app (F.op.obj W)
              ((adj.unit.app ((SheafOfModules.exteriorPower S p).obj
                (SheafOfModules.free I))).val.app W
                (eS.inv.val.app W
                  ((SheafOfModules.freeSection
                    (R := TauCeti.SheafOfModules.ringCatSheaf S) s).eval W))))) =
        (SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf R) s).eval
          (F.op.obj W) := by
      rw [heS_inv]
      rw [← SheafOfModules.exteriorPowerMk_def]
      erw [SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
        (S := S) (R := R) adj p (SheafOfModules.free I) W]
      erw [SheafOfModules.exteriorPower_map_val_app_mk (R := R) p fI.hom (F.op.obj W)]
      rw [SheafOfModules.exteriorPowerMk_def]
      have hfun : (fun k => fI.hom.val.app (F.op.obj W)
          ((adj.unit.app (SheafOfModules.free I)).val.app W
            ((SheafOfModules.freeSection
              (R := TauCeti.SheafOfModules.ringCatSheaf S)
              (s.val.orderEmbOfFin s.2 k)).eval W))) =
          (fun k => (SheafOfModules.freeSection
            (R := TauCeti.SheafOfModules.ringCatSheaf R)
            (s.val.orderEmbOfFin s.2 k)).eval (F.op.obj W)) :=
        funext fun k => pullbackObjFreeIso_hom_val_app_unit_freeSection φ I _ W
      rw [hfun]
      exact exteriorPowerFreeIso_hom_val_app_mk (S := R) I p (F.op.obj W) s
    have hrhs :
        (eS.inv ≫ adj.unit.app ((SheafOfModules.exteriorPower S p).obj (SheafOfModules.free I)) ≫
          (SheafOfModules.pushforward φ).map ((SheafOfModules.pullback φ).map eS.hom ≫ fP.hom)) =
        adj.unit.app (SheafOfModules.free (Set.powersetCard I p)) ≫
          (SheafOfModules.pushforward φ).map fP.hom := by
      rw [Functor.map_comp, ← adj.unit_naturality_assoc, ← Functor.map_comp_assoc,
        ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    change eR.hom.val.app (F.op.obj W)
      (((SheafOfModules.exteriorPower R p).map fI.hom).val.app (F.op.obj W)
        (c.val.app (F.op.obj W)
          ((adj.unit.app ((SheafOfModules.exteriorPower S p).obj (SheafOfModules.free I))).val.app W
            (eS.inv.val.app W
              ((SheafOfModules.freeSection
                (R := TauCeti.SheafOfModules.ringCatSheaf S) s).eval W))))) =
      (eS.inv ≫ adj.unit.app ((SheafOfModules.exteriorPower S p).obj (SheafOfModules.free I)) ≫
        (SheafOfModules.pushforward φ).map ((SheafOfModules.pullback φ).map eS.hom ≫ fP.hom)).val.app W
          ((SheafOfModules.freeSection (R := TauCeti.SheafOfModules.ringCatSheaf S) s).eval W)
    rw [hlhs, hrhs]
    exact (pullbackObjFreeIso_hom_val_app_unit_freeSection φ (Set.powersetCard I p) s W).symm
  have hc_eq : c = (SheafOfModules.pullback φ).map eS.hom ≫ fP.hom ≫ eR.inv ≫
      ((SheafOfModules.exteriorPower R p).mapIso fI).inv := by
    rw [← cancel_mono ((SheafOfModules.exteriorPower R p).map fI.hom ≫ eR.hom)]
    simp only [Category.assoc, Functor.mapIso_inv, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hsq
  change IsIso c
  rw [hc_eq]
  infer_instance

private theorem exteriorPower_val_map_unit_mk
    {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {R : Sheaf J CommRingCat.{0}} (p : ℕ)
    (M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R))
    {U V : Cᵒᵖ} (ι : U ⟶ V)
    (m : Fin p → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) :
    ((SheafOfModules.exteriorPower R p).obj M).val.map ι
      ((SheafOfModules.exteriorPowerIso p M).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))) =
    (SheafOfModules.exteriorPowerIso p M).inv.val.app V
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app V
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val V)
          (fun i => M.val.map ι (m i)))) := by
  have h1 := ConcreteCategory.congr_hom
    ((SheafOfModules.exteriorPowerIso p M).inv.val.naturality ι)
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app U
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))
  have hu := ConcreteCategory.congr_hom
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).naturality ι)
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)
  refine (Eq.trans ?_ (congrArg
    (fun z => (SheafOfModules.exteriorPowerIso p M).inv.val.app V
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app V z))
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk p M.val ι m)))
  have h1' :
      ((SheafOfModules.exteriorPower R p).obj M).val.map ι
        ((SheafOfModules.exteriorPowerIso p M).inv.val.app U
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))) =
      (SheafOfModules.exteriorPowerIso p M).inv.val.app V
        (((PresheafOfModules.sheafification
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).val.map ι
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (h1.symm.trans (ConcreteCategory.comp_apply _ _ _))
  have hu' :
      ((PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).val.map ι
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app V
        (((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val).map ι
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)) :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (hu.symm.trans (ConcreteCategory.comp_apply _ _ _))
  exact h1'.trans (congrArg ((SheafOfModules.exteriorPowerIso p M).inv.val.app V) hu')

private theorem isIso_pullbackExteriorPowerComparison_over
    {C : Type} [SmallCategory C] [Limits.HasBinaryProducts C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {R : Sheaf J CommRingCat.{0}} (X : C)
    [(J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{0})]
    [HasWeakSheafify (J.over X) AddCommGrpCat.{0}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}]
    (p : ℕ) (M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    IsIso ((SheafOfModules.pullbackExteriorPowerComparison (S := R) (R := R.over X)
      (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) X) p).app M) := by
  let MX : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (R.over X)) := M.over X
  let idφ : TauCeti.SheafOfModules.ringCatSheaf (R.over X) ⟶
      ((Over.forget X).sheafPushforwardContinuous RingCat.{0} (J.over X) J).obj
        (TauCeti.SheafOfModules.ringCatSheaf R) :=
    𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over X))
  have _ : IsIso idφ := inferInstanceAs (IsIso (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over X))))
  let qNat := SheafOfModules.pushforwardExteriorPowerComparison (S := R.over X) (R := R) idφ p
  have hqNat_iso : IsIso qNat :=
    SheafOfModules.isIso_pushforwardExteriorPowerComparison (S := R.over X) (R := R) idφ p
  let q : (SheafOfModules.exteriorPower (R.over X) p).obj MX ⟶
      ((SheafOfModules.exteriorPower R p).obj M).over X := qNat.app M
  let c : ((SheafOfModules.exteriorPower R p).obj M).over X ⟶
      (SheafOfModules.exteriorPower (R.over X) p).obj MX :=
    (SheafOfModules.pullbackExteriorPowerComparison (S := R) (R := R.over X)
      (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) X) p).app M
  have hq_iso : IsIso q := (NatTrans.isIso_iff_isIso_app qNat).mp hqNat_iso M
  have hqc : q ≫ c = 𝟙 _ := by
    apply TauCeti.SheafOfModules.exteriorPower_hom_ext (R := R.over X) p MX
    intro V m
    rcases V with ⟨V⟩
    let ι : V ⟶ (Over.star X).obj V.left := (Over.forgetAdjStar X).unit.app V
    have htri : ι.left ≫ (Over.forgetAdjStar X).counit.app V.left = 𝟙 V.left :=
      (Over.forgetAdjStar X).left_triangle_components V
    have hq_val := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
      (S := R.over X) (R := R) idφ p M (op V) m
    erw [SheafOfModules.exteriorPowerMk_def (R := R.over X),
      SheafOfModules.exteriorPowerMk_def (R := R)] at hq_val
    have hq_eq : q.val.app (op V)
        ((SheafOfModules.exteriorPowerIso p MX).inv.val.app (op V)
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over X)).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := (R.over X).obj) p).obj
              MX.val)).app (op V)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := (R.over X).obj) MX.val (op V)) m))) =
        (((SheafOfModules.exteriorPower R p).obj M).over X).val.map ι.op
          (((SheafOfModules.overPushforwardOverAdj
            (R := TauCeti.SheafOfModules.ringCatSheaf R) X).unit.app
            ((SheafOfModules.exteriorPower R p).obj M)).val.app (op V.left)
            ((SheafOfModules.exteriorPowerIso p M).inv.val.app (op V.left)
              (((PresheafOfModules.sheafificationAdjunction
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
                ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app
                (op V.left)
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op V.left)) m)))) := by
      refine hq_val.trans ?_
      change _ = (((SheafOfModules.exteriorPower R p).obj M).val.presheaf.map
          ((Over.forgetAdjStar X).counit.app V.left).op ≫
        ((SheafOfModules.exteriorPower R p).obj M).val.presheaf.map ι.left.op) _
      rw [← Functor.map_comp, ← op_comp, htri, op_id]
      simp
      rfl
    have hc_nat := ConcreteCategory.congr_hom (c.val.naturality ι.op)
      (((SheafOfModules.overPushforwardOverAdj
        (R := TauCeti.SheafOfModules.ringCatSheaf R) X).unit.app
        ((SheafOfModules.exteriorPower R p).obj M)).val.app (op V.left)
        ((SheafOfModules.exteriorPowerIso p M).inv.val.app (op V.left)
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) p).obj M.val)).app
            (op V.left)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op V.left)) m))))
    have hc_unit := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
      (S := R) (R := R.over X)
      (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) X)
      p M (op V.left) m
    erw [SheafOfModules.exteriorPowerMk_def (R := R),
      SheafOfModules.exteriorPowerMk_def (R := R.over X)] at hc_unit
    erw [SheafOfModules.exteriorPowerMk_def (R := R.over X)]
    change c.val.app (op V) (q.val.app (op V) _) = _
    rw [hq_eq]
    refine (Eq.trans ?_ (congrArg (((SheafOfModules.exteriorPower (R.over X) p).obj MX).val.map ι.op)
      hc_unit)).trans ?_
    · exact hc_nat
    · refine (exteriorPower_val_map_unit_mk (R := R.over X) p MX ι.op _).trans ?_
      have hm : (fun i => MX.val.map ι.op
          (((SheafOfModules.overPushforwardOverAdj
            (R := TauCeti.SheafOfModules.ringCatSheaf R) X).unit.app M).val.app
            (op V.left) (m i))) = m := by
        funext i
        change (M.val.presheaf.map ((Over.forgetAdjStar X).counit.app V.left).op ≫
          M.val.presheaf.map ι.left.op) (m i) = m i
        rw [← Functor.map_comp, ← op_comp, htri, op_id]
        simp
        rfl
      erw [hm]
      rfl
  have hqc_iso : IsIso (q ≫ c) := by
    rw [hqc]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ q c hq_iso hqc_iso

universe u in
private noncomputable def restrictPullbackFunctor {X Y : TopCat.{u}} (f : X ⟶ Y)
    (U : Opens Y) (W : Opens X) : Over U ⥤ Over W :=
  Over.forget U ⋙ Opens.map f ⋙ Over.star W

private theorem restrictPullbackFunctor_isContinuous {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    (U : Opens Y) (W : Opens X) :
    (restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W) := by
  have _ : (Opens.map f ⋙ Over.star W).IsContinuous
      (Opens.grothendieckTopology Y) ((Opens.grothendieckTopology X).over W) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _
  exact Functor.isContinuous_comp (Over.forget U) (Opens.map f ⋙ Over.star W)
    ((Opens.grothendieckTopology Y).over U) (Opens.grothendieckTopology Y)
    ((Opens.grothendieckTopology X).over W)

universe u in
private theorem restrictPullbackFunctor_final {X Y : TopCat.{u}} (f : X ⟶ Y)
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U) :
    (restrictPullbackFunctor f U W).Final := ⟨fun d => by
  let topU : Over U := Over.mk (𝟙 U)
  let t : StructuredArrow d (restrictPullbackFunctor f U W) :=
    StructuredArrow.mk (Y := topU)
      (Over.homMk (Limits.prod.lift d.hom (homOfLE (d.hom.le.trans hW)))
        (Subsingleton.elim _ _))
  have _ : Nonempty (StructuredArrow d (restrictPullbackFunctor f U W)) := ⟨t⟩
  exact isConnected_of_zigzag fun a b => by
    have ha : a ⟶ t := StructuredArrow.homMk (Over.homMk a.right.hom (Subsingleton.elim _ _))
      (Over.OverMorphism.ext (Subsingleton.elim _ _))
    have hb : b ⟶ t := StructuredArrow.homMk (Over.homMk b.right.hom (Subsingleton.elim _ _))
      (Over.OverMorphism.ext (Subsingleton.elim _ _))
    exact ⟨[t, b], List.IsChain.cons_cons (Or.inl ⟨ha⟩)
      (List.IsChain.cons_cons (Or.inr ⟨hb⟩) (List.isChain_singleton _)), rfl⟩⟩

universe u in
private noncomputable def restrictPullbackRingHom
    {X Y : TopCat.{u}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Opens Y) (W : Opens X)
    [(restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)] :
    TauCeti.SheafOfModules.ringCatSheaf (S.over U) ⟶
      ((restrictPullbackFunctor f U W).sheafPushforwardContinuous RingCat.{u}
        ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)).obj
        (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) :=
  ⟨{ app V := φ.hom.app (op V.unop.left) ≫
        (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op
     naturality V₁ V₂ g := by
       ext x
       have hnat := ConcreteCategory.congr_hom (φ.hom.naturality g.unop.left.op) x
       change (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op
           (φ.hom.app (op V₂.unop.left)
             ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map g.unop.left.op x)) =
         (TauCeti.SheafOfModules.ringCatSheaf R).obj.map
           ((restrictPullbackFunctor f U W).map g.unop).left.op
           ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op
             (φ.hom.app (op V₁.unop.left) x))
       have hnat' : φ.hom.app (op V₂.unop.left)
           ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map g.unop.left.op x) =
           (TauCeti.SheafOfModules.ringCatSheaf R).obj.map ((Opens.map f).map g.unop.left).op
             (φ.hom.app (op V₁.unop.left) x) :=
         (ConcreteCategory.comp_apply _ _ _).symm.trans
           (hnat.trans (ConcreteCategory.comp_apply _ _ _))
       rw [hnat']
       change ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map ((Opens.map f).map g.unop.left).op ≫
         (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op) _ =
         ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op ≫
           (TauCeti.SheafOfModules.ringCatSheaf R).obj.map
             ((restrictPullbackFunctor f U W).map g.unop).left.op) _
       erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]
       rfl }⟩

universe u in
private noncomputable def restrictPullbackFunctorIso
    {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U) :
    Over.star U ⋙ restrictPullbackFunctor f U W ≅ Opens.map f ⋙ Over.star W :=
  NatIso.ofComponents (fun V => eqToIso (by
    have hle1 : ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V).left ≤
        ((Opens.map f ⋙ Over.star W).obj V).left :=
      (Limits.prod.lift Limits.prod.fst
        (Limits.prod.snd ≫ (Opens.map f).map Limits.prod.snd) :
          (W ⨯ (Opens.map f).obj (U ⨯ V)) ⟶ (W ⨯ (Opens.map f).obj V)).le
    have hle2 : ((Opens.map f ⋙ Over.star W).obj V).left ≤
        ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V).left := by
      have hUV : U ⊓ V ≤ (U ⨯ V) :=
        (Limits.prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right) : U ⊓ V ⟶ (U ⨯ V)).le
      have h1 : (W ⨯ (Opens.map f).obj V) ≤ (Opens.map f).obj (U ⨯ V) := fun x hx =>
        hUV ⟨hW ((Limits.prod.fst : (W ⨯ (Opens.map f).obj V) ⟶ W).le hx),
          (Limits.prod.snd : (W ⨯ (Opens.map f).obj V) ⟶ (Opens.map f).obj V).le hx⟩
      exact (Limits.prod.lift Limits.prod.fst (homOfLE h1) :
        (W ⨯ (Opens.map f).obj V) ⟶ (W ⨯ (Opens.map f).obj (U ⨯ V))).le
    have hl : ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V).left =
        ((Opens.map f ⋙ Over.star W).obj V).left :=
      le_antisymm hle1 hle2
    cases hA : (Over.star U ⋙ restrictPullbackFunctor f U W).obj V with | mk lA rA hA' =>
    cases hB : (Opens.map f ⋙ Over.star W).obj V with | mk lB rB hB' =>
    simp only [hA, hB] at hl
    subst hl
    have : rA = rB := Subsingleton.elim _ _
    subst this
    congr 1
    exact Subsingleton.elim _ _))
    (fun _ => Over.OverMorphism.ext (Subsingleton.elim _ _))

universe u in
private noncomputable def restrictPullbackRightIso
    {X Y : TopCat.{u}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    [(restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)] :
    SheafOfModules.pushforward.{u}
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) ⋙
        SheafOfModules.pushforward.{u} φ ≅
      SheafOfModules.pushforward.{u} (restrictPullbackRingHom f φ U W) ⋙
        SheafOfModules.pushforward.{u}
          (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) := by
  let α := restrictPullbackFunctorIso f U W hW
  have hring : ∀ (V : (Opens Y)ᵒᵖ) (r : (TauCeti.SheafOfModules.ringCatSheaf S).obj.obj V),
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map (α.hom.app V.unop).left.op
        ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op (φ.hom.app V r)) =
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op
        (φ.hom.app (op (U ⨯ V.unop))
          ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map
            (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop).op r)) := by
    intro V r
    have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop).op) r
    have hnat' : φ.hom.app (op (U ⨯ V.unop))
        ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map
          (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop).op r) =
        (TauCeti.SheafOfModules.ringCatSheaf R).obj.map
          ((Opens.map f).map (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop)).op
          (φ.hom.app V r) :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans
        (hnat.trans (ConcreteCategory.comp_apply _ _ _))
    rw [hnat']
    change ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op ≫
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map (α.hom.app V.unop).left.op) _ =
      ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map
          ((Opens.map f).map (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop)).op ≫
        (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op) _
    erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]
    rfl
  have hring_inv : ∀ (V : (Opens Y)ᵒᵖ) (r : (TauCeti.SheafOfModules.ringCatSheaf S).obj.obj V),
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map (α.inv.app V.unop).left.op
        ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op
          (φ.hom.app (op (U ⨯ V.unop))
            ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map
              (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop).op r))) =
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map Limits.prod.snd.op (φ.hom.app V r) := by
    intro V r
    erw [← hring V r]
    change ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map (α.hom.app V.unop).left.op ≫
      (TauCeti.SheafOfModules.ringCatSheaf R).obj.map (α.inv.app V.unop).left.op) _ = _
    erw [← Functor.map_comp, ← op_comp]
    have hcomp : (α.inv.app V.unop).left ≫ (α.hom.app V.unop).left = 𝟙 _ :=
      congrArg Over.Hom.left (α.inv_hom_id_app V.unop)
    rw [hcomp, op_id]
    simp
    rfl
  refine NatIso.ofComponents (fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V =>
      { hom := ModuleCat.ofHom
          (X := ((SheafOfModules.pushforward.{u}
              (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) ⋙
              SheafOfModules.pushforward.{u} φ).obj N).val.obj V)
          (Y := ((SheafOfModules.pushforward.{u} (restrictPullbackRingHom f φ U W) ⋙
              SheafOfModules.pushforward.{u}
                (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).obj N).val.obj V)
          { toFun := fun x => N.val.map (α.hom.app V.unop).op x
            map_add' := fun x y => map_add (N.val.map (α.hom.app V.unop).op).hom x y
            map_smul' := fun r x => by
              let x' : N.val.obj (op ((Opens.map f ⋙ Over.star W).obj V.unop)) := x
              let s : ((TauCeti.SheafOfModules.ringCatSheaf R).over W).obj.obj
                  (op ((Opens.map f ⋙ Over.star W).obj V.unop)) :=
                (TauCeti.SheafOfModules.ringCatSheaf R).obj.map
                  (Limits.prod.snd : (W ⨯ (Opens.map f).obj V.unop) ⟶ (Opens.map f).obj V.unop).op
                  (φ.hom.app V r)
              let y' : N.val.obj (op ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V.unop)) :=
                N.val.map (α.hom.app V.unop).op x'
              have hsm : N.val.map (α.hom.app V.unop).op (s • x') =
                  (((TauCeti.SheafOfModules.ringCatSheaf R).over W).obj.map
                    (α.hom.app V.unop).op s) • y' :=
                (N.val.map (α.hom.app V.unop).op).hom.map_smul s x'
              exact hsm.trans (congrArg (· • y') (hring V r)) }
        inv := ModuleCat.ofHom
          (X := ((SheafOfModules.pushforward.{u} (restrictPullbackRingHom f φ U W) ⋙
              SheafOfModules.pushforward.{u}
                (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).obj N).val.obj V)
          (Y := ((SheafOfModules.pushforward.{u}
              (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) ⋙
              SheafOfModules.pushforward.{u} φ).obj N).val.obj V)
          { toFun := fun x => N.val.map (α.inv.app V.unop).op x
            map_add' := fun x y => map_add (N.val.map (α.inv.app V.unop).op).hom x y
            map_smul' := fun r x => by
              let x' : N.val.obj (op ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V.unop)) := x
              let s : ((TauCeti.SheafOfModules.ringCatSheaf R).over W).obj.obj
                  (op ((Over.star U ⋙ restrictPullbackFunctor f U W).obj V.unop)) :=
                (TauCeti.SheafOfModules.ringCatSheaf R).obj.map
                  (Limits.prod.snd :
                    (W ⨯ (Opens.map f).obj (U ⨯ V.unop)) ⟶ (Opens.map f).obj (U ⨯ V.unop)).op
                  (φ.hom.app (op (U ⨯ V.unop))
                    ((TauCeti.SheafOfModules.ringCatSheaf S).obj.map
                      (Limits.prod.snd : (U ⨯ V.unop) ⟶ V.unop).op r))
              let y' : N.val.obj (op ((Opens.map f ⋙ Over.star W).obj V.unop)) :=
                N.val.map (α.inv.app V.unop).op x'
              have hsm : N.val.map (α.inv.app V.unop).op (s • x') =
                  (((TauCeti.SheafOfModules.ringCatSheaf R).over W).obj.map
                    (α.inv.app V.unop).op s) • y' :=
                (N.val.map (α.inv.app V.unop).op).hom.map_smul s x'
              exact hsm.trans (congrArg (· • y') (hring_inv V r)) }
        hom_inv_id := by
          ext x
          change (N.val.presheaf.map (α.hom.app V.unop).op ≫
            N.val.presheaf.map (α.inv.app V.unop).op) x = x
          rw [← Functor.map_comp, ← op_comp, α.inv_hom_id_app, op_id]
          simp
          rfl
        inv_hom_id := by
          ext x
          change (N.val.presheaf.map (α.inv.app V.unop).op ≫
            N.val.presheaf.map (α.hom.app V.unop).op) x = x
          rw [← Functor.map_comp, ← op_comp, α.hom_inv_id_app, op_id]
          simp
          rfl })
      (fun V₁ V₂ g => by
        ext x
        change (N.val.presheaf.map ((Opens.map f ⋙ Over.star W).map g.unop).op ≫
          N.val.presheaf.map (α.hom.app V₂.unop).op) x =
          (N.val.presheaf.map (α.hom.app V₁.unop).op ≫
            N.val.presheaf.map ((Over.star U ⋙ restrictPullbackFunctor f U W).map g.unop).op) x
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
        congr 2)))
    (fun {N₁ N₂} k => by
      ext V x
      have hk := ConcreteCategory.congr_hom (k.val.naturality (α.hom.app V.unop).op) x
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (hk.symm.trans (ConcreteCategory.comp_apply _ _ _)))

private theorem restrictPullbackRightIso_hom_app_val_app
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    [(restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)]
    (N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (R.over W)))
    (V : (Opens Y)ᵒᵖ)
    (x : N.val.obj (op ((Opens.map f ⋙ Over.star W).obj V.unop))) :
    ((restrictPullbackRightIso f φ U W hW).hom.app N).val.app V x =
      N.val.map ((restrictPullbackFunctorIso f U W hW).hom.app V.unop).op x :=
  rfl

private theorem mate_square_coherence
    {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
    {P₁ : C₁ ⥤ C₂} {Q₁ : C₂ ⥤ C₁} {P₂ : C₂ ⥤ C₄} {Q₂ : C₄ ⥤ C₂}
    {P₃ : C₁ ⥤ C₃} {Q₃ : C₃ ⥤ C₁} {P₄ : C₃ ⥤ C₄} {Q₄ : C₄ ⥤ C₃}
    (A : P₁ ⊣ Q₁) (B : P₂ ⊣ Q₂) (C : P₃ ⊣ Q₃) (D : P₄ ⊣ Q₄)
    (d : Q₂ ⋙ Q₁ ⟶ Q₄ ⋙ Q₃)
    {W₁ : C₁ ⥤ C₁} {W₂ : C₂ ⥤ C₂} {W₃ : C₃ ⥤ C₃} {W₄ : C₄ ⥤ C₄}
    (c₁ : TwoSquare W₁ P₁ P₁ W₂) (c₂ : TwoSquare W₂ P₂ P₂ W₄)
    (c₃ : TwoSquare W₁ P₃ P₃ W₃) (c₄ : TwoSquare W₃ P₄ P₄ W₄)
    (q₁ : TwoSquare Q₁ W₂ W₁ Q₁) (q₂ : TwoSquare Q₂ W₄ W₂ Q₂)
    (q₃ : TwoSquare Q₃ W₃ W₁ Q₃) (q₄ : TwoSquare Q₄ W₄ W₃ Q₄)
    (h₁ : mateEquiv A A c₁ = q₁) (h₂ : mateEquiv B B c₂ = q₂)
    (h₃ : mateEquiv C C c₃ = q₃) (h₄ : mateEquiv D D c₄ = q₄)
    (hq : ∀ N, q₁.app (Q₂.obj N) ≫ Q₁.map (q₂.app N) ≫ d.app (W₄.obj N) =
      W₁.map (d.app N) ≫ q₃.app (Q₄.obj N) ≫ Q₃.map (q₄.app N)) (M : C₁) :
    P₄.map (c₃.app M) ≫ c₄.app (P₃.obj M) ≫ W₄.map (((conjugateEquiv (A.comp B) (C.comp D)).symm d).app M) =
      ((conjugateEquiv (A.comp B) (C.comp D)).symm d).app (W₁.obj M) ≫
        P₂.map (c₁.app M) ≫ c₂.app (P₁.obj M) := by
  let e := (conjugateEquiv (A.comp B) (C.comp D)).symm d
  have hsq : (TwoSquare.vComp c₃ c₄).whiskerLeft e = (TwoSquare.vComp c₁ c₂).whiskerRight e := by
    apply (mateEquiv (A.comp B) (C.comp D)).injective
    rw [conjugateEquiv_mateEquiv_vcomp, mateEquiv_conjugateEquiv_vcomp,
      mateEquiv_hcomp, mateEquiv_hcomp, h₁, h₂, h₃, h₄, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext N
    simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    exact (hq N).symm
  simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc] using NatTrans.congr_app hsq M

private theorem restrictPullback_pushforwardExteriorPowerComparison_comm
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    [(restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)]
    (p : ℕ) (N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (R.over W))) :
    (SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := R) φ p).app
        ((SheafOfModules.pushforward
          (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W)).obj N) ≫
      (SheafOfModules.pushforward φ).map
        ((SheafOfModules.pushforwardExteriorPowerComparison (S := R) (R := R.over W)
          (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) p).app N) ≫
      (restrictPullbackRightIso f φ U W hW).hom.app
        ((SheafOfModules.exteriorPower (R.over W) p).obj N) =
    (SheafOfModules.exteriorPower S p).map ((restrictPullbackRightIso f φ U W hW).hom.app N) ≫
      (SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := S.over U)
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) p).app
        ((SheafOfModules.pushforward (restrictPullbackRingHom f φ U W)).obj N) ≫
      (SheafOfModules.pushforward
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).map
        ((SheafOfModules.pushforwardExteriorPowerComparison (S := S.over U) (R := R.over W)
          (restrictPullbackRingHom f φ U W) p).app N) := by
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext (R := S) p
    ((SheafOfModules.pushforward
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) ⋙
      SheafOfModules.pushforward φ).obj N)
  intro V v
  have h1 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := S) (R := R) φ p
    ((SheafOfModules.pushforward
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W)).obj N) V v
  have h2 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := R) (R := R.over W)
    (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) p N
    (op ((Opens.map f).obj V.unop)) v
  have h3 := SheafOfModules.exteriorPower_map_val_app_mk (R := S) p
    ((restrictPullbackRightIso f φ U W hW).hom.app N) V v
  have h4 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := S) (R := S.over U)
    (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) p
    ((SheafOfModules.pushforward (restrictPullbackRingHom f φ U W)).obj N) V
    (fun i => ((restrictPullbackRightIso f φ U W hW).hom.app N).val.app V (v i))
  have h5 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := S.over U) (R := R.over W) (restrictPullbackRingHom f φ U W) p N
    (op ((Over.star U).obj V.unop))
    (fun i => ((restrictPullbackRightIso f φ U W hW).hom.app N).val.app V (v i))
  erw [SheafOfModules.exteriorPowerMk_def (R := S), SheafOfModules.exteriorPowerMk_def (R := R)] at h1
  erw [SheafOfModules.exteriorPowerMk_def (R := R), SheafOfModules.exteriorPowerMk_def (R := R.over W)] at h2
  erw [SheafOfModules.exteriorPowerMk_def (R := S), SheafOfModules.exteriorPowerMk_def (R := S)] at h3
  erw [SheafOfModules.exteriorPowerMk_def (R := S), SheafOfModules.exteriorPowerMk_def (R := S.over U)] at h4
  erw [SheafOfModules.exteriorPowerMk_def (R := S.over U), SheafOfModules.exteriorPowerMk_def (R := R.over W)] at h5
  erw [SheafOfModules.exteriorPowerMk_def (R := S)]
  change ((restrictPullbackRightIso f φ U W hW).hom.app
      ((SheafOfModules.exteriorPower (R.over W) p).obj N)).val.app V
    (((SheafOfModules.pushforward φ).map
      ((SheafOfModules.pushforwardExteriorPowerComparison (S := R) (R := R.over W)
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) p).app N)).val.app V
      (((SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := R) φ p).app _).val.app V _)) =
    ((SheafOfModules.pushforward
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).map
      ((SheafOfModules.pushforwardExteriorPowerComparison (S := S.over U) (R := R.over W)
        (restrictPullbackRingHom f φ U W) p).app N)).val.app V
      (((SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := S.over U)
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) p).app _).val.app V
        (((SheafOfModules.exteriorPower S p).map
          ((restrictPullbackRightIso f φ U W hW).hom.app N)).val.app V _))
  refine (congrArg (fun z => ((restrictPullbackRightIso f φ U W hW).hom.app
      ((SheafOfModules.exteriorPower (R.over W) p).obj N)).val.app V
    (((SheafOfModules.pushforward φ).map
      ((SheafOfModules.pushforwardExteriorPowerComparison (S := R) (R := R.over W)
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) p).app N)).val.app V
      z)) h1).trans ?_
  refine (congrArg (((restrictPullbackRightIso f φ U W hW).hom.app
      ((SheafOfModules.exteriorPower (R.over W) p).obj N)).val.app V) h2).trans ?_
  refine (restrictPullbackRightIso_hom_app_val_app f φ U W hW
      ((SheafOfModules.exteriorPower (R.over W) p).obj N) V _).trans ?_
  refine (exteriorPower_val_map_unit_mk (R := R.over W) p N
      ((restrictPullbackFunctorIso f U W hW).hom.app V.unop).op v).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => ((SheafOfModules.pushforward
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).map
      ((SheafOfModules.pushforwardExteriorPowerComparison (S := S.over U) (R := R.over W)
        (restrictPullbackRingHom f φ U W) p).app N)).val.app V
    (((SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := S.over U)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) p).app
      ((SheafOfModules.pushforward (restrictPullbackRingHom f φ U W)).obj N)).val.app V z)) h3.symm)
  refine Eq.trans ?_ (congrArg (((SheafOfModules.pushforward
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).map
      ((SheafOfModules.pushforwardExteriorPowerComparison (S := S.over U) (R := R.over W)
        (restrictPullbackRingHom f φ U W) p).app N)).val.app V) h4.symm)
  exact h5.symm

private theorem pullback_over_exteriorPower_isIso
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    (L : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf S))
    (m p : ℕ) (s : Fin m → L.val.obj (op U))
    (heL : IsIso ((SheafOfModules.freeHomEquiv (L.over U)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv L U).symm (s i)))) :
    IsIso (((SheafOfModules.pullbackExteriorPowerComparison (S := S) (R := R)
      (SheafOfModules.pullbackPushforwardAdjunction φ) p).app L).over W) := by
  have : (restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W) :=
    restrictPullbackFunctor_isContinuous f U W
  have : (restrictPullbackFunctor f U W).Final := restrictPullbackFunctor_final f U W hW
  let φ_UW := restrictPullbackRingHom f φ U W
  have : (PresheafOfModules.pushforward φ_UW.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward φ_UW).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_UW
  let b := restrictPullbackRightIso f φ U W hW
  let adjA := SheafOfModules.pullbackPushforwardAdjunction φ
  let adjB := SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) W
  let adjC := SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf S) U
  let adjD := SheafOfModules.pullbackPushforwardAdjunction φ_UW
  let adjL := adjA.comp adjB
  let adjR := adjC.comp adjD
  let a_inv := (conjugateEquiv adjL adjR).symm b.hom
  have ha_inv_iso : IsIso a_inv := @conjugateEquiv_symm_iso _ _ _ _ _ _ _ _ adjL adjR b.hom b.isIso_hom
  let LU : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (S.over U)) := L.over U
  let eL_hom : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) (Fin m) ⟶ LU :=
    (SheafOfModules.freeHomEquiv (L.over U)).symm (fun i => (_root_.SheafOfModules.overSectionsEquiv L U).symm (s i))
  let W₁ := SheafOfModules.exteriorPower S p
  let W₂ := SheafOfModules.exteriorPower R p
  let W₃ := SheafOfModules.exteriorPower (S.over U) p
  let W₄ := SheafOfModules.exteriorPower (R.over W) p
  let c₁ : TwoSquare W₁ _ _ W₂ :=
    SheafOfModules.pullbackExteriorPowerComparison (S := S) (R := R) adjA p
  let c₂ : TwoSquare W₂ _ _ W₄ :=
    SheafOfModules.pullbackExteriorPowerComparison (S := R) (R := R.over W) adjB p
  let c₃ : TwoSquare W₁ _ _ W₃ :=
    SheafOfModules.pullbackExteriorPowerComparison (S := S) (R := S.over U) adjC p
  let c₄ : TwoSquare W₃ _ _ W₄ :=
    SheafOfModules.pullbackExteriorPowerComparison (S := S.over U) (R := R.over W) adjD p
  let q₁ : TwoSquare (SheafOfModules.pushforward φ) W₂ W₁ (SheafOfModules.pushforward φ) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := R) φ p
  let q₂ : TwoSquare (SheafOfModules.pushforward (SheafOfModules.pushforwardOver W)) W₄ W₂
      (SheafOfModules.pushforward (SheafOfModules.pushforwardOver W)) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := R) (R := R.over W)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) W) p
  let q₃ : TwoSquare (SheafOfModules.pushforward (SheafOfModules.pushforwardOver U)) W₃ W₁
      (SheafOfModules.pushforward (SheafOfModules.pushforwardOver U)) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := S) (R := S.over U)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U) p
  let q₄ : TwoSquare (SheafOfModules.pushforward φ_UW) W₄ W₃ (SheafOfModules.pushforward φ_UW) :=
    SheafOfModules.pushforwardExteriorPowerComparison (S := S.over U) (R := R.over W) φ_UW p
  have hL_eq : (SheafOfModules.pullback φ_UW).map (c₃.app L) ≫ c₄.app LU ≫
      W₄.map (a_inv.app L) =
      a_inv.app (W₁.obj L) ≫ (c₁.app L).over W ≫ c₂.app ((SheafOfModules.pullback φ).obj L) :=
    mate_square_coherence adjA adjB adjC adjD b.hom c₁ c₂ c₃ c₄ q₁ q₂ q₃ q₄
      (SheafOfModules.mateEquiv_pullbackExteriorPowerComparison (S := S) (R := R) adjA p)
      (SheafOfModules.mateEquiv_pullbackExteriorPowerComparison (S := R) (R := R.over W) adjB p)
      (SheafOfModules.mateEquiv_pullbackExteriorPowerComparison (S := S) (R := S.over U) adjC p)
      (SheafOfModules.mateEquiv_pullbackExteriorPowerComparison (S := S.over U) (R := R.over W) adjD p)
      (fun N => restrictPullback_pushforwardExteriorPowerComparison_comm f φ U W hW p N) L
  have hc₂_iso : IsIso (c₂.app ((SheafOfModules.pullback φ).obj L)) :=
    isIso_pullbackExteriorPowerComparison_over (R := R) W p _
  have hc₃_iso : IsIso (c₃.app L) :=
    isIso_pullbackExteriorPowerComparison_over (R := S) U p L
  have hc₄_free : IsIso (c₄.app (SheafOfModules.free (Fin m))) :=
    isIso_pullbackExteriorPowerComparison_free (S := S.over U) (R := R.over W) φ_UW (Fin m) p
  have hc₄_nat : (SheafOfModules.pullback φ_UW).map (W₃.map eL_hom) ≫ c₄.app LU =
      c₄.app (SheafOfModules.free (Fin m)) ≫ W₄.map ((SheafOfModules.pullback φ_UW).map eL_hom) :=
    c₄.naturality eL_hom
  have heL_iso_pb : IsIso ((SheafOfModules.pullback φ_UW).map eL_hom) :=
    ((SheafOfModules.pullback φ_UW).mapIso (@asIso _ _ _ _ _ heL)).isIso_hom
  have hc₄_iso : IsIso (c₄.app LU) := by
    have hr : IsIso ((SheafOfModules.pullback φ_UW).map (W₃.map eL_hom) ≫ c₄.app LU) := by
      rw [hc₄_nat]
      exact IsIso.comp_isIso' hc₄_free
        ((W₄.mapIso (@asIso _ _ _ _ _ heL_iso_pb)).isIso_hom)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      (((SheafOfModules.pullback φ_UW).mapIso (W₃.mapIso (@asIso _ _ _ _ _ heL))).isIso_hom) hr
  have ha_L : IsIso (a_inv.app L) := (NatTrans.isIso_iff_isIso_app a_inv).mp ha_inv_iso L
  have ha_W1L : IsIso (a_inv.app (W₁.obj L)) :=
    (NatTrans.isIso_iff_isIso_app a_inv).mp ha_inv_iso (W₁.obj L)
  have h_lhs_iso : IsIso ((SheafOfModules.pullback φ_UW).map (c₃.app L) ≫ c₄.app LU ≫
      W₄.map (a_inv.app L)) :=
    IsIso.comp_isIso'
      (((SheafOfModules.pullback φ_UW).mapIso (@asIso _ _ _ _ _ hc₃_iso)).isIso_hom)
      (IsIso.comp_isIso' hc₄_iso ((W₄.mapIso (@asIso _ _ _ _ _ ha_L)).isIso_hom))
  have h_rhs_iso : IsIso (a_inv.app (W₁.obj L) ≫ (c₁.app L).over W ≫
      c₂.app ((SheafOfModules.pullback φ).obj L)) := by
    rw [← hL_eq]
    exact h_lhs_iso
  have h_mid_iso : IsIso ((c₁.app L).over W ≫ c₂.app ((SheafOfModules.pullback φ).obj L)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ (a_inv.app (W₁.obj L)) _ ha_W1L h_rhs_iso
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((c₁.app L).over W) _ hc₂_iso h_mid_iso

private theorem restrictPullback_conjugate_unit
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    [(restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W)]
    [(PresheafOfModules.pushforward (restrictPullbackRingHom f φ U W).hom).IsRightAdjoint]
    [(SheafOfModules.pushforward (restrictPullbackRingHom f φ U W)).IsRightAdjoint]
    (L : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf S))
    (V : Over U) (x : L.val.obj (op U)) :
    let φ_UW := restrictPullbackRingHom f φ U W
    let adjL := (SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) W)
    let adjR := (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf S) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction φ_UW)
    let a_inv := (conjugateEquiv adjL adjR).symm (restrictPullbackRightIso f φ U W hW).hom
    (a_inv.app L).val.app (op ((restrictPullbackFunctor f U W).obj V))
      (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app (L.over U)).val.app (op V)
        (L.val.map V.hom.op x)) =
    ((SheafOfModules.pullback φ).obj L).val.map ((restrictPullbackFunctor f U W).obj V).hom.op
      (((SheafOfModules.pullback φ).obj L).val.map (homOfLE hW).op
        (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) x)) := by
  intro φ_UW adjL adjR a_inv
  let F_UW := restrictPullbackFunctor f U W
  let b := restrictPullbackRightIso f φ U W hW
  have hconj := (unit_conjugateEquiv_symm adjL adjR b.hom L).symm
  have hconj_pt := ConcreteCategory.congr_hom
    (congrArg (fun γ => γ.val.app (op V.left)) hconj) (L.val.map V.hom.op x)
  let jV : V ⟶ (Over.star U).obj V.left := (Over.forgetAdjStar U).unit.app V
  have htri : jV.left ≫ (Over.forgetAdjStar U).counit.app V.left = 𝟙 V.left :=
    (Over.forgetAdjStar U).left_triangle_components V
  have h_step := congrArg ((((SheafOfModules.pullback φ).obj L).over W).val.map (F_UW.map jV).op)
    hconj_pt
  have h_lhs_step :
      (((SheafOfModules.pullback φ).obj L).over W).val.map (F_UW.map jV).op
        ((adjR.unit.app L ≫
          (SheafOfModules.pushforward φ_UW ⋙
            SheafOfModules.pushforward
              (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf S) U)).map
            (a_inv.app L)).val.app (op V.left) (L.val.map V.hom.op x)) =
      (a_inv.app L).val.app (op (F_UW.obj V))
        (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app (L.over U)).val.app (op V)
          (L.val.map V.hom.op x)) := by
    have hn1 := ConcreteCategory.congr_hom ((a_inv.app L).val.naturality (F_UW.map jV).op)
      (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app (L.over U)).val.app
        (op ((Over.star U).obj V.left))
        (L.val.map ((Over.forgetAdjStar U).counit.app V.left).op (L.val.map V.hom.op x)))
    have hn2 := ConcreteCategory.congr_hom
      (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app (L.over U)).val.naturality
        jV.op)
      (L.val.map ((Over.forgetAdjStar U).counit.app V.left).op (L.val.map V.hom.op x))
    have hL_id : L.val.map jV.left.op
        (L.val.map ((Over.forgetAdjStar U).counit.app V.left).op (L.val.map V.hom.op x)) =
        L.val.map V.hom.op x := by
      change (L.val.presheaf.map ((Over.forgetAdjStar U).counit.app V.left).op ≫
        L.val.presheaf.map jV.left.op) (L.val.map V.hom.op x) = _
      rw [← Functor.map_comp, ← op_comp, htri, op_id]
      simp
      rfl
    change (((SheafOfModules.pullback φ).obj L).over W).val.map (F_UW.map jV).op
      ((a_inv.app L).val.app (op (F_UW.obj ((Over.star U).obj V.left)))
        (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app (L.over U)).val.app
          (op ((Over.star U).obj V.left))
          (L.val.map ((Over.forgetAdjStar U).counit.app V.left).op
            (L.val.map V.hom.op x)))) = _
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hn1.symm.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    apply congrArg ((a_inv.app L).val.app (op (F_UW.obj V)))
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans (hn2.symm.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    exact congrArg (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app
      (L.over U)).val.app (op V)) hL_id
  have h_rhs_step :
      (((SheafOfModules.pullback φ).obj L).over W).val.map (F_UW.map jV).op
        ((adjL.unit.app L ≫
          b.hom.app (((SheafOfModules.pullback φ).obj L).over W)).val.app
          (op V.left) (L.val.map V.hom.op x)) =
      ((SheafOfModules.pullback φ).obj L).val.map (F_UW.obj V).hom.op
        (((SheafOfModules.pullback φ).obj L).val.map (homOfLE hW).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) x)) := by
    have hun := ConcreteCategory.congr_hom
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.naturality V.hom.op) x
    have hun' :
        ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op V.left)
          (L.val.map V.hom.op x) =
        ((SheafOfModules.pullback φ).obj L).val.map ((Opens.map f).map V.hom).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) x) :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans
        (hun.trans (ConcreteCategory.comp_apply _ _ _))
    change ((SheafOfModules.pullback φ).obj L).val.map (F_UW.map jV).left.op
      ((b.hom.app (((SheafOfModules.pullback φ).obj L).over W)).val.app (op V.left)
        (((SheafOfModules.pullback φ).obj L).val.map
          ((Over.forgetAdjStar W).counit.app ((Opens.map f).obj V.left)).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op V.left)
            (L.val.map V.hom.op x)))) = _
    refine (congrArg (((SheafOfModules.pullback φ).obj L).val.map (F_UW.map jV).left.op)
      (restrictPullbackRightIso_hom_app_val_app f φ U W hW
        (((SheafOfModules.pullback φ).obj L).over W) (op V.left) _)).trans ?_
    refine (congrArg (fun z => ((SheafOfModules.pullback φ).obj L).val.map (F_UW.map jV).left.op
      (((SheafOfModules.pullback φ).obj L).val.map
        ((restrictPullbackFunctorIso f U W hW).hom.app V.left).left.op
        (((SheafOfModules.pullback φ).obj L).val.map
          ((Over.forgetAdjStar W).counit.app ((Opens.map f).obj V.left)).op z))) hun').trans ?_
    change (((SheafOfModules.pullback φ).obj L).val.presheaf.map ((Opens.map f).map V.hom).op ≫
      ((SheafOfModules.pullback φ).obj L).val.presheaf.map
        ((Over.forgetAdjStar W).counit.app ((Opens.map f).obj V.left)).op ≫
      ((SheafOfModules.pullback φ).obj L).val.presheaf.map
        ((restrictPullbackFunctorIso f U W hW).hom.app V.left).left.op ≫
      ((SheafOfModules.pullback φ).obj L).val.presheaf.map (F_UW.map jV).left.op) _ =
      (((SheafOfModules.pullback φ).obj L).val.presheaf.map (homOfLE hW).op ≫
        ((SheafOfModules.pullback φ).obj L).val.presheaf.map (F_UW.obj V).hom.op) _
    simp only [← Functor.map_comp, ← op_comp]
    congr 2
  exact h_lhs_step.symm.trans (h_step.trans h_rhs_step)

private theorem pullback_over_hom_isIso
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    [(Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)]
    {S : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      ((Opens.map f).sheafPushforwardContinuous RingCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TauCeti.SheafOfModules.ringCatSheaf R))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (U : Opens Y) (W : Opens X) (hW : W ≤ (Opens.map f).obj U)
    (L : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf S))
    (m : ℕ) (s : Fin m → L.val.obj (op U))
    (heL : IsIso ((SheafOfModules.freeHomEquiv (L.over U)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv L U).symm (s i))))
    {M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (ψ : (SheafOfModules.pullback φ).obj L ⟶ M)
    (heM : IsIso ((SheafOfModules.freeHomEquiv (M.over W)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv M W).symm
        (ψ.val.app (op W) (((SheafOfModules.pullback φ).obj L).val.map (homOfLE hW).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) (s i))))))) :
    IsIso (ψ.over W) := by
  have : (restrictPullbackFunctor f U W).IsContinuous
      ((Opens.grothendieckTopology Y).over U) ((Opens.grothendieckTopology X).over W) :=
    restrictPullbackFunctor_isContinuous f U W
  have : (restrictPullbackFunctor f U W).Final := restrictPullbackFunctor_final f U W hW
  let φ_UW := restrictPullbackRingHom f φ U W
  have : (PresheafOfModules.pushforward φ_UW.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward φ_UW).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_UW
  let b := restrictPullbackRightIso f φ U W hW
  let adjL := (SheafOfModules.pullbackPushforwardAdjunction φ).comp
    (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) W)
  let adjR := (SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf S) U).comp
    (SheafOfModules.pullbackPushforwardAdjunction φ_UW)
  let a_inv := (conjugateEquiv adjL adjR).symm b.hom
  have ha_inv_iso : IsIso a_inv := @conjugateEquiv_symm_iso _ _ _ _ _ _ _ _ adjL adjR b.hom b.isIso_hom
  let LU : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (S.over U)) := L.over U
  let eL_hom : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) (Fin m) ⟶ LU :=
    (SheafOfModules.freeHomEquiv (L.over U)).symm (fun i => (_root_.SheafOfModules.overSectionsEquiv L U).symm (s i))
  let t : Fin m → M.val.obj (op W) := fun i =>
    ψ.val.app (op W) (((SheafOfModules.pullback φ).obj L).val.map (homOfLE hW).op
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) (s i)))
  let MW : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) := M.over W
  let eM_hom : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (R.over W)) (Fin m) ⟶ MW :=
    (SheafOfModules.freeHomEquiv (M.over W)).symm (fun i => (_root_.SheafOfModules.overSectionsEquiv M W).symm (t i))
  let F_UW := restrictPullbackFunctor f U W
  have hψ_eq : (SheafOfModules.pullback φ_UW).map eL_hom ≫ a_inv.app L ≫ ψ.over W =
      (SheafOfModules.pullbackObjFreeIso φ_UW (Fin m)).hom ≫ eM_hom := by
    apply ((SheafOfModules.pullbackPushforwardAdjunction φ_UW).homEquiv _ MW).injective
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    refine Limits.Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U))
        (Fin m)) _ _ fun i => ?_
    apply (SheafOfModules.unitHomEquiv _).injective
    ext V
    rcases V with ⟨V⟩
    have h_rhs :
        eM_hom.val.app (op (F_UW.obj V))
          (((SheafOfModules.pullbackObjFreeIso φ_UW (Fin m)).hom).val.app (op (F_UW.obj V))
            (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app
              (SheafOfModules.free (Fin m))).val.app (op V)
              ((SheafOfModules.freeSection
                (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) i).eval (op V)))) =
        M.val.map (F_UW.obj V).hom.op (t i) := by
      refine (congrArg (eM_hom.val.app (op (F_UW.obj V)))
        (pullbackObjFreeIso_hom_val_app_unit_freeSection φ_UW (Fin m) i (op V))).trans ?_
      have hsec := congrArg (fun z : (M.over W).sections => z.eval (op (F_UW.obj V)))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
          (fun j => (_root_.SheafOfModules.overSectionsEquiv M W).symm (t j)) i)
      exact hsec.trans (M.overSectionsEquiv_symm_apply_eval W (t i) (F_UW.obj V))
    have h_eL_sec :
        eL_hom.val.app (op V)
          ((SheafOfModules.freeSection
            (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) i).eval (op V)) =
        L.val.map V.hom.op (s i) := by
      have hsec := congrArg (fun z : (L.over U).sections => z.eval (op V))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
          (fun j => (_root_.SheafOfModules.overSectionsEquiv L U).symm (s j)) i)
      exact hsec.trans (L.overSectionsEquiv_symm_apply_eval U (s i) V)
    have h_nat_unit :
        ((SheafOfModules.pullback φ_UW).map eL_hom).val.app (op (F_UW.obj V))
          (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app
            (SheafOfModules.free (Fin m))).val.app (op V)
            ((SheafOfModules.freeSection
              (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) i).eval (op V))) =
        ((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app LU).val.app (op V)
          (L.val.map V.hom.op (s i)) := by
      have hu := ConcreteCategory.congr_hom
        (congrArg (fun γ => γ.val.app (op V))
          ((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit_naturality eL_hom))
        ((SheafOfModules.freeSection
          (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) i).eval (op V))
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (hu.trans ((ConcreteCategory.comp_apply _ _ _).trans
          (congrArg (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app LU).val.app
            (op V)) h_eL_sec)))
    have h_a_unit := restrictPullback_conjugate_unit f φ U W hW L V (s i)
    have h_lhs :
        (ψ.over W).val.app (op (F_UW.obj V))
          ((a_inv.app L).val.app (op (F_UW.obj V))
            (((SheafOfModules.pullback φ_UW).map eL_hom).val.app (op (F_UW.obj V))
              (((SheafOfModules.pullbackPushforwardAdjunction φ_UW).unit.app
                (SheafOfModules.free (Fin m))).val.app (op V)
                ((SheafOfModules.freeSection
                  (R := TauCeti.SheafOfModules.ringCatSheaf (S.over U)) i).eval (op V))))) =
        M.val.map (F_UW.obj V).hom.op (t i) := by
      rw [h_nat_unit, h_a_unit]
      have hψn := ConcreteCategory.congr_hom (ψ.val.naturality (F_UW.obj V).hom.op)
        (((SheafOfModules.pullback φ).obj L).val.map (homOfLE hW).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L).val.app (op U) (s i)))
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (hψn.trans (ConcreteCategory.comp_apply _ _ _))
    exact h_lhs.trans h_rhs.symm
  have h_rhs_iso : IsIso ((SheafOfModules.pullbackObjFreeIso φ_UW (Fin m)).hom ≫ eM_hom) :=
    IsIso.comp_isIso' inferInstance heM
  have h_lhs_iso : IsIso ((SheafOfModules.pullback φ_UW).map eL_hom ≫ a_inv.app L ≫ ψ.over W) := by
    rw [hψ_eq]
    exact h_rhs_iso
  have h_mid_iso : IsIso (a_inv.app L ≫ ψ.over W) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      (((SheafOfModules.pullback φ_UW).mapIso (@asIso _ _ _ _ _ heL)).isIso_hom) h_lhs_iso
  have ha_L : IsIso (a_inv.app L) := (NatTrans.isIso_iff_isIso_app a_inv).mp ha_inv_iso L
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (a_inv.app L) _ ha_L h_mid_iso

private theorem basis_kaehler_of_algebra_eq {R A : Type*} [CommRing R] [CommRing A]
    {alg1 alg2 : Algebra R A}
    (h : alg1 = alg2) (m : ℕ) (g : Fin m → A)
    (b : letI := alg1; Module.Basis (Fin m) A (KaehlerDifferential R A))
    (hb : letI := alg1; ∀ i, b i = KaehlerDifferential.D R A (g i)) :
    letI := alg2
    ∃ b' : Module.Basis (Fin m) A (KaehlerDifferential R A),
      ∀ i, b' i = KaehlerDifferential.D R A (g i) := by
  subst h
  exact ⟨b, hb⟩

private theorem relativeDifferentials_over_free_isIso
    (Y : Over (Spec ↧ℂ)) (U : Y.left.Opens) (hU : IsAffineOpen U)
    (m : ℕ) (g : Fin m → Γ(Y.left, U))
    (b : letI : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
      Module.Basis (Fin m) Γ(Y.left, U) (KaehlerDifferential ℂ Γ(Y.left, U)))
    (hb : letI : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
      ∀ i, b i = KaehlerDifferential.D ℂ Γ(Y.left, U) (g i)) :
    IsIso ((SheafOfModules.freeHomEquiv ((Scheme.relativeDifferentials ℂ Y.left).over U)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv (Scheme.relativeDifferentials ℂ Y.left) U).symm
        ((Scheme.universalDerivation ℂ Y.left).d (g i)))) := by
  let L := Scheme.relativeDifferentials ℂ Y.left
  let eL_hom : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) (Fin m) ⟶ L.over U :=
    (SheafOfModules.freeHomEquiv (L.over U)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv L U).symm ((Scheme.universalDerivation ℂ Y.left).d (g i)))
  let alg1 : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
  let alg2 : Algebra ℂ Γ(Y.left, U) :=
    ((Y.left.baseRingToStructurePresheaf ℂ).app (op U)).hom.toAlgebra
  have hAlg : alg1 = alg2 :=
    congrArg (fun f : CommRingCat.of ℂ ⟶ Γ(Y.left, U) => f.hom.toAlgebra)
      (Scheme.baseRingToStructurePresheaf_app_eq_appLE ℂ Y.left U).symm
  obtain ⟨b', hb'⟩ := basis_kaehler_of_algebra_eq hAlg m g b hb
  let : Algebra ℂ Γ(Y.left, U) := alg2
  let topU : Over U := Over.mk (𝟙 U)
  let bL := b'.map (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv ℂ Y.left ⟨U, hU⟩)
  have hbL : ∀ i, bL i = (Scheme.universalDerivation ℂ Y.left).d (g i) := by
    intro i
    dsimp only [bL]
    rw [Module.Basis.map_apply, hb']
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D ℂ Y.left ⟨U, hU⟩ (g i)
  let bF := TauCeti.SheafOfModules.freeBasis (R := Y.left.sheaf.over U) (Fin m) (op topU)
  have hbij_top : Function.Bijective (eL_hom.val.app (op topU)) :=
    basisTransportBijective
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } :
        ((Y.left.sheaf.over U).obj.obj (op topU) : Type) ≃+* (Γ(Y.left, U) : Type))
      bF bL (eL_hom.val.app (op topU))
      (fun x y => (eL_hom.val.app (op topU)).hom.map_add x y)
      (fun r x => (eL_hom.val.app (op topU)).hom.map_smul r x)
      (fun i => by
        rw [hbL i, TauCeti.SheafOfModules.freeBasis_apply]
        have hsec := congrArg (fun z : (L.over U).sections => z.eval (op topU))
          (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
            (fun j => (_root_.SheafOfModules.overSectionsEquiv L U).symm ((Scheme.universalDerivation ℂ Y.left).d (g j))) i)
        refine hsec.trans ((L.overSectionsEquiv_symm_apply_eval U
          ((Scheme.universalDerivation ℂ Y.left).d (g i)) topU).trans ?_)
        change L.val.presheaf.map (𝟙 (op U)) ((Scheme.universalDerivation ℂ Y.left).d (g i)) = _
        rw [CategoryTheory.Functor.map_id]
        rfl)
  let E := (Scheme.Modules.overEquiv U).trans (Scheme.Modules.restrictFunctorEquivOfIso hU.isoSpec.symm)
  let M₁ := E.functor.obj (SheafOfModules.free (R := Y.left.ringCatSheaf.over U) (Fin m))
  let M₂ := E.functor.obj (L.over U)
  have hM₁_iso : M₁ ≅ SheafOfModules.free (R := (Spec Γ(Y.left, U)).ringCatSheaf) (Fin m) :=
    (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
      (Scheme.Modules.overEquivFunctorObjFreeIso U (Fin m)) ≪≫
      Scheme.Modules.restrictFreeIso hU.isoSpec.inv (Fin m)
  have : M₁.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(Y.left, U)).ringCatSheaf).prop_of_iso hM₁_iso.symm
      (Scheme.Modules.isQuasicoherent_free (Fin m))
  have : hU.fromSpec.IsOver (Spec ↧ℂ) := TauCeti.AlgebraicGeometry.isOver_fromSpec ℂ Y.left ⟨U, hU⟩
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hM₂_iso : M₂ ≅ tilde (ModuleCat.of Γ(Y.left, U) Ω[Γ(Y.left, U)⁄ℂ]) :=
    (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
        ((Scheme.Modules.overFunctorEquiv U).app L) ≪≫
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app L).symm ≪≫
      TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso ℂ hU.fromSpec ≪≫
      TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso ℂ Γ(Y.left, U)
  have : M₂.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(Y.left, U)).ringCatSheaf).prop_of_iso hM₂_iso.symm
      (inferInstanceAs (tilde (ModuleCat.of Γ(Y.left, U) Ω[Γ(Y.left, U)⁄ℂ])).IsQuasicoherent)
  have hV₀ : (Opens.overEquivalence U).symm.functor.obj (hU.isoSpec.inv ''ᵁ ⊤) = topU := by
    have hl : ((Opens.overEquivalence U).symm.functor.obj (hU.isoSpec.inv ''ᵁ ⊤)).left = U := by
      have h1 : hU.isoSpec.inv ''ᵁ (⊤ : (Spec Γ(Y.left, U)).Opens) = ⊤ := by
        rw [Scheme.Hom.image_top_eq_opensRange]
        ext x
        simp
      rw [h1]
      ext x
      simp [Opens.overEquivalence]
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, trivial⟩⟩
    generalize ((Opens.overEquivalence U).symm.functor.obj (hU.isoSpec.inv ''ᵁ ⊤)) = W₀ at hl ⊢
    cases W₀ with | mk lA rA hA' =>
    change lA = U at hl
    subst hl
    have : rA = Discrete.mk PUnit.unit := Subsingleton.elim _ _
    subst this
    congr 1
  have hbij_V₀ : Function.Bijective
      (eL_hom.val.app (op ((Opens.overEquivalence U).symm.functor.obj (hU.isoSpec.inv ''ᵁ ⊤)))) :=
    hV₀.symm ▸ hbij_top
  have hEf_iso : IsIso (E.functor.map eL_hom) :=
    AlgebraicGeometry.Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top (E.functor.map eL_hom) hbij_V₀
  exact isIso_of_reflects_iso eL_hom E.functor

private theorem exists_local_frame_at_point
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (y : ComplexPoint Y) :
    ∃ (U : Y.left.Opens) (_ : IsAffineOpen U) (g : Fin m → Γ(Y.left, U)),
      (letI : Algebra ℂ Γ(Y.left, U) := overSpecAlgebra Y U
       ∃ b : Module.Basis (Fin m) Γ(Y.left, U) (KaehlerDifferential ℂ Γ(Y.left, U)),
         ∀ i, b i = KaehlerDifferential.D ℂ Γ(Y.left, U) (g i)) ∧
      ∃ (W : Opens (ComplexPoint Y)), y ∈ W ∧
        ∃ hW : (W : Set (ComplexPoint Y)) ⊆ Point.overOpen U,
          ∀ (V : Opens (ComplexPoint Y)) (hVW : (V : Set (ComplexPoint Y)) ⊆ W),
            ∃ B : Module.Basis (Set.powersetCard (Fin m) 1)
                (((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
                  (forget₂ CommRingCat RingCat)).obj
                  (TauCeti.holomorphicStructureSheaf
                    𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj (op V))
                ((holomorphicFormSheaf m 1 (ComplexPoint Y)).val.obj (op V)),
              ∀ (I : Set.powersetCard (Fin m) 1) (i : Fin m),
                (I : Finset (Fin m)) = {i} →
                B I = Classical.choose (analytificationComparisonMap Y m) U (g i) V
                  (hVW.trans hW) := by
  obtain ⟨U, hU, _, g, b, hb, c, hy_c, hc_sub, _, _, hB⟩ := jacobianChartFrame Y m y
  refine ⟨U, hU, g, ⟨b, hb⟩, ⟨c.source, c.open_source⟩, hy_c, hc_sub, fun V hVW => ?_⟩
  obtain ⟨B, _, hB2⟩ := hB V hVW
  have hs_uniq := (Classical.choose_spec (analytificationComparisonMap Y m)).2.1
  exact ⟨B, fun I i hI => hs_uniq U (g i) V (hVW.trans hc_sub) (B I) (hB2 I i hI)⟩

private theorem holomorphicFormSheaf_over_free_isIso
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (U : Y.left.Opens) (g : Fin m → Γ(Y.left, U))
    (W : Opens (ComplexPoint Y))
    (hW : (W : Set (ComplexPoint Y)) ⊆ Point.overOpen U)
    (hB : ∀ (V : Opens (ComplexPoint Y)) (hVW : (V : Set (ComplexPoint Y)) ⊆ W),
      ∃ B : Module.Basis (Set.powersetCard (Fin m) 1)
          (((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
            (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf
              𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))).obj.obj (op V))
          ((holomorphicFormSheaf m 1 (ComplexPoint Y)).val.obj (op V)),
        ∀ (I : Set.powersetCard (Fin m) 1) (i : Fin m),
          (I : Finset (Fin m)) = {i} →
          B I = Classical.choose (analytificationComparisonMap Y m) U (g i) V
            (hVW.trans hW)) :
    IsIso ((SheafOfModules.freeHomEquiv
      ((holomorphicFormSheaf m 1 (ComplexPoint Y)).over W)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv (holomorphicFormSheaf m 1 (ComplexPoint Y)) W).symm
        (Classical.choose (analytificationComparisonMap Y m) U (g i) W hW))) := by
  let R_an := TauCeti.holomorphicStructureSheaf
    (modelWithCornersSelf ℂ (Fin m → ℂ)) (ComplexPoint Y)
  let M := holomorphicFormSheaf m 1 (ComplexPoint Y)
  let hCom := analytificationComparisonMap Y m
  let s := Classical.choose hCom
  let φ₁ := Classical.choose ((Classical.choose_spec hCom).2.2.exists)
  have hφ₁ := Classical.choose_spec ((Classical.choose_spec hCom).2.2.exists)
  let eM_hom : SheafOfModules.free
      (R := (TauCeti.SheafOfModules.ringCatSheaf R_an).over W) (Fin m) ⟶ M.over W :=
    (SheafOfModules.freeHomEquiv (M.over W)).symm
      (fun i => (_root_.SheafOfModules.overSectionsEquiv M W).symm (s U (g i) W hW))
  let e_idx : Fin m ≃ Set.powersetCard (Fin m) 1 :=
    { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      invFun := fun I => (Finset.card_eq_one.mp I.2).choose
      left_inv := fun i => Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm
      right_inv := fun I => Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec.symm }
  have happ : ∀ V' : (Over W)ᵒᵖ, IsIso (eM_hom.val.app V') := by
    intro V'
    rcases V' with ⟨V'⟩
    let V : Opens (ComplexPoint Y) := V'.left
    have hVW : (V : Set (ComplexPoint Y)) ⊆ W := V'.hom.le
    have hVU : (V : Set (ComplexPoint Y)) ⊆ Point.overOpen U := hVW.trans hW
    obtain ⟨B, hB_spec⟩ := hB V hVW
    let B' := B.reindex e_idx.symm
    let bF := TauCeti.SheafOfModules.freeBasis (R := R_an.over W) (Fin m) (op V')
    have hres_s : ∀ i : Fin m, M.val.map V'.hom.op (s U (g i) W hW) = s U (g i) V hVU := by
      intro i
      have h1W := hφ₁ U (g i) W hW 1
      have h1V := hφ₁ U (g i) V hVU 1
      rw [one_smul, one_smul] at h1W h1V
      dsimp only [s]
      rw [← h1W, ← h1V]
      have hnat := ConcreteCategory.congr_hom (φ₁.val.naturality V'.hom.op)
      refine ((ConcreteCategory.comp_apply _ _ _).symm.trans
        ((hnat _).symm.trans (ConcreteCategory.comp_apply _ _ _))).trans ?_
      apply congrArg (φ₁.val.app (op V))
      change ((analytificationOfModule Y m
          (Scheme.relativeDifferentials ℂ Y.left)).val.presheaf.map (homOfLE _).op ≫
        (analytificationOfModule Y m
          (Scheme.relativeDifferentials ℂ Y.left)).val.presheaf.map V'.hom.op) _ = _
      rw [← Functor.map_comp, ← op_comp]
      rfl
    have hB'_eq : ∀ i : Fin m, B' i = s U (g i) V hVU := by
      intro i
      dsimp only [B']
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hB_spec (e_idx i) i rfl
    rw [ConcreteCategory.isIso_iff_bijective]
    exact basisTransportBijective
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } :
        ((R_an.over W).obj.obj (op V') : Type) ≃+*
          (((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
            (forget₂ CommRingCat RingCat)).obj R_an).obj.obj (op V) : Type))
      bF B' (eM_hom.val.app (op V'))
      (fun x y => (eM_hom.val.app (op V')).hom.map_add x y)
      (fun r x => (eM_hom.val.app (op V')).hom.map_smul r x)
      (fun i => by
        rw [hB'_eq i, TauCeti.SheafOfModules.freeBasis_apply]
        have hsec := congrArg (fun z : (M.over W).sections => z.eval (op V'))
          (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
            (fun j => (_root_.SheafOfModules.overSectionsEquiv M W).symm (s U (g j) W hW)) i)
        exact hsec.trans ((M.overSectionsEquiv_symm_apply_eval W (s U (g i) W hW) V').trans
          (hres_s i)))
  let isoVal : (SheafOfModules.forget _).obj
      (SheafOfModules.free (R := (TauCeti.SheafOfModules.ringCatSheaf R_an).over W) (Fin m)) ≅
      (SheafOfModules.forget _).obj (M.over W) :=
    PresheafOfModules.isoMk (fun V' => @asIso _ _ _ _ _ (happ V'))
      (fun _ _ f => eM_hom.val.naturality f)
  have hval_iso : IsIso ((SheafOfModules.forget _).map eM_hom) := isoVal.isIso_hom
  exact isIso_of_reflects_iso eM_hom (SheafOfModules.forget _)

private theorem canonicalSheafAnalytification_isIso
    (Y : Over (Spec ↧ℂ)) (m p : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom]
    [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)] :
    IsIso (canonicalSheafAnalytificationMap Y m p) := by
  let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying,
      AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
  have : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map f)
      (coverPreserving_opens_map f)
  have : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left.toTopCat)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map f)
      (coverPreserving_opens_map f)
  let φ_Y := pointwiseEvaluationRingSheafMorphism Y m f rfl
  have : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
  let R_an := TauCeti.holomorphicStructureSheaf
    (modelWithCornersSelf ℂ (Fin m → ℂ)) (AlgebraicGeometry.ComplexPoint Y)
  let hCom := analytificationComparisonMap Y m
  let φ₁ : analytificationOfModule Y m L ⟶
      holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y) :=
    Classical.choose ((Classical.choose_spec hCom).2.2.exists)
  let e₁ := (SheafOfModules.pullbackExteriorPowerComparison
    (S := Y.left.sheaf) (R := R_an)
    (SheafOfModules.pullbackPushforwardAdjunction φ_Y) p).app L
  let e₂ := (SheafOfModules.exteriorPower R_an p).map φ₁
  let e₃ := (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).2.1
  choose U_pt hU_aff g_pt hb_ex W_pt hy_W hW_sub hB_pt using
    exists_local_frame_at_point Y m
  have hcov : (Opens.grothendieckTopology (ComplexPoint Y)).CoversTop W_pt :=
    (Opens.coversTop_iff (ComplexPoint Y) W_pt).mpr
      (eq_top_iff.mpr fun y _ => Opens.mem_iSup.mpr ⟨y, hy_W y⟩)
  have h_e1 : IsIso e₁ := by
    refine SheafOfModules.isIso_of_coversTop hcov fun y => ?_
    obtain ⟨b, hb⟩ := hb_ex y
    exact pullback_over_exteriorPower_isIso f φ_Y (U_pt y) (W_pt y) (hW_sub y) L m p
      (fun i => (Scheme.universalDerivation ℂ Y.left).d (g_pt y i))
      (relativeDifferentials_over_free_isIso Y (U_pt y) (hU_aff y) m (g_pt y) b hb)
  have h_phi1 : IsIso φ₁ := by
    refine SheafOfModules.isIso_of_coversTop hcov fun y => ?_
    obtain ⟨b, hb⟩ := hb_ex y
    have hφ₁_spec := Classical.choose_spec ((Classical.choose_spec hCom).2.2.exists)
    have hheM := holomorphicFormSheaf_over_free_isIso Y m (U_pt y) (g_pt y) (W_pt y) (hW_sub y)
      (hB_pt y)
    have hmatch : (fun i =>
        (_root_.SheafOfModules.overSectionsEquiv (holomorphicFormSheaf m 1 (ComplexPoint Y)) (W_pt y)).symm
          (φ₁.val.app (op (W_pt y)) (((SheafOfModules.pullback φ_Y).obj L).val.map
            (homOfLE (show W_pt y ≤ (Opens.map f).obj (U_pt y) from hW_sub y)).op
            (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
              (op (U_pt y)) ((Scheme.universalDerivation ℂ Y.left).d (g_pt y i)))))) =
        (fun i =>
          (_root_.SheafOfModules.overSectionsEquiv (holomorphicFormSheaf m 1 (ComplexPoint Y)) (W_pt y)).symm
            (Classical.choose hCom (U_pt y) (g_pt y i) (W_pt y) (hW_sub y))) := by
      funext i
      apply congrArg ((_root_.SheafOfModules.overSectionsEquiv (holomorphicFormSheaf m 1 (ComplexPoint Y)) (W_pt y)).symm)
      have h1 := hφ₁_spec (U_pt y) (g_pt y i) (W_pt y) (hW_sub y) 1
      rw [one_smul, one_smul] at h1
      exact h1
    exact pullback_over_hom_isIso f φ_Y (U_pt y) (W_pt y) (hW_sub y) L m
      (fun i => (Scheme.universalDerivation ℂ Y.left).d (g_pt y i))
      (relativeDifferentials_over_free_isIso Y (U_pt y) (hU_aff y) m (g_pt y) b hb)
      φ₁ (hmatch.symm ▸ hheM)
  have h_e2 : IsIso e₂ := Functor.map_isIso _ φ₁
  have h_e3 : IsIso e₃ := (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).2.2.1
  change IsIso (e₁ ≫ e₂ ≫ e₃)
  exact IsIso.comp_isIso' h_e1 (IsIso.comp_isIso' h_e2 h_e3)

/-- For every smooth separated algebraic variety `Y` over `ℂ` of finite type and
relative dimension `m` whose analytic space is Hausdorff and second countable, and every
`p ≥ 0`, the canonical comparison
`canonicalSheafAnalytificationMap Y m p : (Ω^p_{Y/ℂ})^{an} → Ω^p_{Y^{an},hol}` is an
isomorphism, and it is given on local sections as follows. Let `f : Y^{an} → Y` be the
canonical map. For every Zariski open `V`, regular functions `g₁, …, gₚ` on `V`, analytic
open `W ⊆ f⁻¹(V)` and holomorphic function `a` on `W`, it sends
`a • ((dg₁ ∧ ⋯ ∧ dgₚ) ⊗ 1)|_W` to `a • (d_hol(g₁∘f)|_W ∧ ⋯ ∧ d_hol(gₚ∘f)|_W)`. For `p = 0`
both empty wedges are the unit, so on each analytic open `W` it sends `1 ⊗ a` to `a`.

Here `Y^{an}` is represented by `ComplexPoint Y`, `Ω¹_{Y/ℂ}` is the sheaf of Kähler
differentials with `Ω^p_{Y/ℂ} = ⋀^p_{O_Y} Ω¹_{Y/ℂ}` its `p`-th exterior power (with
`⋀^0 = O_Y`), the analytification `F^{an}` of a sheaf of `O_Y`-modules is
`analytificationOfModule Y m F` (extension of scalars along pointwise evaluation), and
`holomorphicFormSheaf m p` is the sheaf of holomorphic `p`-forms. The form `d_hol(g∘f)|_W`
is the section from `analytificationComparisonMap`, and the wedge of holomorphic 1-forms
is the first component of `holomorphicWedgeMap`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification"]
theorem canonicalSheafAnalytification (Y : Over (Spec ↧ℂ)) (m p : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom]
    [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)] :
    IsIso (canonicalSheafAnalytificationMap Y m p) ∧
    (let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying,
        AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map f
      · exact coverPreserving_opens_map f
    let φ_Y := pointwiseEvaluationRingSheafMorphism Y m f rfl
    letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_Y
    let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
    let P := (SheafOfModules.exteriorPower Y.left.sheaf p).obj L
    ∀ (V : Y.left.Opens) (g : Fin p → Γ(Y.left, V))
      (W : Opens (AlgebraicGeometry.ComplexPoint Y))
      (hW : (W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V)
      (a : ((sheafCompose (Opens.grothendieckTopology (AlgebraicGeometry.ComplexPoint Y))
          (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf (modelWithCornersSelf ℂ (Fin m → ℂ))
            (AlgebraicGeometry.ComplexPoint Y))).obj.obj (op W)),
      (canonicalSheafAnalytificationMap Y m p).val.app (op W)
        (a • (((SheafOfModules.pullback φ_Y).obj P).val.map
          (homOfLE (show (W : Opens (AlgebraicGeometry.ComplexPoint Y)) ≤
            (Opens.map f).obj V from hW)).op
          (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app P).val.app (op V)
            ((SheafOfModules.exteriorPowerIso p L).inv.val.app (op V)
              (((PresheafOfModules.sheafificationAdjunction
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj)).unit.app
                ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.left.sheaf.obj) p).obj
                  L.val)).app (op V)
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := Y.left.sheaf.obj) L.val (op V))
                  (fun i => (Scheme.universalDerivation ℂ Y.left).d (g i)))))))) =
      a • (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).1 W
        (fun i => Classical.choose (analytificationComparisonMap Y m) V (g i) W hW)) := by
  let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying,
      AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
  let _ : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map f
    · exact coverPreserving_opens_map f
  let φ_Y := pointwiseEvaluationRingSheafMorphism Y m f rfl
  let _ : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let _ : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
  let P := (SheafOfModules.exteriorPower Y.left.sheaf p).obj L
  let R_an := TauCeti.holomorphicStructureSheaf
    (modelWithCornersSelf ℂ (Fin m → ℂ)) (AlgebraicGeometry.ComplexPoint Y)
  let hCom := analytificationComparisonMap Y m
  let φ₁ : analytificationOfModule Y m L ⟶
      holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y) :=
    Classical.choose ((Classical.choose_spec hCom).2.2.exists)
  let e₁ := (SheafOfModules.pullbackExteriorPowerComparison
    (S := Y.left.sheaf) (R := R_an)
    (SheafOfModules.pullbackPushforwardAdjunction φ_Y) p).app L
  let e₂ := (SheafOfModules.exteriorPower R_an p).map φ₁
  let e₃ := (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).2.1
  constructor
  · exact canonicalSheafAnalytification_isIso Y m p
  · dsimp only
    intro V g W hW a
    refine (map_smul ((canonicalSheafAnalytificationMap Y m p).val.app (op W)).hom a _).trans ?_
    congr 1
    let ι : W ⟶ (Opens.map f).obj V :=
      homOfLE (show (W : Opens (AlgebraicGeometry.ComplexPoint Y)) ≤
        (Opens.map f).obj V from hW)
    have h_e1_nat := ConcreteCategory.congr_hom (e₁.val.naturality ι.op)
      (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app P).val.app (op V)
        ((SheafOfModules.exteriorPowerIso p L).inv.val.app (op V)
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.left.sheaf.obj) p).obj
              L.val)).app (op V)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := Y.left.sheaf.obj) L.val (op V))
              (fun i => (Scheme.universalDerivation ℂ Y.left).d (g i))))))
    have h_e1_unit := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
      (S := Y.left.sheaf) (R := R_an)
      (SheafOfModules.pullbackPushforwardAdjunction φ_Y) p L (op V)
      (fun i => (Scheme.universalDerivation ℂ Y.left).d (g i))
    erw [SheafOfModules.exteriorPowerMk_def (R := Y.left.sheaf),
      SheafOfModules.exteriorPowerMk_def (R := R_an)] at h_e1_unit
    have h_res_mk :
        (((SheafOfModules.exteriorPower R_an p).obj ((SheafOfModules.pullback φ_Y).obj L)).val.map ι.op)
          ((SheafOfModules.exteriorPowerIso p ((SheafOfModules.pullback φ_Y).obj L)).inv.val.app
            (op ((Opens.map f).obj V))
            (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R_an).obj)).unit.app
              ((PresheafOfModulesOfCommRing.exteriorPower (R := R_an.obj) p).obj
                ((SheafOfModules.pullback φ_Y).obj L).val)).app (op ((Opens.map f).obj V))
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := R_an.obj)
                  ((SheafOfModules.pullback φ_Y).obj L).val (op ((Opens.map f).obj V)))
                (fun i => ((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
                  (op V) ((Scheme.universalDerivation ℂ Y.left).d (g i)))))) =
        (SheafOfModules.exteriorPowerIso p ((SheafOfModules.pullback φ_Y).obj L)).inv.val.app (op W)
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R_an).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := R_an.obj) p).obj
              ((SheafOfModules.pullback φ_Y).obj L).val)).app (op W)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R_an.obj)
                ((SheafOfModules.pullback φ_Y).obj L).val (op W))
              (fun i => ((SheafOfModules.pullback φ_Y).obj L).val.map ι.op
                (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
                  (op V) ((Scheme.universalDerivation ℂ Y.left).d (g i)))))) := by
      exact exteriorPower_val_map_unit_mk (R := R_an) p ((SheafOfModules.pullback φ_Y).obj L) ι.op _
    have h_e1 :
        e₁.val.app (op W)
          (((SheafOfModules.pullback φ_Y).obj P).val.map ι.op
            (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app P).val.app (op V)
              ((SheafOfModules.exteriorPowerIso p L).inv.val.app (op V)
                (((PresheafOfModules.sheafificationAdjunction
                  (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj)).unit.app
                  ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.left.sheaf.obj) p).obj
                    L.val)).app (op V)
                  (ModuleCat.exteriorPower.mk
                    (M := PresheafOfModulesOfCommRing.obj (R := Y.left.sheaf.obj) L.val (op V))
                    (fun i => (Scheme.universalDerivation ℂ Y.left).d (g i))))))) =
        (SheafOfModules.exteriorPowerIso p ((SheafOfModules.pullback φ_Y).obj L)).inv.val.app (op W)
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R_an).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := R_an.obj) p).obj
              ((SheafOfModules.pullback φ_Y).obj L).val)).app (op W)
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R_an.obj)
                ((SheafOfModules.pullback φ_Y).obj L).val (op W))
              (fun i => ((SheafOfModules.pullback φ_Y).obj L).val.map ι.op
                (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
                  (op V) ((Scheme.universalDerivation ℂ Y.left).d (g i)))))) := by
      exact h_e1_nat.trans ((congrArg _ h_e1_unit).trans h_res_mk)
    have h_e2 := SheafOfModules.exteriorPower_map_val_app_mk (R := R_an) p φ₁ (op W)
      (fun i => ((SheafOfModules.pullback φ_Y).obj L).val.map ι.op
        (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
          (op V) ((Scheme.universalDerivation ℂ Y.left).d (g i))))
    erw [SheafOfModules.exteriorPowerMk_def (R := R_an),
      SheafOfModules.exteriorPowerMk_def (R := R_an)] at h_e2
    have h_phi1 :
        (fun i => φ₁.val.app (op W) (((SheafOfModules.pullback φ_Y).obj L).val.map ι.op
          (((SheafOfModules.pullbackPushforwardAdjunction φ_Y).unit.app L).val.app
            (op V) ((Scheme.universalDerivation ℂ Y.left).d (g i))))) =
        (fun i => Classical.choose hCom V (g i) W hW) := by
      funext i
      have hspec := Classical.choose_spec ((Classical.choose_spec hCom).2.2.exists) V (g i) W hW 1
      simpa only [one_smul] using hspec
    have h_e3 := (holomorphicWedgeMap m p (AlgebraicGeometry.ComplexPoint Y)).2.2.2 W
      (fun i => Classical.choose hCom V (g i) W hW)
    change e₃.val.app (op W) (e₂.val.app (op W) (e₁.val.app (op W) _)) = _
    rw [h_e1]
    erw [h_e2]
    rw [h_phi1]
    exact h_e3

end HodgeAtoms
