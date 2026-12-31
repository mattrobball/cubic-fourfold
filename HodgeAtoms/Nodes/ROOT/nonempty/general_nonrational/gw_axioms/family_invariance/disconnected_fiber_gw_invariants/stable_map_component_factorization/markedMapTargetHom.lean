module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_colimit
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_discrete_cocone
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_natural

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension (sliceExtension)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Postcomposition with a complex target morphism acts on genus-zero marked maps over the slice with identity pullback maps on the source curves. -/
theorem markedMapTargetHom
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ))
    (V : SmoothProjectiveComplexVariety) (i : V.over ⟶ Over.mk sY)
    (n : ℕ) :
    let Base := Spec (CommRingCat.of ℂ)
    ∃ postcomp : (markedMapSlicePseudofunctor V.structureMap n).StrongTrans (markedMapSlicePseudofunctor sY n),
    (∀ T : LocallyDiscrete (Over Base)ᵒᵖ,
      let g := T.as.unop.hom
      let incT : pullback V.structureMap g ⟶ pullback sY g :=
        pullback.map V.structureMap g sY g i.left (𝟙 _) (𝟙 Base)
          (by rw [Category.comp_id]; exact i.w.symm)
          (by rw [Category.comp_id, Category.id_comp])
      (postcomp.app T).toFunctor ⋙ 
          Core.inclusion _ ⋙ ObjectProperty.ι _ =
         Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.postcompFunctor incT
            (by
              dsimp only [incT, g]
              rw [pullback.map, pullback.lift_snd, Category.comp_id])) ∧
    (∀ {T T' : LocallyDiscrete (Over Base)ᵒᵖ} (a : T ⟶ T') (x : (markedMapSlicePseudofunctor V.structureMap n).obj T),
      HEq ((postcomp.naturality a).hom.toNatTrans.app x).iso.hom.hom.curve.hom
        (𝟙 (pullback x.of.obj.curve.toBase a.as.unop.left))) := by
  dsimp only
  let target (U : Over (Spec (.of ℂ))) :
      pullback V.structureMap U.hom ⟶ pullback sY U.hom :=
    pullback.map V.structureMap U.hom sY U.hom i.left (𝟙 U.left) (𝟙 (Spec (.of ℂ)))
      (by rw [Category.comp_id]; exact i.w.symm) (by simp)
  have target_snd : ∀ U : Over (Spec (.of ℂ)),
      target U ≫ pullback.snd sY U.hom = pullback.snd V.structureMap U.hom := by
    intro U
    dsimp only [target]
    simp [pullback.map]
  let pullTarget {Y0 : Scheme.{0}} (s : Y0 ⟶ Spec (.of ℂ))
      {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
      pullback (pullback.snd s U.hom) a.left ⟶ pullback s U'.hom :=
    pullback.map (pullback.snd s U.hom) a.left s U'.hom (pullback.fst s U.hom)
      (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
  have pullTarget_snd : ∀ {Y0 : Scheme.{0}} (s : Y0 ⟶ Spec (.of ℂ))
      {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U),
      pullTarget s a ≫ pullback.snd s U'.hom =
        pullback.snd (pullback.snd s U.hom) a.left := by
    intro Y0 s U' U a
    dsimp only [pullTarget]
    simp [pullback.map]
  let baseChangeTarget {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
      pullback (pullback.snd V.structureMap U.hom) a.left ⟶
        pullback (pullback.snd sY U.hom) a.left :=
    pullback.map (pullback.snd V.structureMap U.hom) a.left (pullback.snd sY U.hom) a.left
      (target U) (𝟙 U'.left) (𝟙 U.left)
      (by simpa using (target_snd U).symm) (by simp)
  have target_pullback_square : ∀ {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U),
      baseChangeTarget a ≫ pullTarget sY a =
        pullTarget V.structureMap a ≫ target U' := by
    intro U' U a
    apply Limits.pullback.hom_ext
    · dsimp only [baseChangeTarget, target, pullTarget]
      simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    · dsimp only [baseChangeTarget, pullTarget]
      simp only [pullback.map, Category.assoc, pullback.lift_snd,
        Category.comp_id]
      simp [target_snd]
  let app (U : Over (Spec (.of ℂ))) :
      MarkedMapObject V.structureMap U.hom n ⥤ MarkedMapObject sY U.hom n :=
    Functor.core (ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ PrestableMap.postcompFunctor (n := n) (target U) (target_snd U))
      (fun F => F.property))
  have app_obj_curve : ∀ (U : Over (Spec (.of ℂ)))
      (η : MarkedMapObject V.structureMap U.hom n),
      ((app U).obj η).of.obj.curve = η.of.obj.curve := by
    intro U η
    exact PrestableMap.postcompFunctor_obj_curve (target U) (target_snd U) η.of.obj
  have app_map_curve_heq : ∀ (U : Over (Spec (.of ℂ)))
      {X X' : MarkedMapObject V.structureMap U.hom n} (φ : X ⟶ X'),
      HEq ((app U).map φ).iso.hom.hom.curve.hom φ.iso.hom.hom.curve.hom := by
    intro U X X' φ
    exact HEq.rfl
  have obj_eq : ∀ {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
      (F : PrestableMap (pullback.snd V.structureMap U.hom) n),
      (((F.pullback a.left).postcomp (pullTarget V.structureMap a)
            (pullTarget_snd V.structureMap a)).postcomp
          (target U') (target_snd U')) =
        (((F.postcomp (target U) (target_snd U)).pullback a.left).postcomp
          (pullTarget sY a) (pullTarget_snd sY a)) := by
    intro U' U a F
    rw [PrestableMap.mk.injEq]
    refine ⟨rfl, ?_⟩
    have hmap : ((F.postcomp (target U) (target_snd U)).pullback a.left).map =
        (F.pullback a.left).map ≫ baseChangeTarget a := by
      dsimp only [baseChangeTarget, target, PrestableMap.pullback, PrestableMap.postcomp,
        PointedPrestableFamily.pullback]
      ext <;> simp [pullback.map]
    have h1 : (((F.pullback a.left).map ≫ pullTarget V.structureMap a) ≫
        target U') =
        (F.pullback a.left).map ≫
          (pullTarget V.structureMap a ≫ target U') :=
      Category.assoc _ _ _
    have h2 : (F.pullback a.left).map ≫
          (pullTarget V.structureMap a ≫ target U') =
        (F.pullback a.left).map ≫
          (baseChangeTarget a ≫ pullTarget sY a) :=
      congrArg (fun x => (F.pullback a.left).map ≫ x) (target_pullback_square a).symm
    have h3 : (F.pullback a.left).map ≫
          (baseChangeTarget a ≫ pullTarget sY a) =
        ((F.pullback a.left).map ≫ baseChangeTarget a) ≫
          pullTarget sY a :=
      (Category.assoc _ _ _).symm
    have h4 : (((F.pullback a.left).map ≫ baseChangeTarget a) ≫
          pullTarget sY a) =
        (((F.postcomp (target U) (target_snd U)).pullback a.left).map) ≫
          pullTarget sY a := by
      rw [hmap]
      rfl
    exact (heq_of_eq h1).trans ((heq_of_eq h2).trans ((heq_of_eq h3).trans (heq_of_eq h4)))
  let natObj {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
      (η : (markedMapSlicePseudofunctor V.structureMap n).obj A) :
      ((markedMapPull V.structureMap n f.as.unop ⋙ app B.as.unop).obj η) ≅
        ((app A.as.unop ⋙ markedMapPull sY n f.as.unop).obj η) := by
    let F0 : PrestableMap (pullback.snd V.structureMap A.as.unop.hom) n := η.of.obj
    have hmap : (((F0.pullback f.as.unop.left).postcomp
          (pullTarget V.structureMap f.as.unop)
          (pullTarget_snd V.structureMap f.as.unop)).postcomp
          (target B.as.unop) (target_snd B.as.unop)).map =
        (((F0.postcomp (target A.as.unop) (target_snd A.as.unop)).pullback f.as.unop.left).postcomp
          (pullTarget sY f.as.unop)
          (pullTarget_snd sY f.as.unop)).map :=
      eq_of_heq (PrestableMap.mk.inj (obj_eq f.as.unop F0)).2
    refine Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (PointedPrestableFamily.isoMk (Iso.refl _) (Category.id_comp _)
        (fun _ => Category.comp_id _)) ?_))
    erw [PointedPrestableFamily.isoMk_hom_hom, Category.id_comp]
    exact hmap.symm
  have natObj_hom_curve_heq : ∀ {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
      (η : (markedMapSlicePseudofunctor V.structureMap n).obj A),
      HEq (natObj f η).hom.iso.hom.hom.curve.hom
        (𝟙 (η.of.obj.curve.pullback f.as.unop.left).total) := by
    intro A B f η
    dsimp only [natObj]
    simp only [Core.isoMk_hom_iso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      PrestableMap.isoMk_hom_curve]
    erw [PointedPrestableFamily.isoMk_hom_hom]
    rfl
  have hpull : ∀ {C₁ C₂ C₁' C₂' T S : Scheme.{0}}
      (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S) (p₁' : C₁' ⟶ S) (p₂' : C₂' ⟶ S)
      (a : T ⟶ S) (u : C₁ ⟶ C₂) (u' : C₁' ⟶ C₂')
      (w : u ≫ p₂ = p₁) (w' : u' ≫ p₂' = p₁')
      (h1 : C₁ = C₁') (h2 : C₂ = C₂')
      (hp1 : HEq p₁ p₁') (hp2 : HEq p₂ p₂') (hu : HEq u u'),
      HEq
        (Limits.pullback.map p₁ a p₂ a u (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w]) (by simp))
        (Limits.pullback.map p₁' a p₂' a u' (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w']) (by simp)) := by
    intro C₁ C₂ C₁' C₂' T S p₁ p₂ p₁' p₂' a u u' w w' h1 h2 hp1 hp2 hu
    subst h1
    subst h2
    cases hp1
    cases hp2
    cases hu
    exact HEq.rfl
  have toBase_heq : ∀ {S : Scheme.{0}} {m : ℕ} {P Q : PointedPrestableFamily S m},
      P = Q → HEq P.toBase Q.toBase := by
    intro S m P Q h
    cases h
    exact HEq.rfl
  have hcurve_pull : ∀ {Y0 : Scheme.{0}} (s : Y0 ⟶ Spec (.of ℂ))
      {T T' : Over (Spec (.of ℂ))} (a : T ⟶ T') (η : MarkedMapObject s T'.hom n),
      ((markedMapPull s n a).obj η).of.obj.curve =
        η.of.obj.curve.pullback a.left := by
    intro Y0 s T T' a η
    exact (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
        (markedMapPull_obj_of_obj s n a η)).trans (by
      rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
        TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve])
  have hFcurve : ∀ {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
      (η : MarkedMapObject V.structureMap A.as.unop.hom n),
      (((markedMapPull V.structureMap n f.as.unop ⋙ app B.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback f.as.unop.left := by
    intro A B f η
    rw [Functor.comp_obj]
    exact (app_obj_curve B.as.unop ((markedMapPull V.structureMap n f.as.unop).obj η)).trans
      (hcurve_pull V.structureMap f.as.unop η)
  have hGcurve : ∀ {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
      (η : MarkedMapObject V.structureMap A.as.unop.hom n),
      (((app A.as.unop ⋙ markedMapPull sY n f.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback f.as.unop.left := by
    intro A B f η
    rw [Functor.comp_obj]
    exact (hcurve_pull sY f.as.unop ((app A.as.unop).obj η)).trans
      (congrArg (fun C => C.pullback f.as.unop.left) (app_obj_curve A.as.unop η))
  have natObj_naturality : ∀ {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
      {η₁ η₂ : (markedMapSlicePseudofunctor V.structureMap n).obj A} (φ : η₁ ⟶ η₂),
      ((markedMapPull V.structureMap n f.as.unop ⋙ app B.as.unop).map φ) ≫
        (natObj f η₂).hom =
      (natObj f η₁).hom ≫
        ((app A.as.unop ⋙ markedMapPull sY n f.as.unop).map φ) := by
    intro A B f η₁ η₂ φ
    have hL : HEq
        (((markedMapPull V.structureMap n f.as.unop ⋙ app B.as.unop).map φ).iso.hom.hom.curve.hom)
        (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
          η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
          (by simp)) :=
      (app_map_curve_heq B.as.unop ((markedMapPull V.structureMap n f.as.unop).map φ)).trans
        (heq_of_eq (markedMapPull_map_curve_hom V.structureMap n f.as.unop φ))
    have hR2 := markedMapPull_map_curve_hom sY n f.as.unop ((app A.as.unop).map φ)
    have hAppA := app_map_curve_heq A.as.unop φ
    have hRcurve₁ := app_obj_curve A.as.unop η₁
    have hRcurve₂ := app_obj_curve A.as.unop η₂
    have hRTotal₁ : HEq
        (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
          η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
          (by simp))
        (Limits.pullback.map
          ((app A.as.unop).obj η₁).of.obj.curve.toBase f.as.unop.left
          ((app A.as.unop).obj η₂).of.obj.curve.toBase f.as.unop.left
          ((app A.as.unop).map φ).iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id,
            ((app A.as.unop).map φ).iso.hom.hom.curve.hom_comp_toBase])
          (by simp)) :=
      hpull η₁.of.obj.curve.toBase η₂.of.obj.curve.toBase
        ((app A.as.unop).obj η₁).of.obj.curve.toBase
        ((app A.as.unop).obj η₂).of.obj.curve.toBase
        f.as.unop.left φ.iso.hom.hom.curve.hom
        ((app A.as.unop).map φ).iso.hom.hom.curve.hom
        (by rw [φ.iso.hom.hom.curve.hom_comp_toBase])
        (by rw [((app A.as.unop).map φ).iso.hom.hom.curve.hom_comp_toBase])
        (congrArg PointedPrestableFamily.total hRcurve₁).symm
        (congrArg PointedPrestableFamily.total hRcurve₂).symm
        (toBase_heq hRcurve₁.symm)
        (toBase_heq hRcurve₂.symm)
        hAppA.symm
    have hR : HEq
        (((app A.as.unop ⋙ markedMapPull sY n f.as.unop).map φ).iso.hom.hom.curve.hom)
        (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
          η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
          (by simp)) :=
      (HEq.rfl : HEq
        (((app A.as.unop ⋙ markedMapPull sY n f.as.unop).map φ).iso.hom.hom.curve.hom)
        (((markedMapPull sY n f.as.unop).map ((app A.as.unop).map φ)).iso.hom.hom.curve.hom)).trans
        ((heq_of_eq hR2).trans hRTotal₁.symm)
    have hfk := hL.trans hR.symm
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom]
    exact comp_eq_of_heq_id_square
      (((markedMapPull V.structureMap n f.as.unop ⋙ app B.as.unop).map φ).iso.hom.hom.curve.hom)
      ((natObj f η₂).hom.iso.hom.hom.curve.hom)
      ((natObj f η₁).hom.iso.hom.hom.curve.hom)
      (((app A.as.unop ⋙ markedMapPull sY n f.as.unop).map φ).iso.hom.hom.curve.hom)
      (congrArg PointedPrestableFamily.total (hFcurve f η₂))
      (congrArg PointedPrestableFamily.total (hGcurve f η₂))
      (congrArg PointedPrestableFamily.total (hFcurve f η₁))
      (congrArg PointedPrestableFamily.total (hGcurve f η₁))
      (natObj_hom_curve_heq f η₂)
      (natObj_hom_curve_heq f η₁)
      hfk
  let postcomp :
      (markedMapSlicePseudofunctor V.structureMap n).StrongTrans
        (markedMapSlicePseudofunctor sY n) :=
    { app := fun U => (app U.as.unop).toCatHom
      naturality := fun {A B} f =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun η => natObj f η)
          (fun φ => natObj_naturality f φ))
      naturality_naturality := fun {A B} f g η => by
        obtain rfl := LocallyDiscrete.eq_of_hom η
        have hη : η = 𝟙 f := Subsingleton.elim _ _
        subst hη
        simp only [PrelaxFunctor.map₂_id]
        exact CategoryTheory.Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
      naturality_id := fun U => by
        have markedMapPullId_curve : ∀ {Y0 S : Scheme.{0}} (s : Y0 ⟶ S) (m : ℕ)
            (T : Over S) (X : MarkedMapObject s T.hom m),
            ((markedMapPullId s m T).hom.app X).iso.hom.hom.curve.hom =
              Limits.pullback.fst X.of.obj.curve.toBase (𝟙 T.left) := by
          intro Y0 S s m T X
          simp only [markedMapPullId]
          erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
            TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve]
          simp
          rfl
        have pullback_fst_heq : ∀ {C₁ C₂ S : Scheme.{0}} (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S)
            (hC : C₁ = C₂) (hp : HEq p₁ p₂),
            HEq (Limits.pullback.fst p₁ (𝟙 S)) (Limits.pullback.fst p₂ (𝟙 S)) := by
          intro C₁ C₂ S p₁ p₂ hC hp
          subst hC
          cases hp
          exact HEq.rfl
        have id_comp_heq_eq : ∀ {D : Type 1} [Category.{0, 1} D] {A B C T : D}
            (h : A ⟶ B) (f : B ⟶ C) (k : A ⟶ C)
            (hAT : A = T) (hBT : B = T) (hh : HEq h (𝟙 T)) (hfk : HEq f k),
            h ≫ f = k := by
          intro D _ A B C T h f k hAT hBT hh hfk
          subst hAT
          subst hBT
          have hh' := eq_of_heq hh
          have hfk' := eq_of_heq hfk
          rw [hh', hfk']
          exact Category.id_comp _
        apply Cat.Hom₂.ext
        ext x
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply PrestableMap.hom_ext
        apply PointedPrestableFamily.hom_ext
        have hf_eq :
            (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app
                ((app U.as.unop).obj x)).iso.hom.hom.curve.hom =
              Limits.pullback.fst
                ((app U.as.unop).obj x).of.obj.curve.toBase (𝟙 U.as.unop.left) := by
          have hmap := markedMapSlicePseudofunctor_mapId_app sY n U ((app U.as.unop).obj x)
          exact (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom) hmap).trans
            (markedMapPullId_curve sY n U.as.unop ((app U.as.unop).obj x))
        have hk_heq :
            HEq (((app U.as.unop).map
                (((markedMapSlicePseudofunctor V.structureMap n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom)
              (Limits.pullback.fst x.of.obj.curve.toBase (𝟙 U.as.unop.left)) := by
          refine (app_map_curve_heq U.as.unop
            (((markedMapSlicePseudofunctor V.structureMap n).mapId U).hom.toNatTrans.app x)).trans ?_
          have hmap := markedMapSlicePseudofunctor_mapId_app V.structureMap n U x
          have hcurve := (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom) hmap).trans
            (markedMapPullId_curve V.structureMap n U.as.unop x)
          exact heq_of_eq hcurve
        have hfk_heq :
            HEq (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app
                ((app U.as.unop).obj x)).iso.hom.hom.curve.hom
              (((app U.as.unop).map
                (((markedMapSlicePseudofunctor V.structureMap n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom) := by
          refine (heq_of_eq hf_eq).trans ?_
          have hcurveApp := app_obj_curve U.as.unop x
          have hfst := pullback_fst_heq
            ((app U.as.unop).obj x).of.obj.curve.toBase
            x.of.obj.curve.toBase
            (congrArg PointedPrestableFamily.total hcurveApp)
            (toBase_heq hcurveApp)
          exact hfst.trans hk_heq.symm
        exact id_comp_heq_eq
          (natObj (𝟙 U) x).hom.iso.hom.hom.curve.hom
          (((markedMapSlicePseudofunctor sY n).mapId U).hom.toNatTrans.app
            ((app U.as.unop).obj x)).iso.hom.hom.curve.hom
          (((app U.as.unop).map
            (((markedMapSlicePseudofunctor V.structureMap n).mapId U).hom.toNatTrans.app x)).iso.hom.hom.curve.hom)
          (congrArg PointedPrestableFamily.total (hFcurve (𝟙 U) x))
          (congrArg PointedPrestableFamily.total (hGcurve (𝟙 U) x))
          (natObj_hom_curve_heq (𝟙 U) x)
          hfk_heq
      naturality_comp := fun {A B C} f g => by
        have hinv_gen : ∀ {X X' Z Y W : Scheme.{0}} (q : X ⟶ Z) (q' : X' ⟶ Z)
            (a : Y ⟶ Z) (b : W ⟶ Y), X = X' →
            HEq q q' → HEq (Limits.pullbackLeftPullbackSndIso q a b).inv
              (Limits.pullbackLeftPullbackSndIso q' a b).inv := by
          intro X X' Z Y W q q' a b hX hq
          subst hX
          cases hq
          exact HEq.rfl
        have comp_id_heq : ∀ {D : Type 1} [Category.{0, 1} D] {A' B' C' T₁ T₂ : D}
            (u : A' ⟶ B') (v : B' ⟶ C')
            (hA : A' = T₁) (hB₁ : B' = T₁) (hB₂ : B' = T₂) (hC : C' = T₂)
            (hu : HEq u (𝟙 T₁)) (hv : HEq v (𝟙 T₂)),
            HEq (u ≫ v) (𝟙 T₁) := by
          intro D _ A' B' C' T₁ T₂ u v hA hB₁ hB₂ hC hu hv
          subst hA
          subst hB₁
          subst hB₂
          subst hC
          have hu' := eq_of_heq hu
          have hv' := eq_of_heq hv
          rw [hu', hv', Category.id_comp]
        have comp_eq_of_id_heq_square : ∀ {D : Type 1} [Category.{0, 1} D]
            {A₀ B₀ C₀ D₀ Tf Tk : D}
            (f₀ : A₀ ⟶ B₀) (g₀ : B₀ ⟶ C₀) (h₀ : A₀ ⟶ D₀) (k₀ : D₀ ⟶ C₀)
            (eAf : A₀ = Tf) (eBf : B₀ = Tf)
            (eDk : D₀ = Tk) (eCk : C₀ = Tk)
            (hf : HEq f₀ (𝟙 Tf)) (hk : HEq k₀ (𝟙 Tk)) (hg : HEq g₀ h₀),
            f₀ ≫ g₀ = h₀ ≫ k₀ := by
          intro D _ A₀ B₀ C₀ D₀ Tf Tk f₀ g₀ h₀ k₀ eAf eBf eDk eCk hf hk hg
          subst eAf
          subst eBf
          subst eDk
          subst eCk
          have hf' := eq_of_heq hf
          have hk' := eq_of_heq hk
          have hg' := eq_of_heq hg
          rw [hf', hk', hg']
          simp
        apply Cat.Hom₂.ext
        ext x
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply PrestableMap.hom_ext
        apply PointedPrestableFamily.hom_ext
        let xA : MarkedMapObject sY A.as.unop.hom n := (app A.as.unop).obj x
        let y : MarkedMapObject V.structureMap B.as.unop.hom n :=
          (markedMapPull V.structureMap n f.as.unop).obj x
        let yA : MarkedMapObject sY B.as.unop.hom n := (app B.as.unop).obj y
        let xA_pull : MarkedMapObject sY B.as.unop.hom n :=
          (markedMapPull sY n f.as.unop).obj xA
        let NatF := natObj f x
        let NatG := natObj g y
        let Ctf : PointedPrestableFamily B.as.unop.left n :=
          x.of.obj.curve.pullback f.as.unop.left
        have hxA_curve : xA.of.obj.curve = x.of.obj.curve := app_obj_curve A.as.unop x
        have hcy : y.of.obj.curve = Ctf := hcurve_pull V.structureMap f.as.unop x
        have hxA_pull_curve : xA_pull.of.obj.curve = Ctf :=
          (hcurve_pull sY f.as.unop xA).trans
            (congrArg (fun C => C.pullback f.as.unop.left) hxA_curve)
        have hyA_curve : yA.of.obj.curve = Ctf :=
          (app_obj_curve B.as.unop y).trans hcy
        have hmapG := MarkedMapPrestack.pull_map_curve g.as.unop NatF.hom
        have hmain := hpull
          yA.of.obj.curve.toBase xA_pull.of.obj.curve.toBase
          Ctf.toBase Ctf.toBase g.as.unop.left
          NatF.hom.iso.hom.hom.curve.hom (𝟙 Ctf.total)
          NatF.hom.iso.hom.hom.curve.hom_comp_toBase
          (by simp)
          (congrArg PointedPrestableFamily.total hyA_curve)
          (congrArg PointedPrestableFamily.total hxA_pull_curve)
          (toBase_heq hyA_curve)
          (toBase_heq hxA_pull_curve)
          (natObj_hom_curve_heq f x)
        have hmap_id :
            Limits.pullback.map Ctf.toBase g.as.unop.left Ctf.toBase g.as.unop.left
              (𝟙 Ctf.total) (𝟙 C.as.unop.left) (𝟙 B.as.unop.left)
              (by simp) (by simp) = 𝟙 (Limits.pullback Ctf.toBase g.as.unop.left) := by
          simp
        have hv : HEq
            ((markedMapPull sY n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom
            (𝟙 (y.of.obj.curve.pullback g.as.unop.left).total) :=
          (heq_of_eq hmapG).trans (hmain.trans (heq_of_eq hmap_id))
        have hNatG_source :
            (((app C.as.unop).obj
              ((markedMapPull V.structureMap n g.as.unop).obj y)).of.obj.curve) =
              y.of.obj.curve.pullback g.as.unop.left :=
          (app_obj_curve C.as.unop ((markedMapPull V.structureMap n g.as.unop).obj y)).trans
            (hcurve_pull V.structureMap g.as.unop y)
        have hNatG_target :
            (((markedMapPull sY n g.as.unop).obj yA).of.obj.curve) =
              y.of.obj.curve.pullback g.as.unop.left := by
          refine (hcurve_pull sY g.as.unop yA).trans ?_
          refine (congrArg (fun C => C.pullback g.as.unop.left) hyA_curve).trans ?_
          exact (congrArg (fun C => C.pullback g.as.unop.left) hcy).symm
        have hMapG_target :
            (((markedMapPull sY n g.as.unop).obj xA_pull).of.obj.curve) =
              y.of.obj.curve.pullback g.as.unop.left := by
          refine (hcurve_pull sY g.as.unop xA_pull).trans ?_
          refine (congrArg (fun C => C.pullback g.as.unop.left) hxA_pull_curve).trans ?_
          exact (congrArg (fun C => C.pullback g.as.unop.left) hcy).symm
        have hk_heq : HEq
            (NatG.hom.iso.hom.hom.curve.hom ≫
              ((markedMapPull sY n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom)
            (𝟙 (y.of.obj.curve.pullback g.as.unop.left).total) :=
          comp_id_heq
            NatG.hom.iso.hom.hom.curve.hom
            ((markedMapPull sY n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom
            (congrArg PointedPrestableFamily.total hNatG_source)
            (congrArg PointedPrestableFamily.total hNatG_target)
            (congrArg PointedPrestableFamily.total hNatG_target)
            (congrArg PointedPrestableFamily.total hMapG_target)
            (natObj_hom_curve_heq g y)
            hv
        let xF := ((markedMapSlicePseudofunctor V.structureMap n).mapComp f g).hom.toNatTrans.app x
        let xG := ((markedMapSlicePseudofunctor sY n).mapComp f g).hom.toNatTrans.app xA
        have hcompF_curve : xF.iso.hom.hom.curve.hom =
            (Limits.pullbackLeftPullbackSndIso
              x.of.obj.curve.toBase f.as.unop.left g.as.unop.left).inv :=
          (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom)
            (markedMapSlicePseudofunctor_mapComp_hom_app V.structureMap n f g x)).trans
            (MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop x)
        have hcompG_curve : xG.iso.hom.hom.curve.hom =
            (Limits.pullbackLeftPullbackSndIso
              xA.of.obj.curve.toBase f.as.unop.left g.as.unop.left).inv :=
          (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom)
            (markedMapSlicePseudofunctor_mapComp_hom_app sY n f g xA)).trans
            (MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop xA)
        have hAppCompF_heq := app_map_curve_heq C.as.unop xF
        have hinv_heq := hinv_gen
          xA.of.obj.curve.toBase x.of.obj.curve.toBase
          f.as.unop.left g.as.unop.left
          (congrArg PointedPrestableFamily.total hxA_curve)
          (toBase_heq hxA_curve)
        have hg_heq : HEq xG.iso.hom.hom.curve.hom
            (((app C.as.unop).map xF).iso.hom.hom.curve.hom) :=
          (heq_of_eq hcompG_curve).trans
            (hinv_heq.trans ((heq_of_eq hcompF_curve).symm.trans hAppCompF_heq.symm))
        exact comp_eq_of_id_heq_square
          (natObj (f ≫ g) x).hom.iso.hom.hom.curve.hom
          xG.iso.hom.hom.curve.hom
          (((app C.as.unop).map xF).iso.hom.hom.curve.hom)
          (NatG.hom.iso.hom.hom.curve.hom ≫
            ((markedMapPull sY n g.as.unop).map NatF.hom).iso.hom.hom.curve.hom)
          (congrArg PointedPrestableFamily.total (hFcurve (f ≫ g) x))
          (congrArg PointedPrestableFamily.total (hGcurve (f ≫ g) x))
          (congrArg PointedPrestableFamily.total hNatG_source)
          (congrArg PointedPrestableFamily.total hMapG_target)
          (natObj_hom_curve_heq (f ≫ g) x)
          hk_heq hg_heq }
  refine ⟨postcomp, ?_, ?_⟩
  · intro T
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  · intro T T' a x
    exact natObj_hom_curve_heq a x

end HodgeAtoms
