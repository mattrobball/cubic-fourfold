module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice_comp_curve
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma fullsub_map_map_hom {B : Type*} [Bicategory B] {F : Pseudofunctor B Cat}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] {X Y : B} (f : X ⟶ Y)
    {η₁ η₂ : P.fullsubcategory.obj X} (φ : η₁ ⟶ η₂) :
    ((P.fullsubcategory.map f).toFunctor.map φ).hom = (F.map f).toFunctor.map φ.hom := rfl

private lemma fullsub_mapId_app_hom {B : Type*} [Bicategory B] {F : Pseudofunctor B Cat}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] (X : B) (η : P.fullsubcategory.obj X) :
    ((P.fullsubcategory.mapId X).hom.toNatTrans.app η).hom =
      (F.mapId X).hom.toNatTrans.app η.obj := rfl

private lemma markedMapPull_map_curve_hom
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    {A B' : Over B} (a : B' ⟶ A) {X X' : MarkedMapObject sY A.hom m} (ψ : X ⟶ X') :
    ((markedMapPull sY m a).map ψ).iso.hom.hom.curve.hom =
      Limits.pullback.map X.of.obj.curve.toBase a.left X'.of.obj.curve.toBase a.left
        ψ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ψ.iso.hom.hom.curve.hom_comp_toBase]) (by simp) := by
  simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
    ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
    TauCeti.AlgebraicGeometry.PrestableMap.pullbackFunctor_map]
  dsimp only [TauCeti.AlgebraicGeometry.PrestableMap.postcompFunctor]
  simp only [TauCeti.AlgebraicGeometry.PrestableMap.pullbackMap_curve,
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackMap_hom]
  rfl

private lemma markedMapPullId_hom_curve_hom
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (T : Over B) (X : MarkedMapObject sY T.hom m) :
    ((markedMapPullId sY m T).hom.app X).iso.hom.hom.curve.hom =
      Limits.pullback.fst X.of.obj.curve.toBase (𝟙 T.left) := by
  simp only [markedMapPullId]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve]
  simp
  rfl

private lemma pullback_map_heq
    {C₁ C₂ C₁' C₂' T S : Scheme.{u}} (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S)
    (p₁' : C₁' ⟶ S) (p₂' : C₂' ⟶ S) (f : T ⟶ S)
    (u : C₁ ⟶ C₂) (u' : C₁' ⟶ C₂')
    (w : u ≫ p₂ = p₁) (w' : u' ≫ p₂' = p₁')
    (h1 : C₁ = C₁') (h2 : C₂ = C₂')
    (hp1 : HEq p₁ p₁') (hp2 : HEq p₂ p₂') (hu : HEq u u') :
    HEq
      (Limits.pullback.map p₁ f p₂ f u (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, w]) (by simp))
      (Limits.pullback.map p₁' f p₂' f u' (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id, w']) (by simp)) := by
  subst h1 h2
  cases hp1
  cases hp2
  cases hu
  exact HEq.rfl

private lemma pullback_fst_heq
    {C₁ C₂ S : Scheme.{u}} (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S)
    (hC : C₁ = C₂) (hp : HEq p₁ p₂) :
    HEq (Limits.pullback.fst p₁ (𝟙 S)) (Limits.pullback.fst p₂ (𝟙 S)) := by
  subst hC
  cases hp
  exact HEq.rfl

private lemma comp_heq_of_id
    {C : Type*} [Category C] {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ B₂) (h : A₁ ⟶ B₁) (k : B₁ ⟶ B₂)
    (hA : A₂ = B₂) (hB : A₁ = B₁)
    (hg : HEq g (𝟙 A₂)) (hh : HEq h (𝟙 A₁)) (hfk : HEq f k) :
    f ≫ g = h ≫ k := by
  subst hA hB
  cases hg
  cases hh
  cases hfk
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private lemma id_comp_heq_eq
    {D : Type*} [Category D] {A B C : D} (h : A ⟶ B) (f : B ⟶ C) (k : A ⟶ C)
    (hAB : A = B) (hh : HEq h (𝟙 A)) (hfk : HEq f k) :
    h ≫ f = k := by
  subst hAB
  cases hh
  cases hfk
  exact Category.id_comp _

private lemma slice_pull_reindex_obj_eq
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    (η : P.fullsubcategory.obj S) :
    ((markedMapReindexSliceApp sY m P σ hP S ⋙ (P.fullsubcategory.map f).toFunctor).obj η).obj =
      (((P.fullsubcategory.map f).toFunctor ⋙ markedMapReindexSliceApp sY m P σ hP T).obj η).obj := by
  have h1 : ((P.fullsubcategory.map f).toFunctor.obj η).obj =
      (markedMapPull sY m f.as.unop).obj η.obj :=
    (CategoryTheory.Pseudofunctor.ObjectProperty.map_obj_obj P f η).trans
      (markedMapSlicePseudofunctor_map_obj sY m f.as.unop η.obj)
  have h2 : ((P.fullsubcategory.map f).toFunctor.obj
      ((markedMapReindexSliceApp sY m P σ hP S).obj η)).obj =
      (markedMapPull sY m f.as.unop).obj ((markedMapReindexSliceApp sY m P σ hP S).obj η).obj :=
    (CategoryTheory.Pseudofunctor.ObjectProperty.map_obj_obj P f
      ((markedMapReindexSliceApp sY m P σ hP S).obj η)).trans
      (markedMapSlicePseudofunctor_map_obj sY m f.as.unop
        ((markedMapReindexSliceApp sY m P σ hP S).obj η).obj)
  have h3 : (markedMapPull sY m f.as.unop).obj ((markedMapReindexSliceApp sY m P σ hP S).obj η).obj =
      ⟨⟨((markedMapPull sY m f.as.unop).obj η.obj).of.obj.reindex σ.toEmbedding,
        ((markedMapPull sY m f.as.unop).obj η.obj).of.property⟩⟩ :=
    markedMapPull_reindex sY f.as.unop η.obj σ.toEmbedding
  have h4 : (⟨⟨((markedMapPull sY m f.as.unop).obj η.obj).of.obj.reindex σ.toEmbedding,
        ((markedMapPull sY m f.as.unop).obj η.obj).of.property⟩⟩ :
          MarkedMapObject sY T.as.unop.hom m) =
      (((P.fullsubcategory.map f).toFunctor ⋙ markedMapReindexSliceApp sY m P σ hP T).obj η).obj :=
    congrArg (fun z : MarkedMapObject sY T.as.unop.hom m =>
      (⟨⟨z.of.obj.reindex σ.toEmbedding, z.of.property⟩⟩ : MarkedMapObject sY T.as.unop.hom m)) h1.symm
  exact h2.trans (h3.trans h4)

private lemma slice_pull_reindex_total_eq
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    (η : P.fullsubcategory.obj S) :
    (((P.fullsubcategory.map f).toFunctor ⋙ markedMapReindexSliceApp sY m P σ hP T).obj η).obj.of.obj.curve.total =
      ((markedMapReindexSliceApp sY m P σ hP S ⋙ (P.fullsubcategory.map f).toFunctor).obj η).obj.of.obj.curve.total :=
  congrArg (fun z : MarkedMapObject sY T.as.unop.hom m => z.of.obj.curve.total)
    (slice_pull_reindex_obj_eq sY m P σ hP f η).symm

private lemma markedMapReindexSlice_naturality
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S T : LocallyDiscrete (Over B)ᵒᵖ} (f : S ⟶ T)
    {η₁ η₂ : P.fullsubcategory.obj S} (φ : η₁ ⟶ η₂) :
    ((P.fullsubcategory.map f).toFunctor ⋙ markedMapReindexSliceApp sY m P σ hP T).map φ ≫
        (markedMapReindexSliceNatObj sY m P σ hP f η₂).hom =
      (markedMapReindexSliceNatObj sY m P σ hP f η₁).hom ≫
        (markedMapReindexSliceApp sY m P σ hP S ⋙ (P.fullsubcategory.map f).toFunctor).map φ := by
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
  apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
  have hnat₁ := markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP f η₁
  have hnat₂ := markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP f η₂
  have hAppL := markedMapReindexSliceApp_map_curve_hom sY m P σ hP T
    ((P.fullsubcategory.map f).toFunctor.map φ)
  have hL1 := congrArg (fun g => g.iso.hom.hom.curve.hom)
    ((fullsub_map_map_hom P f φ).trans (markedMapSlicePseudofunctor_map_map sY m f φ.hom))
  have hL := heq_of_eq (hAppL.trans (hL1.trans (markedMapPull_map_curve_hom sY m f.as.unop φ.hom)))
  have hR1 := congrArg (fun g => g.iso.hom.hom.curve.hom)
    ((fullsub_map_map_hom P f ((markedMapReindexSliceApp sY m P σ hP S).map φ)).trans
      (markedMapSlicePseudofunctor_map_map sY m f
        ((markedMapReindexSliceApp sY m P σ hP S).map φ).hom))
  have hR := heq_of_eq (hR1.trans (markedMapPull_map_curve_hom sY m f.as.unop
    ((markedMapReindexSliceApp sY m P σ hP S).map φ).hom))
  have hM := pullback_map_heq
    η₁.obj.of.obj.curve.toBase η₂.obj.of.obj.curve.toBase
    ((markedMapReindexSliceApp sY m P σ hP S).obj η₁).obj.of.obj.curve.toBase
    ((markedMapReindexSliceApp sY m P σ hP S).obj η₂).obj.of.obj.curve.toBase
    f.as.unop.left φ.hom.iso.hom.hom.curve.hom
    ((markedMapReindexSliceApp sY m P σ hP S).map φ).hom.iso.hom.hom.curve.hom
    φ.hom.iso.hom.hom.curve.hom_comp_toBase
    ((markedMapReindexSliceApp sY m P σ hP S).map φ).hom.iso.hom.hom.curve.hom_comp_toBase
    rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY m P σ hP S φ).symm)
  exact comp_heq_of_id
    (((P.fullsubcategory.map f).toFunctor ⋙ markedMapReindexSliceApp sY m P σ hP T).map φ).hom.iso.hom.hom.curve.hom
    (markedMapReindexSliceNatObj sY m P σ hP f η₂).hom.hom.iso.hom.hom.curve.hom
    (markedMapReindexSliceNatObj sY m P σ hP f η₁).hom.hom.iso.hom.hom.curve.hom
    ((markedMapReindexSliceApp sY m P σ hP S ⋙ (P.fullsubcategory.map f).toFunctor).map φ).hom.iso.hom.hom.curve.hom
    (slice_pull_reindex_total_eq sY m P σ hP f η₂)
    (slice_pull_reindex_total_eq sY m P σ hP f η₁)
    (heq_of_eq hnat₂) (heq_of_eq hnat₁) ((hL.trans hM).trans hR.symm)

private lemma markedMapReindexSlice_naturality_id
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (S : LocallyDiscrete (Over B)ᵒᵖ) :
    (Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapReindexSliceNatObj sY m P σ hP (𝟙 S) η)
      (fun φ => markedMapReindexSlice_naturality sY m P σ hP (𝟙 S) φ))).hom ≫
        (markedMapReindexSliceApp sY m P σ hP S).toCatHom ◁ (P.fullsubcategory.mapId S).hom =
      (P.fullsubcategory.mapId S).hom ▷ (markedMapReindexSliceApp sY m P σ hP S).toCatHom ≫
        (λ_ (markedMapReindexSliceApp sY m P σ hP S).toCatHom).hom ≫
        (ρ_ (markedMapReindexSliceApp sY m P σ hP S).toCatHom).inv := by
  apply Cat.Hom₂.ext
  ext x
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
  apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
  have hnat := markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP (𝟙 S) x
  have h1 := heq_of_eq ((congrArg (fun g => g.iso.hom.hom.curve.hom)
      ((fullsub_mapId_app_hom P S ((markedMapReindexSliceApp sY m P σ hP S).obj x)).trans
        (markedMapSlicePseudofunctor_mapId_app sY m S
          ((markedMapReindexSliceApp sY m P σ hP S).obj x).obj))).trans
      (markedMapPullId_hom_curve_hom sY m S.as.unop
        ((markedMapReindexSliceApp sY m P σ hP S).obj x).obj))
  have h2 := heq_of_eq ((congrArg (fun g => g.iso.hom.hom.curve.hom)
      ((fullsub_mapId_app_hom P S x).trans
        (markedMapSlicePseudofunctor_mapId_app sY m S x.obj))).trans
      (markedMapPullId_hom_curve_hom sY m S.as.unop x.obj))
  have hM := pullback_fst_heq
    ((markedMapReindexSliceApp sY m P σ hP S).obj x).obj.of.obj.curve.toBase
    x.obj.of.obj.curve.toBase rfl HEq.rfl
  have hcur := markedMapReindexSliceApp_map_curve_hom sY m P σ hP S
    ((P.fullsubcategory.mapId S).hom.toNatTrans.app x)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.toCatHom_toFunctor,
    eqToHom_refl, Category.comp_id]
  exact id_comp_heq_eq
    (markedMapReindexSliceNatObj sY m P σ hP (𝟙 S) x).hom.hom.iso.hom.hom.curve.hom
    ((P.fullsubcategory.mapId S).hom.toNatTrans.app
      ((markedMapReindexSliceApp sY m P σ hP S).obj x)).hom.iso.hom.hom.curve.hom
    ((markedMapReindexSliceApp sY m P σ hP S).map
      ((P.fullsubcategory.mapId S).hom.toNatTrans.app x)).hom.iso.hom.hom.curve.hom
    (slice_pull_reindex_total_eq sY m P σ hP (𝟙 S) x)
    (heq_of_eq hnat)
    (((h1.trans hM).trans h2.symm).trans (heq_of_eq hcur.symm))

private lemma strongTrans_naturality_comp_of_app
    {B : Type*} [Bicategory B] {F : Pseudofunctor B Cat}
    (app : ∀ X : B, F.obj X ⥤ F.obj X)
    (nat : ∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor ⋙ app Y ≅ app X ⋙ (F.map f).toFunctor)
    {X₀ X₁ X₂ : B} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂)
    (h : ∀ x : F.obj X₀,
      (nat (f ≫ g)).hom.app x ≫ (F.mapComp f g).hom.toNatTrans.app ((app X₀).obj x) =
        (app X₂).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (nat g).hom.app ((F.map f).toFunctor.obj x) ≫
          (F.map g).toFunctor.map ((nat f).hom.app x)) :
    (Cat.Hom.isoMk (nat (f ≫ g))).hom ≫ (app X₀).toCatHom ◁ (F.mapComp f g).hom =
      (F.mapComp f g).hom ▷ (app X₂).toCatHom ≫
        (α_ (F.map f) (F.map g) (app X₂).toCatHom).hom ≫
        F.map f ◁ (Cat.Hom.isoMk (nat g)).hom ≫
        (α_ (F.map f) (app X₁).toCatHom (F.map g)).inv ≫
        (Cat.Hom.isoMk (nat f)).hom ▷ F.map g ≫
        (α_ (app X₀).toCatHom (F.map f) (F.map g)).hom := by
  apply Cat.Hom₂.ext
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
    eqToHom_refl, Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  exact h x

private lemma sliceFamilyHom_ext
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    {S : LocallyDiscrete (Over B)ᵒᵖ} {x y : P.fullsubcategory.obj S} {f g : x ⟶ y}
    (h : f.hom.iso.hom.hom.curve.hom = g.hom.iso.hom.hom.curve.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
  apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
  exact h

private lemma markedMapReindexSlice_naturality_comp_app
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    (markedMapReindexSliceNatObj sY m P σ hP (f ≫ g) x).hom ≫
        (P.fullsubcategory.mapComp f g).hom.toNatTrans.app
          ((markedMapReindexSliceApp sY m P σ hP S₀).obj x) =
      (markedMapReindexSliceApp sY m P σ hP S₂).map
          ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x) ≫
        (markedMapReindexSliceNatObj sY m P σ hP g
          ((P.fullsubcategory.map f).toFunctor.obj x)).hom ≫
        (P.fullsubcategory.map g).toFunctor.map
          (markedMapReindexSliceNatObj sY m P σ hP f x).hom := by
  apply sliceFamilyHom_ext sY m P
  exact markedMapReindexSlice_comp_curve sY m P σ hP f g x

private lemma markedMapReindexSlice_naturality_comp
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) :
    (Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapReindexSliceNatObj sY m P σ hP (f ≫ g) η)
      (fun φ => markedMapReindexSlice_naturality sY m P σ hP (f ≫ g) φ))).hom ≫
        (markedMapReindexSliceApp sY m P σ hP S₀).toCatHom ◁ (P.fullsubcategory.mapComp f g).hom =
      (P.fullsubcategory.mapComp f g).hom ▷ (markedMapReindexSliceApp sY m P σ hP S₂).toCatHom ≫
        (α_ (P.fullsubcategory.map f) (P.fullsubcategory.map g)
          (markedMapReindexSliceApp sY m P σ hP S₂).toCatHom).hom ≫
        P.fullsubcategory.map f ◁ (Cat.Hom.isoMk (NatIso.ofComponents
          (fun η => markedMapReindexSliceNatObj sY m P σ hP g η)
          (fun φ => markedMapReindexSlice_naturality sY m P σ hP g φ))).hom ≫
        (α_ (P.fullsubcategory.map f) (markedMapReindexSliceApp sY m P σ hP S₁).toCatHom
          (P.fullsubcategory.map g)).inv ≫
        (Cat.Hom.isoMk (NatIso.ofComponents
          (fun η => markedMapReindexSliceNatObj sY m P σ hP f η)
          (fun φ => markedMapReindexSlice_naturality sY m P σ hP f φ))).hom ▷
          P.fullsubcategory.map g ≫
        (α_ (markedMapReindexSliceApp sY m P σ hP S₀).toCatHom (P.fullsubcategory.map f)
          (P.fullsubcategory.map g)).hom :=
  strongTrans_naturality_comp_of_app
    (markedMapReindexSliceApp sY m P σ hP)
    (fun h => NatIso.ofComponents
      (fun η => markedMapReindexSliceNatObj sY m P σ hP h η)
      (fun φ => markedMapReindexSlice_naturality sY m P σ hP h φ))
    f g (markedMapReindexSlice_naturality_comp_app sY m P σ hP f g)

/-- Strong self-transformation of a pullback-closed sub-pseudofunctor `P` of
`markedMapSlicePseudofunctor sY m` given by permuting the markings by `σ`, with fibre functors
`markedMapReindexSliceApp` and pullback naturality `markedMapReindexSliceNatObj`. -/
@[blueprint "marked_map_reindex_slice"]
def markedMapReindexSlice
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩) :
    P.fullsubcategory ⟶ P.fullsubcategory where
  app S := (markedMapReindexSliceApp sY m P σ hP S).toCatHom
  naturality {S T} f :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun η => markedMapReindexSliceNatObj sY m P σ hP f η)
      (fun φ => markedMapReindexSlice_naturality sY m P σ hP f φ))
  naturality_naturality {S T} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id,
      Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id S := markedMapReindexSlice_naturality_id sY m P σ hP S
  naturality_comp f g := markedMapReindexSlice_naturality_comp sY m P σ hP f g

end HodgeAtoms.Stack
