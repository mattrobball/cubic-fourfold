module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

private theorem markedMapReindexSlice_comp_curve_hb
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (ξ : (markedMapSlicePseudofunctor sY m).obj S₀) :
    HEq (((markedMapSlicePseudofunctor sY m).mapComp f g).hom.toNatTrans.app ξ).iso.hom.hom.curve.hom
      (Limits.pullbackLeftPullbackSndIso ξ.of.obj.curve.toBase
        f.as.unop.left g.as.unop.left).inv :=
  (heq_of_eq (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom)
    (markedMapSlicePseudofunctor_mapComp_hom_app sY m f g ξ))).trans
    (heq_of_eq (MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop ξ))

private theorem markedMapReindexSlice_comp_curve_hb_heq
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    HEq ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app
        ((markedMapReindexSliceApp sY m P σ hP S₀).obj x)).hom.iso.hom.hom.curve.hom
      ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x).hom.iso.hom.hom.curve.hom := by
  have hinv_gen : ∀ {X X' Z Y W : Scheme.{u}} (q : X ⟶ Z) (q' : X' ⟶ Z)
      (a : Y ⟶ Z) (b : W ⟶ Y), X = X' →
      HEq q q' → HEq (Limits.pullbackLeftPullbackSndIso q a b).inv
        (Limits.pullbackLeftPullbackSndIso q' a b).inv := by
    intro X X' Z Y W q q' a b hX h
    subst hX
    cases h
    exact HEq.rfl
  have hf : ∀ η : P.fullsubcategory.obj S₀,
      HEq ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom
        (Limits.pullbackLeftPullbackSndIso η.obj.of.obj.curve.toBase
          f.as.unop.left g.as.unop.left).inv := by
    intro η
    have h1 : ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app η).hom =
        ((markedMapSlicePseudofunctor sY m).mapComp f g).hom.toNatTrans.app η.obj :=
      congrArg (fun ψ => ψ.hom)
        (CategoryTheory.Pseudofunctor.ObjectProperty.mapComp_hom_app P f g η)
    exact (heq_of_eq (congrArg (fun ψ => ψ.iso.hom.hom.curve.hom) h1)).trans
      (markedMapReindexSlice_comp_curve_hb sY m f g η.obj)
  have hinv : HEq (Limits.pullbackLeftPullbackSndIso
        ((markedMapReindexSliceApp sY m P σ hP S₀).obj x).obj.of.obj.curve.toBase
        f.as.unop.left g.as.unop.left).inv
      (Limits.pullbackLeftPullbackSndIso x.obj.of.obj.curve.toBase
        f.as.unop.left g.as.unop.left).inv :=
    hinv_gen _ _ _ _
      (rfl : ((markedMapReindexSliceApp sY m P σ hP S₀).obj x).obj.of.obj.curve.total =
        x.obj.of.obj.curve.total)
      HEq.rfl
  exact ((hf _).trans hinv).trans (hf x).symm

private theorem markedMapReindexSlice_comp_curve_he
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    ((P.fullsubcategory.map g).toFunctor.map
      (markedMapReindexSliceNatObj sY m P σ hP f x).hom).hom.iso.hom.hom.curve.hom
    = 𝟙 _ := by
  have hnatf : (markedMapReindexSliceNatObj sY m P σ hP f x).hom.hom.iso.hom.hom.curve.hom
      = 𝟙 _ :=
    markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP f x
  have hp12 : (((P.fullsubcategory.map f).toFunctor ⋙
        markedMapReindexSliceApp sY m P σ hP S₁).obj x).obj.of.obj.curve.toBase =
      ((markedMapReindexSliceApp sY m P σ hP S₀ ⋙
        (P.fullsubcategory.map f).toFunctor).obj x).obj.of.obj.curve.toBase :=
    rfl
  have hmap : ∀ {η₁ η₂ : P.fullsubcategory.obj S₁} (φ : η₁ ⟶ η₂),
      ((P.fullsubcategory.map g).toFunctor.map φ).hom.iso.hom.hom.curve.hom =
        Limits.pullback.map η₁.obj.of.obj.curve.toBase g.as.unop.left
          η₂.obj.of.obj.curve.toBase g.as.unop.left
          φ.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, φ.hom.iso.hom.hom.curve.hom_comp_toBase])
          (by simp) := by
    intro η₁ η₂ φ
    show ((markedMapPull sY m g.as.unop).map φ.hom).iso.hom.hom.curve.hom =
      Limits.pullback.map η₁.obj.of.obj.curve.toBase g.as.unop.left
        η₂.obj.of.obj.curve.toBase g.as.unop.left
        φ.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, φ.hom.iso.hom.hom.curve.hom_comp_toBase])
        (by simp)
    exact MarkedMapPrestack.pull_map_curve g.as.unop φ.hom
  simp only [hmap, hnatf]
  apply Limits.pullback.hom_ext
  · simp [hp12]
    erw [Category.comp_id]
  · simp [hp12]
    erw [Category.id_comp]
    exact rfl

private theorem markedMapReindexSlice_comp_curve_left
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    (markedMapReindexSliceNatObj sY m P σ hP (f ≫ g) x).hom.hom.iso.hom.hom.curve.hom ≫
      ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app
        ((markedMapReindexSliceApp sY m P σ hP S₀).obj x)).hom.iso.hom.hom.curve.hom =
    ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app
      ((markedMapReindexSliceApp sY m P σ hP S₀).obj x)).hom.iso.hom.hom.curve.hom := by
  have id_comp_eq : ∀ {X₁ X₂ Y : Scheme.{u}} {h : X₁ ⟶ X₂} {f : X₂ ⟶ Y}
      (hX : X₁ = X₂), HEq h (𝟙 X₁) →
      h ≫ f = Eq.mpr (congrArg (fun X : Scheme.{u} => X ⟶ Y) hX) f := by
    intro X₁ X₂ Y h f hX hh
    subst hX
    cases hh
    exact Category.id_comp _
  have total_eq : ∀ {S T : LocallyDiscrete (Over B)ᵒᵖ} (k : S ⟶ T)
      (η : P.fullsubcategory.obj S),
      (((P.fullsubcategory.map k).toFunctor ⋙
          markedMapReindexSliceApp sY m P σ hP T).obj η).obj.of.obj.curve.total =
        ((markedMapReindexSliceApp sY m P σ hP S ⋙
          (P.fullsubcategory.map k).toFunctor).obj η).obj.of.obj.curve.total :=
    fun k η => rfl
  exact id_comp_eq (total_eq (f ≫ g) x)
    (heq_of_eq (markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP (f ≫ g) x))

private theorem markedMapReindexSlice_comp_curve_totals
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (η : P.fullsubcategory.obj S₀) :
    ((markedMapReindexSliceApp sY m P σ hP S₂).obj
        (((P.fullsubcategory.map f).toFunctor ⋙
          (P.fullsubcategory.map g).toFunctor).obj η)).obj.of.obj.curve.total =
      (((markedMapReindexSliceApp sY m P σ hP S₁) ⋙
        (P.fullsubcategory.map g).toFunctor).obj
          ((P.fullsubcategory.map f).toFunctor.obj η)).obj.of.obj.curve.total ∧
    (((markedMapReindexSliceApp sY m P σ hP S₁) ⋙
        (P.fullsubcategory.map g).toFunctor).obj
          ((P.fullsubcategory.map f).toFunctor.obj η)).obj.of.obj.curve.total =
      (((P.fullsubcategory.map g).toFunctor).obj
        ((markedMapReindexSliceApp sY m P σ hP S₀ ⋙
          (P.fullsubcategory.map f).toFunctor).obj η)).obj.of.obj.curve.total := by
  have app_total : ∀ {S : LocallyDiscrete (Over B)ᵒᵖ} (ξ : P.fullsubcategory.obj S),
      ((markedMapReindexSliceApp sY m P σ hP S).obj ξ).obj.of.obj.curve.total =
        ξ.obj.of.obj.curve.total :=
    fun ξ => rfl
  have hmapobj : ∀ {S T : LocallyDiscrete (Over B)ᵒᵖ} (k : S ⟶ T)
      (ξ : P.fullsubcategory.obj S),
      ((P.fullsubcategory.map k).toFunctor.obj ξ).obj =
        (markedMapPull sY m k.as.unop).obj ξ.obj :=
    fun k ξ => (CategoryTheory.Pseudofunctor.ObjectProperty.map_obj_obj P k ξ).trans
      (markedMapSlicePseudofunctor_map_obj sY m k.as.unop ξ.obj)
  have obj_eq_gen : ∀ {S T : LocallyDiscrete (Over B)ᵒᵖ} (k : S ⟶ T)
      (ξ : P.fullsubcategory.obj S),
      (((markedMapReindexSliceApp sY m P σ hP S) ⋙
          (P.fullsubcategory.map k).toFunctor).obj ξ).obj =
        (((P.fullsubcategory.map k).toFunctor ⋙
          markedMapReindexSliceApp sY m P σ hP T).obj ξ).obj := by
    intro S T k ξ
    have h1 : ((P.fullsubcategory.map k).toFunctor.obj ξ).obj =
        (markedMapPull sY m k.as.unop).obj ξ.obj :=
      hmapobj k ξ
    have h2 : ((P.fullsubcategory.map k).toFunctor.obj
        ((markedMapReindexSliceApp sY m P σ hP S).obj ξ)).obj =
        (markedMapPull sY m k.as.unop).obj
          ((markedMapReindexSliceApp sY m P σ hP S).obj ξ).obj :=
      hmapobj k _
    have h3 : (markedMapPull sY m k.as.unop).obj
          ((markedMapReindexSliceApp sY m P σ hP S).obj ξ).obj =
        (⟨⟨((markedMapPull sY m k.as.unop).obj ξ.obj).of.obj.reindex σ.toEmbedding,
          ((markedMapPull sY m k.as.unop).obj ξ.obj).of.property⟩⟩ :
            MarkedMapObject sY T.as.unop.hom m) :=
      markedMapPull_reindex sY k.as.unop ξ.obj σ.toEmbedding
    have h4 : (⟨⟨((markedMapPull sY m k.as.unop).obj ξ.obj).of.obj.reindex σ.toEmbedding,
          ((markedMapPull sY m k.as.unop).obj ξ.obj).of.property⟩⟩ :
            MarkedMapObject sY T.as.unop.hom m) =
        (((P.fullsubcategory.map k).toFunctor ⋙
          markedMapReindexSliceApp sY m P σ hP T).obj ξ).obj :=
      congrArg (fun z : MarkedMapObject sY T.as.unop.hom m =>
        (⟨⟨z.of.obj.reindex σ.toEmbedding, z.of.property⟩⟩ :
          MarkedMapObject sY T.as.unop.hom m)) h1.symm
    exact h2.trans (h3.trans h4)
  constructor
  · exact (app_total _).trans
      ((app_total _).symm.trans
        (congrArg (fun z : MarkedMapObject sY S₂.as.unop.hom m =>
            z.of.obj.curve.total)
          (obj_eq_gen g ((P.fullsubcategory.map f).toFunctor.obj η)).symm))
  · exact (congrArg (fun z : MarkedMapObject sY S₂.as.unop.hom m =>
          z.of.obj.curve.total)
        (hmapobj g ((markedMapReindexSliceApp sY m P σ hP S₁).obj
          ((P.fullsubcategory.map f).toFunctor.obj η)))).trans
      ((congrArg (fun z : MarkedMapObject sY S₁.as.unop.hom m =>
            ((markedMapPull sY m g.as.unop).obj z).of.obj.curve.total)
          (obj_eq_gen f η).symm).trans
        (congrArg (fun z : MarkedMapObject sY S₂.as.unop.hom m =>
            z.of.obj.curve.total)
          (hmapobj g ((markedMapReindexSliceApp sY m P σ hP S₀ ⋙
            (P.fullsubcategory.map f).toFunctor).obj η)).symm))

private theorem markedMapReindexSlice_comp_curve_right
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    HEq (((markedMapReindexSliceApp sY m P σ hP S₂).map
        ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x)).hom.iso.hom.hom.curve.hom ≫
      (markedMapReindexSliceNatObj sY m P σ hP g
        ((P.fullsubcategory.map f).toFunctor.obj x)).hom.hom.iso.hom.hom.curve.hom ≫
      ((P.fullsubcategory.map g).toFunctor.map
        (markedMapReindexSliceNatObj sY m P σ hP f x).hom).hom.iso.hom.hom.curve.hom)
    ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app
      x).hom.iso.hom.hom.curve.hom := by
  have tail : ∀ {A B D E A' E' : Scheme.{u}} (u : A ⟶ B) (d : B ⟶ D) (e : D ⟶ E)
      (u' : A' ⟶ E'), A = A' → B = E' → B = D → D = E → HEq u u' → HEq d (𝟙 B) →
      HEq e (𝟙 D) → HEq (u ≫ d ≫ e) u' := by
    intro A B D E A' E' u d e u' hA hB hBD hDE hu hd he
    subst hA hB hBD hDE
    cases hu
    cases hd
    cases he
    simp only [CategoryTheory.Category.comp_id]
    exact HEq.rfl
  have app_total : ∀ {S : LocallyDiscrete (Over B)ᵒᵖ} (ξ : P.fullsubcategory.obj S),
      ((markedMapReindexSliceApp sY m P σ hP S).obj ξ).obj.of.obj.curve.total =
        ξ.obj.of.obj.curve.total :=
    fun ξ => rfl
  have htot := markedMapReindexSlice_comp_curve_totals sY m P σ hP f g x
  have hu_gen : ∀ {S : LocallyDiscrete (Over B)ᵒᵖ} {a b : P.fullsubcategory.obj S}
      (ψ : a ⟶ b),
      HEq ((markedMapReindexSliceApp sY m P σ hP S).map ψ).hom.iso.hom.hom.curve.hom
        ψ.hom.iso.hom.hom.curve.hom :=
    fun ψ => heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY m P σ hP _ ψ)
  have hd_gen : ∀ {S T : LocallyDiscrete (Over B)ᵒᵖ} (k : S ⟶ T)
      (η : P.fullsubcategory.obj S),
      HEq (markedMapReindexSliceNatObj sY m P σ hP k
          η).hom.hom.iso.hom.hom.curve.hom
        (𝟙 (((P.fullsubcategory.map k).toFunctor ⋙
          markedMapReindexSliceApp sY m P σ hP T).obj η).obj.of.obj.curve.total) :=
    fun k η => heq_of_eq (markedMapReindexSliceNatObj_hom_curve_hom sY m P σ hP k η)
  have he_gen : ∀ {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
      (η : P.fullsubcategory.obj S₀),
      HEq ((P.fullsubcategory.map g).toFunctor.map
          (markedMapReindexSliceNatObj sY m P σ hP f η).hom).hom.iso.hom.hom.curve.hom
        (𝟙 (((P.fullsubcategory.map g).toFunctor).obj
          (((P.fullsubcategory.map f).toFunctor ⋙
            markedMapReindexSliceApp sY m P σ hP S₁).obj η)).obj.of.obj.curve.total) :=
    fun f g η => heq_of_eq (markedMapReindexSlice_comp_curve_he sY m P σ hP f g η)
  exact tail
    (((markedMapReindexSliceApp sY m P σ hP S₂).map
        ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x)).hom.iso.hom.hom.curve.hom)
    ((markedMapReindexSliceNatObj sY m P σ hP g
        ((P.fullsubcategory.map f).toFunctor.obj x)).hom.hom.iso.hom.hom.curve.hom)
    (((P.fullsubcategory.map g).toFunctor.map
        (markedMapReindexSliceNatObj sY m P σ hP f x).hom).hom.iso.hom.hom.curve.hom)
    (((P.fullsubcategory.mapComp f g).hom.toNatTrans.app
      x).hom.iso.hom.hom.curve.hom)
    (app_total _)
    (app_total _)
    htot.1
    htot.2
    (hu_gen ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x))
    (hd_gen g ((P.fullsubcategory.map f).toFunctor.obj x))
    (he_gen f g x)

/-- The composition law for reindexing and pullback on the morphisms of total curves. -/
@[blueprint "marked_map_reindex_slice_comp_curve"]
theorem markedMapReindexSlice_comp_curve
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    (P : (markedMapSlicePseudofunctor sY m).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin m))
    (hP : ∀ (S : LocallyDiscrete (Over B)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    {S₀ S₁ S₂ : LocallyDiscrete (Over B)ᵒᵖ} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (x : P.fullsubcategory.obj S₀) :
    let a := (markedMapReindexSliceNatObj sY m P σ hP (f ≫ g) x).hom
    let b := (P.fullsubcategory.mapComp f g).hom.toNatTrans.app
      ((markedMapReindexSliceApp sY m P σ hP S₀).obj x)
    let c := (markedMapReindexSliceApp sY m P σ hP S₂).map
      ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x)
    let d := (markedMapReindexSliceNatObj sY m P σ hP g
      ((P.fullsubcategory.map f).toFunctor.obj x)).hom
    let e := (P.fullsubcategory.map g).toFunctor.map
      (markedMapReindexSliceNatObj sY m P σ hP f x).hom
    a.hom.iso.hom.hom.curve.hom ≫ b.hom.iso.hom.hom.curve.hom =
      c.hom.iso.hom.hom.curve.hom ≫ d.hom.iso.hom.hom.curve.hom ≫
        e.hom.iso.hom.hom.curve.hom := by
  have comb : ∀ {α β : Sort _} {p b q : α} {bx : β}, p = b → HEq b bx → HEq q bx →
      p = q :=
    fun hp hb hq => hp.trans (eq_of_heq (hb.trans hq.symm))
  exact comb (markedMapReindexSlice_comp_curve_left sY m P σ hP f g x)
    (markedMapReindexSlice_comp_curve_hb_heq sY m P σ hP f g x)
    (markedMapReindexSlice_comp_curve_right sY m P σ hP f g x)

end HodgeAtoms.Stack
