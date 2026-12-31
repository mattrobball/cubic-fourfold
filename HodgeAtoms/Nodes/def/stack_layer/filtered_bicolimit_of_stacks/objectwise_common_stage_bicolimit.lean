module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks_public.IsFilteredStackBicolimit

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

/-- A representative of a morphism in an objectwise filtered bicolimit at a stage `U`:
arrows from the two index objects to a common stage `k`, and a morphism there between
the images of the two objects. -/
structure ObjectwiseBicolimitHomRep
    {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
    (J : GrothendieckTopology C)
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J)
    (U : C) (i j : I)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩) where
  k : I
  fi : i ⟶ k
  fj : j ⟶ k
  mor :
    ((D.map ⟨fi⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨fj⟩).hom.app ⟨op U⟩).toFunctor.obj y

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable {J : GrothendieckTopology C}
variable {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J}

/-- In the bicategory of stacks in groupoids on `(C,J)`, transport a morphism along a
diagram arrow to a further stage, inserting the pseudofunctor's comparison isomorphisms
for the two index arrows. -/
def ObjectwiseBicolimitHomRep.past
    {U : C} {i j k m : I} (f : i ⟶ k) (g : j ⟶ k) (p : k ⟶ m)
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :
    ((D.map ⟨f ≫ p⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g ≫ p⟩).hom.app ⟨op U⟩).toFunctor.obj y :=
  ((D.mapComp ⟨f⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
    eqToHom (congrArg (fun F => F.obj x)
      (Cat.Hom.comp_toFunctor
        ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((D.map ⟨p⟩).hom.app ⟨op U⟩))) ≫
    ((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map φ ≫
    eqToHom (congrArg (fun F => F.obj y)
      (Cat.Hom.comp_toFunctor
        ((D.map ⟨g⟩).hom.app ⟨op U⟩) ((D.map ⟨p⟩).hom.app ⟨op U⟩)).symm) ≫
    ((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y

/-- Two representatives agree when they become equal after passage to a common further
stage along compatible arrows, compared through the diagram's comparison cells. -/
def ObjectwiseBicolimitHomRep.Agree
    {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r s : ObjectwiseBicolimitHomRep J D U i j x y) : Prop :=
  ∃ (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m),
    r.fi ≫ p = s.fi ≫ q ∧ r.fj ≫ p = s.fj ≫ q ∧
      HEq (past r.fi r.fj p r.mor) (past s.fi s.fj q s.mor)

/-- The identity-stage representative of a morphism of `Dᵢ(U)`, with the identity
comparison of `D` inserted. -/
def ObjectwiseBicolimitHomRep.ofHom
    {U : C} (i : I) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    ObjectwiseBicolimitHomRep J D U i i x y where
  k := i
  fi := 𝟙 i
  fj := 𝟙 i
  mor :=
    ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y

/-- The morphism component of a representative after restriction along `f`,
conjugated by the pseudonaturality cells of the two diagram arrows. -/
def ObjectwiseBicolimitHomRep.restrictMor
    {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op V⟩).toFunctor.obj
        (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x) ⟶
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op V⟩).toFunctor.obj
        (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) :=
  let fiL : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩ := ⟨r.fi⟩
  let fjL : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩ := ⟨r.fj⟩
  eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj x)
      (Cat.Hom.comp_toFunctor
        ((D.obj ⟨i⟩).val.map ⟨f.op⟩)
        ((D.map fiL).hom.app ⟨op V⟩)).symm) ≫
    ((D.map fiL).hom.naturality ⟨f.op⟩).hom.toNatTrans.app x ≫
    eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj x)
      (Cat.Hom.comp_toFunctor
        ((D.map fiL).hom.app ⟨op U⟩)
        ((D.obj ⟨r.k⟩).val.map ⟨f.op⟩))) ≫
    (((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor.map r.mor) ≫
    eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj y)
      (Cat.Hom.comp_toFunctor
        ((D.map fjL).hom.app ⟨op U⟩)
        ((D.obj ⟨r.k⟩).val.map ⟨f.op⟩)).symm) ≫
    ((D.map fjL).hom.naturality ⟨f.op⟩).inv.toNatTrans.app y ≫
    eqToHom (congrArg (fun (H : _ ⥤ _) => H.obj y)
      (Cat.Hom.comp_toFunctor
        ((D.obj ⟨j⟩).val.map ⟨f.op⟩)
        ((D.map fjL).hom.app ⟨op V⟩)))

/-- Restrict a representative along `f : V ⟶ U` by the restriction functors of the
stacks, conjugated by the pseudonaturality cells of the diagram arrows. -/
def ObjectwiseBicolimitHomRep.restrict
    {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    ObjectwiseBicolimitHomRep J D V i j
      (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x)
      (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) where
  k := r.k
  fi := r.fi
  fj := r.fj
  mor := r.restrictMor f

private def coconeLegF
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (i : I) (a : LocallyDiscrete Cᵒᵖ) :
    (D.obj ⟨i⟩).val.obj a ⥤ Y.obj a :=
  ((c.leg i).app a).toFunctor

private def coconeCompareHom
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
    (x : (D.obj ⟨i⟩).val.obj a) :
    (coconeLegF c j a).obj
        (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x) ⟶
      (coconeLegF c i a).obj x :=
  ((c.compare f).hom.as.app a).toNatTrans.app x

private def coconeCompareInv
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
    (x : (D.obj ⟨i⟩).val.obj a) :
    (coconeLegF c i a).obj x ⟶
      (coconeLegF c j a).obj
        (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x) :=
  ((c.compare f).inv.as.app a).toNatTrans.app x

private def coconeLegNatHom
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (i : I) {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (D.obj ⟨i⟩).val.obj a) :
    (coconeLegF c i b).obj (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) ⟶
      (Y.map f).toFunctor.obj ((coconeLegF c i a).obj x) :=
  ((c.leg i).naturality f).hom.toNatTrans.app x

private def coconeLegNatInv
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (i : I) {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (D.obj ⟨i⟩).val.obj a) :
    (Y.map f).toFunctor.obj ((coconeLegF c i a).obj x) ⟶
      (coconeLegF c i b).obj (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) :=
  ((c.leg i).naturality f).inv.toNatTrans.app x

private def commonStageTransportRep
    {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (U : C) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (coconeLegF c i ⟨op U⟩).obj x ⟶ (coconeLegF c j ⟨op U⟩).obj y :=
  coconeCompareInv c r.fi ⟨op U⟩ x ≫
    (coconeLegF c r.k ⟨op U⟩).map r.mor ≫
    coconeCompareHom c r.fj ⟨op U⟩ y

theorem commonStage_past_eq
    (U : C) {a b k m : I} (f : a ⟶ k) (g : b ⟶ k) (p : k ⟶ m)
    {x₀ : (D.obj ⟨a⟩).val.obj ⟨op U⟩} {y₀ : (D.obj ⟨b⟩).val.obj ⟨op U⟩}
    (α : ((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj x₀ ⟶
      ((D.map (⟨g⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj y₀) :
    ObjectwiseBicolimitHomRep.past f g p α =
      ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)
          (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app x₀ ≫
      ((D.map (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.map α ≫
      ((D.mapComp (⟨g⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)
          (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app y₀ := by
  unfold ObjectwiseBicolimitHomRep.past
  change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
  erw [Category.id_comp, Category.id_comp]
  rfl

private theorem commonStageTransportRep_past
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
    (U : C) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    commonStageTransportRep c U
        ⟨m, r.fi ≫ p, r.fj ≫ p, ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor⟩ =
      commonStageTransportRep c U r := by
  have hD0_mapComp_hom : ∀ {a b d : I} (f : a ⟶ b) (q : b ⟶ d),
      ((D.comp ((Bicategory.InducedBicategory.forget :
          StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
            (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).mapComp
          (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom =
        (D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom.hom := by
    intro a b d f q
    change Bicategory.InducedBicategory.forget.map₂
        (D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom ≫
      (Bicategory.InducedBicategory.forget.mapComp
        (D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩))
        (D.map (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩))).hom = _
    rw [Bicategory.InducedBicategory.forget_map₂, Bicategory.InducedBicategory.forget_mapComp_hom]
    exact Category.comp_id _
  have hD_mapComp_hom_inv : ∀ {a b d : I} (f : a ⟶ b) (q : b ⟶ d)
      (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app z ≫
        ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ :=
    fun {a b d} f q z => congrArg (fun (t : _ ⟶ _) => (t.hom.as.app ⟨op U⟩).toNatTrans.app z)
      (D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
        (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom_inv_id
  have hD_mapComp_inv_hom : ∀ {a b d : I} (f : a ⟶ b) (q : b ⟶ d)
      (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app z ≫
        ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ :=
    fun {a b d} f q z => congrArg (fun (t : _ ⟶ _) => (t.hom.as.app ⟨op U⟩).toNatTrans.app z)
      (D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
        (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).inv_hom_id
  have hcmp_hom_inv : ∀ {a b : I} (f : a ⟶ b) (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      coconeCompareHom c f ⟨op U⟩ z ≫ coconeCompareInv c f ⟨op U⟩ z = 𝟙 _ :=
    fun f z => congrArg (fun (t : _ ⟶ _) => (t.as.app ⟨op U⟩).toNatTrans.app z)
      (c.compare f).hom_inv_id
  have hcmp_inv_hom : ∀ {a b : I} (f : a ⟶ b) (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      coconeCompareInv c f ⟨op U⟩ z ≫ coconeCompareHom c f ⟨op U⟩ z = 𝟙 _ :=
    fun f z => congrArg (fun (t : _ ⟶ _) => (t.as.app ⟨op U⟩).toNatTrans.app z)
      (c.compare f).inv_hom_id
  have hcmp_comp_hom : ∀ {a b d : I} (f : a ⟶ b) (q : b ⟶ d) (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      coconeCompareHom c (f ≫ q) ⟨op U⟩ z =
        (coconeLegF c d ⟨op U⟩).map
            (((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
              (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) ≫
          coconeCompareHom c q ⟨op U⟩
            (((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)).hom.app ⟨op U⟩).toFunctor.obj z) ≫
          coconeCompareHom c f ⟨op U⟩ z := by
    intro a b d f q z
    have h := c.compare_comp f q
    rw [hD0_mapComp_hom f q] at h
    have h' := congrArg (fun (t : _ ⟶ _) => (t.as.app ⟨op U⟩).toNatTrans.app z) h
    change coconeCompareHom c (f ≫ q) ⟨op U⟩ z =
      (coconeLegF c d ⟨op U⟩).map
          (((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
            (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) ≫
        𝟙 _ ≫
        coconeCompareHom c q ⟨op U⟩
          (((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)).hom.app ⟨op U⟩).toFunctor.obj z) ≫
        coconeCompareHom c f ⟨op U⟩ z at h'
    rw [Category.id_comp] at h'
    exact h'
  have hcmp_comp_inv : ∀ {a b d : I} (f : a ⟶ b) (q : b ⟶ d) (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      coconeCompareInv c (f ≫ q) ⟨op U⟩ z =
        coconeCompareInv c f ⟨op U⟩ z ≫
          coconeCompareInv c q ⟨op U⟩
            (((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)).hom.app ⟨op U⟩).toFunctor.obj z) ≫
          (coconeLegF c d ⟨op U⟩).map
            (((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
              (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app z) := by
    intro a b d f q z
    have h1 := hcmp_inv_hom (f ≫ q) z
    rw [hcmp_comp_hom f q z] at h1
    have h3 := congrArg (fun α => α ≫
      coconeCompareInv c f ⟨op U⟩ z ≫
        coconeCompareInv c q ⟨op U⟩
          (((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)).hom.app ⟨op U⟩).toFunctor.obj z) ≫
        (coconeLegF c d ⟨op U⟩).map
          (((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
            (⟨q⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨d⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app z)) h1
    rw [Category.id_comp] at h3
    repeat rw [Category.assoc] at h3
    erw [Category.assoc] at h3
    rw [← Category.assoc (coconeCompareHom c f ⟨op U⟩ z), hcmp_hom_inv f z, Category.id_comp] at h3
    erw [← Category.assoc (coconeCompareHom c q ⟨op U⟩ _), hcmp_hom_inv q _, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, hD_mapComp_hom_inv f q z,
      CategoryTheory.Functor.map_id, Category.comp_id] at h3
    exact h3
  dsimp only [commonStageTransportRep]
  rw [commonStage_past_eq, hcmp_comp_inv r.fi p x, hcmp_comp_hom r.fj p y]
  have hnat :
      coconeCompareInv c p ⟨op U⟩
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj x) ≫
        (coconeLegF c m ⟨op U⟩).map
          (((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.map r.mor) =
      (coconeLegF c r.k ⟨op U⟩).map r.mor ≫
        coconeCompareInv c p ⟨op U⟩
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj y) :=
    (((c.compare p).inv.as.app ⟨op U⟩).toNatTrans.naturality r.mor).symm
  rw [CategoryTheory.Functor.map_comp]
  erw [CategoryTheory.Functor.map_comp]
  rw [Category.assoc, Category.assoc, Category.assoc]
  erw [Category.assoc]
  erw [← Category.assoc ((coconeLegF c m ⟨op U⟩).map
      (((D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
        (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app x)),
    ← CategoryTheory.Functor.map_comp, hD_mapComp_inv_hom r.fi p x,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc ((coconeLegF c m ⟨op U⟩).map
      (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
        (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app y)),
    ← CategoryTheory.Functor.map_comp, hD_mapComp_inv_hom r.fj p y,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc (coconeCompareInv c p ⟨op U⟩ _), hnat, Category.assoc,
    ← Category.assoc (coconeCompareInv c p ⟨op U⟩ _), hcmp_inv_hom p _, Category.id_comp]

private theorem commonStageTransportRep_agree
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
    (U : C) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {r s : ObjectwiseBicolimitHomRep J D U i j x y} (h : r.Agree s) :
    commonStageTransportRep c U r = commonStageTransportRep c U s := by
  rcases h with ⟨m, p, q', hfi, hfj, hmor⟩
  rw [← commonStageTransportRep_past c U r p, ← commonStageTransportRep_past c U s q']
  have hrep_congr : ∀ {f₁ f₂ : i ⟶ m} {g₁ g₂ : j ⟶ m}
      {α₁ : ((D.map (⟨f₁⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj x ⟶
        ((D.map (⟨g₁⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj y}
      {α₂ : ((D.map (⟨f₂⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj x ⟶
        ((D.map (⟨g₂⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj y},
      f₁ = f₂ → g₁ = g₂ → HEq α₁ α₂ →
      (⟨m, f₁, g₁, α₁⟩ : ObjectwiseBicolimitHomRep J D U i j x y) = ⟨m, f₂, g₂, α₂⟩ := by
    rintro f₁ _ g₁ _ α₁ α₂ rfl rfl h'
    cases eq_of_heq h'
    rfl
  rw [hrep_congr hfi hfj hmor]

private theorem commonStage_represents_eq_transportRep
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (q : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (compare_represents :
      ∀ {i j : I} (f : i ⟶ j) (U : C)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        let y := ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x
        Represents U i j x y
          ⟨j, f, 𝟙 j,
            ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.compare f).inv.as.app ⟨op U⟩).toNatTrans.app x ≫
            eqToHom (congrArg (fun F => F.obj x)
              (Cat.Hom.comp_toFunctor
                ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((q.leg j).app ⟨op U⟩))) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj j U y))))
    (represents_unique :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y),
        ∃! φ, Represents U i j x y r φ)
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ))
    (U : C) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
    (hr : Represents U i j x y r φ) :
    φ = eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj i U x)).symm ≫
      commonStageTransportRep q U r ≫
      eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj j U y)) := by
  have hLeg : ∀ (k : I) (z : (D.obj ⟨k⟩).val.obj ⟨op U⟩),
      (coconeLegF q k ⟨op U⟩).obj z = (objEquiv U).symm ⟨k, z⟩ :=
    fun k z => (Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj k U z)
  have hD_mapId_inv_hom : ∀ (k : I) (z : (D.obj ⟨k⟩).val.obj ⟨op U⟩),
      ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z ≫
        ((D.mapId ⟨k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ :=
    fun k z => congrArg (fun (m : _ ⟶ _) => (m.hom.as.app ⟨op U⟩).toNatTrans.app z)
      (D.mapId ⟨k⟩).inv_hom_id
  have hD_mapComp_inv_hom : ∀ {a b c : I} (f : a ⟶ b) (p : b ⟶ c)
      (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨p⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨c⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app z ≫
        ((D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
          (⟨p⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨c⟩)).hom.hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ :=
    fun {a b c} f p z => congrArg (fun (t : _ ⟶ _) => (t.hom.as.app ⟨op U⟩).toNatTrans.app z)
      (D.mapComp (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨b⟩)
        (⟨p⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨c⟩)).inv_hom_id
  have hpast_comp : ∀ {a b c k m : I}
      (f : a ⟶ k) (g : b ⟶ k) (h : c ⟶ k) (p : k ⟶ m)
      {x₀ : (D.obj ⟨a⟩).val.obj ⟨op U⟩} {y₀ : (D.obj ⟨b⟩).val.obj ⟨op U⟩}
      {z₀ : (D.obj ⟨c⟩).val.obj ⟨op U⟩}
      (α : ((D.map (⟨f⟩ : (⟨a⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj x₀ ⟶
        ((D.map (⟨g⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj y₀)
      (β : ((D.map (⟨g⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj y₀ ⟶
        ((D.map (⟨h⟩ : (⟨c⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom.app ⟨op U⟩).toFunctor.obj z₀),
      ObjectwiseBicolimitHomRep.past f g p α ≫ ObjectwiseBicolimitHomRep.past g h p β =
        ObjectwiseBicolimitHomRep.past f h p (α ≫ β) := by
    intro a b c k m f g h p x₀ y₀ z₀ α β
    rw [commonStage_past_eq, commonStage_past_eq, commonStage_past_eq]
    rw [Category.assoc]
    erw [Category.assoc]
    erw [← Category.assoc (((D.mapComp (⟨g⟩ : (⟨b⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)
          (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op U⟩).toNatTrans.app y₀),
      hD_mapComp_inv_hom g p y₀, Category.id_comp]
    erw [← Category.assoc (((D.map (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.map α),
      ← CategoryTheory.Functor.map_comp]
    rfl
  have hcmp_inv_hom : ∀ {a b : I} (f : a ⟶ b) (z : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      coconeCompareInv q f ⟨op U⟩ z ≫ coconeCompareHom q f ⟨op U⟩ z = 𝟙 _ :=
    fun f z => congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app z)
      (q.compare f).inv_hom_id
  let x' := ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj x
  let y' := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj y
  have h1 := compare_represents r.fi U x
  have h2 := stageIncl_map r.k U r.mor
  have h3 := compare_represents r.fj U y
  obtain ⟨tL, htLk, htLfi, htLfj, htLmor, htLrep⟩ :=
    comp_induced U i j r.k x y y' r
      ⟨r.k, r.fj, 𝟙 r.k, ((D.mapId ⟨r.k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y'⟩
      φ _ hr h3 r.k (𝟙 r.k) (𝟙 r.k) rfl
  obtain ⟨tR, htRk, htRfi, htRfj, htRmor, htRrep⟩ :=
    comp_induced U i r.k r.k x x' y'
      ⟨r.k, r.fi, 𝟙 r.k, ((D.mapId ⟨r.k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'⟩
      (.ofHom r.k r.mor)
      _ _ h1 h2 r.k (𝟙 r.k) (𝟙 r.k) rfl
  have ht_eq : tL = tR := by
    rcases tL with ⟨kL, fiL, fjL, morL⟩
    rcases tR with ⟨kR, fiR, fjR, morR⟩
    dsimp at htLk htLfi htLfj htLmor htRk htRfi htRfj htRmor
    subst htLk
    subst htRk
    cases eq_of_heq htLfi
    cases eq_of_heq htLfj
    cases eq_of_heq htRfi
    cases eq_of_heq htRfj
    have hmorL := eq_of_heq htLmor
    have hmorR := eq_of_heq htRmor
    congr 1
    rw [hmorL, hmorR]
    change _ ≫ 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ _
    dsimp only [ObjectwiseBicolimitHomRep.ofHom]
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _)).symm
    erw [hpast_comp r.fi r.fj (𝟙 r.k) (𝟙 r.k), hpast_comp r.fi (𝟙 r.k) (𝟙 r.k) (𝟙 r.k)]
    congr 1
    erw [← Category.assoc (((D.mapId ⟨r.k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'),
      hD_mapId_inv_hom r.k x', Category.id_comp]
    rfl
  rw [ht_eq] at htLrep
  have hcomp_eq := (represents_unique U i r.k x y' tR).unique htLrep htRrep
  change φ ≫ (eqToHom (hLeg j y).symm ≫ coconeCompareInv q r.fj ⟨op U⟩ y ≫
      𝟙 _ ≫ eqToHom (hLeg r.k y')) =
    (eqToHom (hLeg i x).symm ≫ coconeCompareInv q r.fi ⟨op U⟩ x ≫
      𝟙 _ ≫ eqToHom (hLeg r.k x')) ≫
    (eqToHom (hLeg r.k x').symm ≫ (coconeLegF q r.k ⟨op U⟩).map r.mor ≫
      eqToHom (hLeg r.k y')) at hcomp_eq
  rw [Category.id_comp, Category.id_comp] at hcomp_eq
  have hcancel := congrArg (fun α => α ≫ eqToHom (hLeg r.k y').symm ≫
    coconeCompareHom q r.fj ⟨op U⟩ y ≫ eqToHom (hLeg j y)) hcomp_eq
  dsimp only [commonStageTransportRep]
  repeat rw [Category.assoc] at hcancel
  rw [← Category.assoc (eqToHom (hLeg r.k y')), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Category.assoc (coconeCompareInv q r.fj ⟨op U⟩ y), hcmp_inv_hom r.fj y, Category.id_comp,
    eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← Category.assoc (eqToHom (hLeg r.k x')), eqToHom_trans, eqToHom_refl, Category.id_comp] at hcancel
  erw [Category.assoc, Category.assoc]
  exact hcancel

private noncomputable def commonStageInducedApp
    [IsFiltered I]
    {Q Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (q : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (represents_surjective :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        ∃ r, Represents U i j x y r φ)
    (represents_agree :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r s : ObjectwiseBicolimitHomRep J D U i j x y)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        Represents U i j x y r φ →
          (Represents U i j x y s φ ↔ r.Agree s))
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ))
    (U : C) : (Q.obj ⟨op U⟩) ⥤ (Y.obj ⟨op U⟩) where
  obj X := (coconeLegF c (objEquiv U X).1 ⟨op U⟩).obj (objEquiv U X).2
  map {X X'} φ :=
    commonStageTransportRep c U
      (Classical.choose (represents_surjective U (objEquiv U X).1 (objEquiv U X').1
        (objEquiv U X).2 (objEquiv U X').2
        (eqToHom ((objEquiv U).symm_apply_apply X) ≫ φ ≫
          eqToHom ((objEquiv U).symm_apply_apply X').symm)))
  map_id X := by
    have hD0_mapId_hom : ∀ (i : I),
        ((D.comp ((Bicategory.InducedBicategory.forget :
            StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
              (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).mapId ⟨i⟩).hom =
          (D.mapId ⟨i⟩).hom.hom := by
      intro i
      change Bicategory.InducedBicategory.forget.map₂ (D.mapId ⟨i⟩).hom ≫
        (Bicategory.InducedBicategory.forget.mapId (D.obj ⟨i⟩)).hom = _
      rw [Bicategory.InducedBicategory.forget_map₂, Bicategory.InducedBicategory.forget_mapId_hom]
      exact Category.comp_id _
    have hD_mapId_hom_inv : ∀ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
          ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
      fun i x => congrArg (fun (m : _ ⟶ _) => (m.hom.as.app ⟨op U⟩).toNatTrans.app x)
        (D.mapId ⟨i⟩).hom_inv_id
    have hD_mapId_inv_hom : ∀ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
          ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
      fun i x => congrArg (fun (m : _ ⟶ _) => (m.hom.as.app ⟨op U⟩).toNatTrans.app x)
        (D.mapId ⟨i⟩).inv_hom_id
    have hcmp_inv_hom : ∀ {a b : I} (f : a ⟶ b) (x : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
        coconeCompareInv c f ⟨op U⟩ x ≫ coconeCompareHom c f ⟨op U⟩ x = 𝟙 _ :=
      fun f x => congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x)
        (c.compare f).inv_hom_id
    have hcmp_id_hom : ∀ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        coconeCompareHom c (𝟙 i) ⟨op U⟩ x =
          (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
      intro i x
      have h := c.compare_id i
      rw [hD0_mapId_hom i] at h
      have h' := congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x) h
      change coconeCompareHom c (𝟙 i) ⟨op U⟩ x =
        (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
          𝟙 _ at h'
      rw [Category.comp_id] at h'
      exact h'
    have hcmp_id_inv : ∀ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        coconeCompareInv c (𝟙 i) ⟨op U⟩ x =
          (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
      intro i x
      have h1 := hcmp_inv_hom (𝟙 i) x
      rw [hcmp_id_hom i x] at h1
      have h3 := congrArg (fun α => α ≫ (coconeLegF c i ⟨op U⟩).map
        (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x)) h1
      erw [Category.assoc, ← CategoryTheory.Functor.map_comp, hD_mapId_hom_inv i x,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h3
      exact h3
    let i := (objEquiv U X).1
    let x := (objEquiv U X).2
    have hLeg_ix : (coconeLegF q i ⟨op U⟩).obj x = (objEquiv U).symm ⟨i, x⟩ :=
      (Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj i U x)
    have h1 := stageIncl_map i U (𝟙 x)
    change Represents U i i x x (.ofHom i (𝟙 x))
      (eqToHom hLeg_ix.symm ≫ (coconeLegF q i ⟨op U⟩).map (𝟙 x) ≫ eqToHom hLeg_ix) at h1
    have hφ_id :
        eqToHom ((objEquiv U).symm_apply_apply X) ≫ 𝟙 X ≫
          eqToHom ((objEquiv U).symm_apply_apply X).symm =
        eqToHom hLeg_ix.symm ≫ (coconeLegF q i ⟨op U⟩).map (𝟙 x) ≫ eqToHom hLeg_ix := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, eqToHom_trans,
        eqToHom_trans]
    rw [← hφ_id] at h1
    have hch := Classical.choose_spec (represents_surjective U i i x x
      (eqToHom ((objEquiv U).symm_apply_apply X) ≫ 𝟙 X ≫
        eqToHom ((objEquiv U).symm_apply_apply X).symm))
    have hEq := commonStageTransportRep_agree c U
      ((represents_agree U i i x x _ (.ofHom i (𝟙 x)) _ hch).mp h1)
    exact hEq.trans (by
      dsimp only [commonStageTransportRep, ObjectwiseBicolimitHomRep.ofHom]
      rw [hcmp_id_inv i x, hcmp_id_hom i x]
      erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      rw [← CategoryTheory.Functor.map_id]
      congr 1
      erw [Category.id_comp, Category.assoc,
        ← Category.assoc (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x),
        hD_mapId_inv_hom i x, Category.id_comp]
      rfl)
  map_comp {X X' X''} φ ψ := by
    have hcmp_hom_inv : ∀ {a b : I} (f : a ⟶ b) (x : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
        coconeCompareHom c f ⟨op U⟩ x ≫ coconeCompareInv c f ⟨op U⟩ x = 𝟙 _ :=
      fun f x => congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x)
        (c.compare f).hom_inv_id
    let p₁ := objEquiv U X
    let p₂ := objEquiv U X'
    let p₃ := objEquiv U X''
    let φ₁ : (objEquiv U).symm ⟨p₁.1, p₁.2⟩ ⟶ (objEquiv U).symm ⟨p₂.1, p₂.2⟩ :=
      eqToHom ((objEquiv U).symm_apply_apply X) ≫ φ ≫ eqToHom ((objEquiv U).symm_apply_apply X').symm
    let ψ₁ : (objEquiv U).symm ⟨p₂.1, p₂.2⟩ ⟶ (objEquiv U).symm ⟨p₃.1, p₃.2⟩ :=
      eqToHom ((objEquiv U).symm_apply_apply X') ≫ ψ ≫ eqToHom ((objEquiv U).symm_apply_apply X'').symm
    let r := Classical.choose (represents_surjective U p₁.1 p₂.1 p₁.2 p₂.2 φ₁)
    let s := Classical.choose (represents_surjective U p₂.1 p₃.1 p₂.2 p₃.2 ψ₁)
    have hr : Represents U p₁.1 p₂.1 p₁.2 p₂.2 r φ₁ :=
      Classical.choose_spec (represents_surjective U p₁.1 p₂.1 p₁.2 p₂.2 φ₁)
    have hs : Represents U p₂.1 p₃.1 p₂.2 p₃.2 s ψ₁ :=
      Classical.choose_spec (represents_surjective U p₂.1 p₃.1 p₂.2 p₃.2 ψ₁)
    let m₀ := IsFiltered.max r.k s.k
    let a₀ : r.k ⟶ m₀ := IsFiltered.leftToMax r.k s.k
    let b₀ : s.k ⟶ m₀ := IsFiltered.rightToMax r.k s.k
    let m := IsFiltered.coeq (r.fj ≫ a₀) (s.fi ≫ b₀)
    let em : m₀ ⟶ m := IsFiltered.coeqHom (r.fj ≫ a₀) (s.fi ≫ b₀)
    let pa : r.k ⟶ m := a₀ ≫ em
    let qb : s.k ⟶ m := b₀ ≫ em
    have hjoin : r.fj ≫ pa = s.fi ≫ qb := by
      dsimp only [pa, qb, em]
      rw [← Category.assoc, ← Category.assoc]
      exact IsFiltered.coeq_condition (r.fj ≫ a₀) (s.fi ≫ b₀)
    obtain ⟨t, htk, htfi, htfj, htmor, htrep⟩ :=
      comp_induced U p₁.1 p₂.1 p₃.1 p₁.2 p₂.2 p₃.2 r s φ₁ ψ₁ hr hs m pa qb hjoin
    have hcomp_pt :
        eqToHom ((objEquiv U).symm_apply_apply X) ≫ (φ ≫ ψ) ≫
          eqToHom ((objEquiv U).symm_apply_apply X'').symm = φ₁ ≫ ψ₁ := by
      dsimp only [φ₁, ψ₁]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom ((objEquiv U).symm_apply_apply X').symm), eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    have hch := Classical.choose_spec (represents_surjective U p₁.1 p₃.1 p₁.2 p₃.2
      (eqToHom ((objEquiv U).symm_apply_apply X) ≫ (φ ≫ ψ) ≫
        eqToHom ((objEquiv U).symm_apply_apply X'').symm))
    rw [← hcomp_pt] at htrep
    have hEq := commonStageTransportRep_agree c U
      ((represents_agree U p₁.1 p₃.1 p₁.2 p₃.2 _ t _ hch).mp htrep)
    refine hEq.trans ?_
    have ht_eq : t = ⟨m, r.fi ≫ pa, s.fj ≫ qb,
        ObjectwiseBicolimitHomRep.past r.fi r.fj pa r.mor ≫
          eqToHom (congrArg
            (fun e : p₂.1 ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj p₂.2) hjoin) ≫
          ObjectwiseBicolimitHomRep.past s.fi s.fj qb s.mor⟩ := by
      rcases t with ⟨kt, fit, fjt, mort⟩
      dsimp at htk htfi htfj htmor
      subst htk
      cases eq_of_heq htfi
      cases eq_of_heq htfj
      cases eq_of_heq htmor
      rfl
    rw [ht_eq, ← commonStageTransportRep_past c U r pa, ← commonStageTransportRep_past c U s qb]
    dsimp only [commonStageTransportRep]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hmid : ∀ {e₁ e₂ : p₂.1 ⟶ m} (he : e₁ = e₂),
        coconeCompareHom c e₁ ⟨op U⟩ p₂.2 ≫ coconeCompareInv c e₂ ⟨op U⟩ p₂.2 =
          (coconeLegF c m ⟨op U⟩).map
            (eqToHom (congrArg
              (fun e : p₂.1 ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj p₂.2) he)) := by
      rintro e₁ _ rfl
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
      exact hcmp_hom_inv e₁ p₂.2
    rw [← hmid hjoin]
    simp only [Category.assoc]

private theorem commonStageInducedApp_laws
    [IsFiltered I]
    {Q Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (q : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (compare_represents :
      ∀ {i j : I} (f : i ⟶ j) (U : C)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        let y := ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x
        Represents U i j x y
          ⟨j, f, 𝟙 j,
            ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.compare f).inv.as.app ⟨op U⟩).toNatTrans.app x ≫
            eqToHom (congrArg (fun F => F.obj x)
              (Cat.Hom.comp_toFunctor
                ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((q.leg j).app ⟨op U⟩))) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj j U y))))
    (represents_surjective :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        ∃ r, Represents U i j x y r φ)
    (represents_agree :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r s : ObjectwiseBicolimitHomRep J D U i j x y)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        Represents U i j x y r φ →
          (Represents U i j x y s φ ↔ r.Agree s))
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ)) :
    let Fapp := commonStageInducedApp q c objEquiv stageIncl_obj Represents
      represents_surjective represents_agree stageIncl_map comp_induced
    let hObj := fun (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) =>
      congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
        (coconeLegF c p.1 ⟨op U⟩).obj p.2) (stageIncl_obj i U x)
    (∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        (Fapp U).map ((coconeLegF q i ⟨op U⟩).map φ) =
          eqToHom (hObj i U x) ≫ (coconeLegF c i ⟨op U⟩).map φ ≫ eqToHom (hObj i U y).symm) ∧
    (∀ {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        (Fapp U).map (coconeCompareInv q f ⟨op U⟩ x) =
          eqToHom (hObj i U x) ≫ coconeCompareInv c f ⟨op U⟩ x ≫
            eqToHom (hObj j U (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x)).symm) ∧
    (∀ {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        (Fapp U).map (coconeCompareHom q f ⟨op U⟩ x) =
          eqToHom (hObj j U (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
            coconeCompareHom c f ⟨op U⟩ x ≫ eqToHom (hObj i U x).symm) := by
  intro Fapp hObj
  have hLeg : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      (coconeLegF q i ⟨op U⟩).obj x = (objEquiv U).symm ⟨i, x⟩ :=
    fun i U x => (Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj i U x)
  have hD0_mapId_hom : ∀ (i : I),
      ((D.comp ((Bicategory.InducedBicategory.forget :
          StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
            (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).mapId ⟨i⟩).hom =
        (D.mapId ⟨i⟩).hom.hom := by
    intro i
    change Bicategory.InducedBicategory.forget.map₂ (D.mapId ⟨i⟩).hom ≫
      (Bicategory.InducedBicategory.forget.mapId (D.obj ⟨i⟩)).hom = _
    rw [Bicategory.InducedBicategory.forget_map₂, Bicategory.InducedBicategory.forget_mapId_hom]
    exact Category.comp_id _
  have hD_mapId_hom_inv : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    fun i U x => congrArg (fun (m : _ ⟶ _) => (m.hom.as.app ⟨op U⟩).toNatTrans.app x)
      (D.mapId ⟨i⟩).hom_inv_id
  have hD_mapId_inv_hom : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    fun i U x => congrArg (fun (m : _ ⟶ _) => (m.hom.as.app ⟨op U⟩).toNatTrans.app x)
      (D.mapId ⟨i⟩).inv_hom_id
  have hcmp_hom_inv : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      coconeCompareHom d f ⟨op U⟩ x ≫ coconeCompareInv d f ⟨op U⟩ x = 𝟙 _ :=
    fun {_} d {_ _} f U x => congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x)
      (d.compare f).hom_inv_id
  have hcmp_inv_hom : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      coconeCompareInv d f ⟨op U⟩ x ≫ coconeCompareHom d f ⟨op U⟩ x = 𝟙 _ :=
    fun {_} d {_ _} f U x => congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x)
      (d.compare f).inv_hom_id
  have hcmp_id_hom : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      coconeCompareHom c (𝟙 i) ⟨op U⟩ x =
        (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
    intro i U x
    have h := c.compare_id i
    rw [hD0_mapId_hom i] at h
    have h' := congrArg (fun (m : _ ⟶ _) => (m.as.app ⟨op U⟩).toNatTrans.app x) h
    change coconeCompareHom c (𝟙 i) ⟨op U⟩ x =
      (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫ 𝟙 _ at h'
    rw [Category.comp_id] at h'
    exact h'
  have hcmp_id_inv : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      coconeCompareInv c (𝟙 i) ⟨op U⟩ x =
        (coconeLegF c i ⟨op U⟩).map (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
    intro i U x
    have h1 := hcmp_inv_hom c (𝟙 i) U x
    rw [hcmp_id_hom i U x] at h1
    have h3 := congrArg (fun α => α ≫ (coconeLegF c i ⟨op U⟩).map
      (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x)) h1
    erw [Category.assoc, ← CategoryTheory.Functor.map_comp, hD_mapId_hom_inv i U x,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h3
    exact h3
  have hFapp_map_rep : ∀ (U : C) {X X' : Q.obj ⟨op U⟩} {i j : I}
      {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
      (hX : objEquiv U X = ⟨i, x⟩) (hX' : objEquiv U X' = ⟨j, y⟩)
      (φ : X ⟶ X') (r : ObjectwiseBicolimitHomRep J D U i j x y),
      Represents U i j x y r
        (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr hX).symm ≫ φ ≫
          eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr hX')) →
      (Fapp U).map φ =
        eqToHom (congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
            (coconeLegF c p.1 ⟨op U⟩).obj p.2) hX) ≫
        commonStageTransportRep c U r ≫
        eqToHom (congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
            (coconeLegF c p.1 ⟨op U⟩).obj p.2) hX').symm := by
    intro U X X' i j x y hX hX' φ r hr
    have hcongr : ∀ {p₁ p₂ q₁ q₂ : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩}
        (hp : p₁ = p₂) (hq : q₁ = q₂)
        (ψ : (objEquiv U).symm p₁ ⟶ (objEquiv U).symm q₁)
        (r' : ObjectwiseBicolimitHomRep J D U p₂.1 q₂.1 p₂.2 q₂.2),
        Represents U p₂.1 q₂.1 p₂.2 q₂.2 r'
          (eqToHom (congrArg (objEquiv U).symm hp.symm) ≫ ψ ≫
            eqToHom (congrArg (objEquiv U).symm hq)) →
        commonStageTransportRep c U
            (Classical.choose (represents_surjective U p₁.1 q₁.1 p₁.2 q₁.2 ψ)) =
          eqToHom (congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
              (coconeLegF c p.1 ⟨op U⟩).obj p.2) hp) ≫
          commonStageTransportRep c U r' ≫
          eqToHom (congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
              (coconeLegF c p.1 ⟨op U⟩).obj p.2) hq).symm := by
      rintro p₁ _ q₁ _ rfl rfl ψ r' hr'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hr' ⊢
      have hch := Classical.choose_spec (represents_surjective U p₁.1 q₁.1 p₁.2 q₁.2 ψ)
      exact commonStageTransportRep_agree c U
        ((represents_agree U p₁.1 q₁.1 p₁.2 q₁.2 _ r' ψ hch).mp hr')
    refine hcongr hX hX' _ r ?_
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hr
  have hF_map_leg : ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
      (Fapp U).map ((coconeLegF q i ⟨op U⟩).map φ) =
        eqToHom (hObj i U x) ≫ (coconeLegF c i ⟨op U⟩).map φ ≫ eqToHom (hObj i U y).symm := by
    intro i U x y φ
    refine (hFapp_map_rep U (stageIncl_obj i U x) (stageIncl_obj i U y) _ (.ofHom i φ)
      (stageIncl_map i U φ)).trans ?_
    congr 1; congr 1
    dsimp only [commonStageTransportRep, ObjectwiseBicolimitHomRep.ofHom]
    rw [hcmp_id_inv i U x, hcmp_id_hom i U y]
    erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    erw [Category.assoc, Category.assoc,
      ← Category.assoc (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x),
      hD_mapId_inv_hom i U x, Category.id_comp,
      hD_mapId_inv_hom i U y, Category.comp_id]
  have hF_map_compare_inv : ∀ {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      (Fapp U).map (coconeCompareInv q f ⟨op U⟩ x) =
        eqToHom (hObj i U x) ≫ coconeCompareInv c f ⟨op U⟩ x ≫
          eqToHom (hObj j U (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x)).symm := by
    intro i j f U x
    let y := ((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x
    have hrep := compare_represents f U x
    change Represents U i j x y _
      (eqToHom (hLeg i U x).symm ≫ coconeCompareInv q f ⟨op U⟩ x ≫ 𝟙 _ ≫ eqToHom (hLeg j U y))
      at hrep
    rw [Category.id_comp] at hrep
    refine (hFapp_map_rep U (stageIncl_obj i U x) (stageIncl_obj j U y) _ _ hrep).trans ?_
    congr 1; congr 1
    dsimp only [commonStageTransportRep]
    rw [hcmp_id_hom j U y]
    erw [← CategoryTheory.Functor.map_comp, hD_mapId_inv_hom j U y,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hF_map_compare_hom : ∀ {i j : I} (f : i ⟶ j) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      (Fapp U).map (coconeCompareHom q f ⟨op U⟩ x) =
        eqToHom (hObj j U (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
          coconeCompareHom c f ⟨op U⟩ x ≫ eqToHom (hObj i U x).symm := by
    intro i j f U x
    let y := ((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app ⟨op U⟩).toFunctor.obj x
    have h1 :
        (Fapp U).map (coconeCompareInv q f ⟨op U⟩ x) ≫
          (Fapp U).map (coconeCompareHom q f ⟨op U⟩ x) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hcmp_inv_hom q f U x,
        CategoryTheory.Functor.map_id]
    rw [hF_map_compare_inv f U x] at h1
    have h2 := congrArg (fun α =>
      eqToHom (hObj j U y) ≫ coconeCompareHom c f ⟨op U⟩ x ≫
        eqToHom (hObj i U x).symm ≫ α) h1
    erw [Category.assoc, Category.assoc, Category.comp_id,
      ← Category.assoc (eqToHom (hObj i U x).symm), eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← Category.assoc (coconeCompareHom c f ⟨op U⟩ x),
      hcmp_hom_inv c f U x, Category.id_comp,
      ← Category.assoc (eqToHom (hObj j U y)), eqToHom_trans, eqToHom_refl,
      Category.id_comp] at h2
    exact h2
  exact ⟨hF_map_leg, hF_map_compare_inv, hF_map_compare_hom⟩

private theorem commonStage_bicolimit_exists
    [IsFiltered I]
    {Q Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (q : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (c : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Y)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (compare_represents :
      ∀ {i j : I} (f : i ⟶ j) (U : C)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        let y := ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x
        Represents U i j x y
          ⟨j, f, 𝟙 j,
            ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.compare f).inv.as.app ⟨op U⟩).toNatTrans.app x ≫
            eqToHom (congrArg (fun F => F.obj x)
              (Cat.Hom.comp_toFunctor
                ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((q.leg j).app ⟨op U⟩))) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj j U y))))
    (represents_surjective :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        ∃ r, Represents U i j x y r φ)
    (represents_agree :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r s : ObjectwiseBicolimitHomRep J D U i j x y)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        Represents U i j x y r φ →
          (Represents U i j x y s φ ↔ r.Agree s))
    (represents_unique :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y),
        ∃! φ, Represents U i j x y r φ)
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ)) :
    ∃ F : Q ⟶ Y, ∃ e : ∀ i : I, q.leg i ≫ F ≅ c.leg i,
      ∀ (i j : I) (a : i ⟶ j),
        (q.compare a).hom ▷ F ≫ (e i).hom =
          (α_ ((D.comp ((Bicategory.InducedBicategory.forget :
            StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
              (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩) (q.leg j) F).hom ≫
            (D.comp ((Bicategory.InducedBicategory.forget :
              StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
                (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩ ◁ (e j).hom ≫
            (c.compare a).hom := by
  let Fapp : ∀ U : C, (Q.obj ⟨op U⟩) ⥤ (Y.obj ⟨op U⟩) :=
    commonStageInducedApp q c objEquiv stageIncl_obj Represents represents_surjective
      represents_agree stageIncl_map comp_induced
  have hLeg : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      (coconeLegF q i ⟨op U⟩).obj x = (objEquiv U).symm ⟨i, x⟩ :=
    fun i U x => (Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj i U x)
  have hObj : ∀ (i : I) (a : LocallyDiscrete Cᵒᵖ) (x : (D.obj ⟨i⟩).val.obj a),
      (Fapp a.as.unop).obj ((coconeLegF q i a).obj x) = (coconeLegF c i a).obj x := by
    rintro i ⟨⟨U⟩⟩ x
    exact congrArg (fun p : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩ =>
      (coconeLegF c p.1 ⟨op U⟩).obj p.2) (stageIncl_obj i U x)
  have hcmp_hom_inv : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ) (x : (D.obj ⟨i⟩).val.obj a),
      coconeCompareHom d f a x ≫ coconeCompareInv d f a x = 𝟙 _ :=
    fun {_} d {_ _} f a x => congrArg (fun (m : _ ⟶ _) => (m.as.app a).toNatTrans.app x)
      (d.compare f).hom_inv_id
  have hcmp_inv_hom : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ) (x : (D.obj ⟨i⟩).val.obj a),
      coconeCompareInv d f a x ≫ coconeCompareHom d f a x = 𝟙 _ :=
    fun {_} d {_ _} f a x => congrArg (fun (m : _ ⟶ _) => (m.as.app a).toNatTrans.app x)
      (d.compare f).inv_hom_id
  have hnat_hom_inv : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      (i : I) {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : (D.obj ⟨i⟩).val.obj a),
      coconeLegNatHom d i f x ≫ coconeLegNatInv d i f x = 𝟙 _ :=
    fun {_} d i {_ _} f x => Cat.Hom.hom_inv_id_toNatTrans_app ((d.leg i).naturality f) x
  have hnat_inv_hom : ∀ {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
      (d : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Z)
      (i : I) {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : (D.obj ⟨i⟩).val.obj a),
      coconeLegNatInv d i f x ≫ coconeLegNatHom d i f x = 𝟙 _ :=
    fun {_} d i {_ _} f x => Cat.Hom.inv_hom_id_toNatTrans_app ((d.leg i).naturality f) x
  obtain ⟨hF_map_leg_U, hF_map_compare_inv_U, hF_map_compare_hom_U⟩ :=
    commonStageInducedApp_laws q c objEquiv stageIncl_obj Represents compare_represents
      represents_surjective represents_agree stageIncl_map comp_induced
  have hF_map_leg : ∀ (i : I) (a : LocallyDiscrete Cᵒᵖ)
      {x y : (D.obj ⟨i⟩).val.obj a} (φ : x ⟶ y),
      (Fapp a.as.unop).map ((coconeLegF q i a).map φ) =
        eqToHom (hObj i a x) ≫ (coconeLegF c i a).map φ ≫ eqToHom (hObj i a y).symm :=
    fun i ⟨⟨U⟩⟩ _ _ φ => hF_map_leg_U i U φ
  have hF_map_compare_inv : ∀ {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      (Fapp a.as.unop).map (coconeCompareInv q f a x) =
        eqToHom (hObj i a x) ≫ coconeCompareInv c f a x ≫
          eqToHom (hObj j a (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x)).symm :=
    fun f ⟨⟨U⟩⟩ x => hF_map_compare_inv_U f U x
  have hF_map_compare_hom : ∀ {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      (Fapp a.as.unop).map (coconeCompareHom q f a x) =
        eqToHom (hObj j a (((D.map (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x)) ≫
          coconeCompareHom c f a x ≫ eqToHom (hObj i a x).symm :=
    fun f ⟨⟨U⟩⟩ x => hF_map_compare_hom_U f U x
  let F_nat_hom_pt : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      (x : (D.obj ⟨i⟩).val.obj a),
      (Fapp b.as.unop).obj ((Q.map f).toFunctor.obj ((coconeLegF q i a).obj x)) ⟶
        (Y.map f).toFunctor.obj ((Fapp a.as.unop).obj ((coconeLegF q i a).obj x)) :=
    fun {a b} f i x =>
      (Fapp b.as.unop).map (coconeLegNatInv q i f x) ≫
        eqToHom (hObj i b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x)) ≫
        coconeLegNatHom c i f x ≫
        (Y.map f).toFunctor.map (eqToHom (hObj i a x).symm)
  let F_nat_inv_pt : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      (x : (D.obj ⟨i⟩).val.obj a),
      (Y.map f).toFunctor.obj ((Fapp a.as.unop).obj ((coconeLegF q i a).obj x)) ⟶
        (Fapp b.as.unop).obj ((Q.map f).toFunctor.obj ((coconeLegF q i a).obj x)) :=
    fun {a b} f i x =>
      (Y.map f).toFunctor.map (eqToHom (hObj i a x)) ≫
        coconeLegNatInv c i f x ≫
        eqToHom (hObj i b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x)).symm ≫
        (Fapp b.as.unop).map (coconeLegNatHom q i f x)
  have hF_nat_hom_inv_pt : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      (x : (D.obj ⟨i⟩).val.obj a),
      F_nat_hom_pt f i x ≫ F_nat_inv_pt f i x = 𝟙 _ := by
    intro a b f i x
    dsimp only [F_nat_hom_pt, F_nat_inv_pt]
    simp only [Category.assoc]
    rw [← Category.assoc ((Y.map f).toFunctor.map (eqToHom (hObj i a x).symm)),
      ← CategoryTheory.Functor.map_comp (Y.map f).toFunctor (eqToHom (hObj i a x).symm),
      eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc (coconeLegNatHom c i f x), hnat_hom_inv c i f x, Category.id_comp]
    rw [← Category.assoc (eqToHom (hObj i b _)), eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp, hnat_inv_hom q i f x, CategoryTheory.Functor.map_id]
  have hF_nat_inv_hom_pt : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      (x : (D.obj ⟨i⟩).val.obj a),
      F_nat_inv_pt f i x ≫ F_nat_hom_pt f i x = 𝟙 _ := by
    intro a b f i x
    dsimp only [F_nat_hom_pt, F_nat_inv_pt]
    simp only [Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map (coconeLegNatHom q i f x)),
      ← CategoryTheory.Functor.map_comp, hnat_hom_inv q i f x,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc (eqToHom (hObj i b _).symm), eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (coconeLegNatInv c i f x), hnat_inv_hom c i f x, Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id]
  let F_nat_hom_app : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (X : Q.obj a),
      (Fapp b.as.unop).obj ((Q.map f).toFunctor.obj X) ⟶
        (Y.map f).toFunctor.obj ((Fapp a.as.unop).obj X) :=
    fun {a b} f X =>
      let p := objEquiv a.as.unop X
      let h : (coconeLegF q p.1 a).obj p.2 = X :=
        (hLeg p.1 a.as.unop p.2).trans ((objEquiv a.as.unop).symm_apply_apply X)
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map (eqToHom h.symm)) ≫
        F_nat_hom_pt f p.1 p.2 ≫
        (Y.map f).toFunctor.map ((Fapp a.as.unop).map (eqToHom h))
  let F_nat_inv_app : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (X : Q.obj a),
      (Y.map f).toFunctor.obj ((Fapp a.as.unop).obj X) ⟶
        (Fapp b.as.unop).obj ((Q.map f).toFunctor.obj X) :=
    fun {a b} f X =>
      let p := objEquiv a.as.unop X
      let h : (coconeLegF q p.1 a).obj p.2 = X :=
        (hLeg p.1 a.as.unop p.2).trans ((objEquiv a.as.unop).symm_apply_apply X)
      (Y.map f).toFunctor.map ((Fapp a.as.unop).map (eqToHom h.symm)) ≫
        F_nat_inv_pt f p.1 p.2 ≫
        (Fapp b.as.unop).map ((Q.map f).toFunctor.map (eqToHom h))
  have hF_nat_hom_inv_app : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (Z : Q.obj a),
      F_nat_hom_app f Z ≫ F_nat_inv_app f Z = 𝟙 _ := by
    intro a b f Z
    dsimp only [F_nat_hom_app, F_nat_inv_app]
    simp only [Category.assoc]
    rw [← Category.assoc ((Y.map f).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc (F_nat_hom_pt f _ _), hF_nat_hom_inv_pt, Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hF_nat_inv_hom_app : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (Z : Q.obj a),
      F_nat_inv_app f Z ≫ F_nat_hom_app f Z = 𝟙 _ := by
    intro a b f Z
    dsimp only [F_nat_hom_app, F_nat_inv_app]
    simp only [Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map _), ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc (F_nat_inv_pt f _ _), hF_nat_inv_hom_pt, Category.id_comp]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hF_nat_hom_at_leg : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      (x : (D.obj ⟨i⟩).val.obj a),
      F_nat_hom_app f ((coconeLegF q i a).obj x) = F_nat_hom_pt f i x := by
    rintro ⟨⟨U⟩⟩ b f i x
    have hcongr : ∀ {p₁ p₂ : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩} (hp : p₁ = p₂)
        (h₁ : (coconeLegF q p₁.1 ⟨op U⟩).obj p₁.2 = (coconeLegF q p₂.1 ⟨op U⟩).obj p₂.2),
        (Fapp b.as.unop).map ((Q.map f).toFunctor.map (eqToHom h₁.symm)) ≫
          F_nat_hom_pt f p₁.1 p₁.2 ≫
          (Y.map f).toFunctor.map ((Fapp U).map (eqToHom h₁)) =
        F_nat_hom_pt f p₂.1 p₂.2 := by
      rintro p₁ _ rfl h₁
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hcongr (stageIncl_obj i U x) _
  have hF_nat_naturality_leg : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (i : I)
      {x y : (D.obj ⟨i⟩).val.obj a} (φ : x ⟶ y),
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map ((coconeLegF q i a).map φ)) ≫
          F_nat_hom_pt f i y =
        F_nat_hom_pt f i x ≫
          (Y.map f).toFunctor.map ((Fapp a.as.unop).map ((coconeLegF q i a).map φ)) := by
    intro a b f i x y φ
    dsimp only [F_nat_hom_pt]
    rw [hF_map_leg i a φ]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hqnat :
        (Q.map f).toFunctor.map ((coconeLegF q i a).map φ) ≫ coconeLegNatInv q i f y =
          coconeLegNatInv q i f x ≫
            (coconeLegF q i b).map (((D.obj ⟨i⟩).val.map f).toFunctor.map φ) :=
      ((q.leg i).naturality f).inv.toNatTrans.naturality φ
    have hcnat :
        (coconeLegF c i b).map (((D.obj ⟨i⟩).val.map f).toFunctor.map φ) ≫
            coconeLegNatHom c i f y =
          coconeLegNatHom c i f x ≫ (Y.map f).toFunctor.map ((coconeLegF c i a).map φ) :=
      ((c.leg i).naturality f).hom.toNatTrans.naturality φ
    rw [← Category.assoc ((Fapp b.as.unop).map _), ← CategoryTheory.Functor.map_comp, hqnat,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map ((coconeLegF q i b).map _)), hF_map_leg i b _]
    repeat rw [Category.assoc]
    rw [← Category.assoc (eqToHom (hObj i b _).symm), eqToHom_trans, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc ((coconeLegF c i b).map _), hcnat, Category.assoc]
    rw [← Category.assoc ((Y.map f).toFunctor.map (eqToHom (hObj i a x).symm)),
      ← CategoryTheory.Functor.map_comp (Y.map f).toFunctor (eqToHom (hObj i a x).symm),
      eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hF_nat_naturality_compare_hom : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
      {i j : I} (g : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj a),
      let y := ((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map (coconeCompareHom q g a x)) ≫
          F_nat_hom_pt f i x =
        F_nat_hom_pt f j y ≫
          (Y.map f).toFunctor.map ((Fapp a.as.unop).map (coconeCompareHom q g a x)) := by
    intro a b f i j g x y
    dsimp only [F_nat_hom_pt]
    rw [hF_map_compare_hom g a x]
    have hqmod :
        coconeCompareHom q g b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) ≫
            coconeLegNatHom q i f x =
          (coconeLegF q j b).map
              (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).hom.toNatTrans.app x) ≫
            coconeLegNatHom q j f y ≫
            (Q.map f).toFunctor.map (coconeCompareHom q g a x) := by
      have hm := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app x)
        ((q.compare g).hom.as.naturality f)
      change coconeCompareHom q g b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) ≫
            coconeLegNatHom q i f x =
          (𝟙 _ ≫ (coconeLegF q j b).map
              (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ coconeLegNatHom q j f y ≫ 𝟙 _) ≫
            (Q.map f).toFunctor.map (coconeCompareHom q g a x) at hm
      simp only [Category.id_comp, Category.comp_id, Category.assoc] at hm
      exact hm
    have hqmod' :
        (Q.map f).toFunctor.map (coconeCompareHom q g a x) ≫ coconeLegNatInv q i f x =
          coconeLegNatInv q j f y ≫
            (coconeLegF q j b).map
              (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).inv.toNatTrans.app x) ≫
            coconeCompareHom q g b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) := by
      have h1 := congrArg (fun α =>
        coconeLegNatInv q j f y ≫
          (coconeLegF q j b).map
            (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).inv.toNatTrans.app x) ≫
          α ≫ coconeLegNatInv q i f x) hqmod
      simp only [Category.assoc] at h1
      rw [hnat_hom_inv q i f x, Category.comp_id,
        ← Category.assoc ((coconeLegF q j b).map _), ← CategoryTheory.Functor.map_comp,
        Cat.Hom.inv_hom_id_toNatTrans_app] at h1
      erw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
      conv_rhs at h1 =>
        rw [← Category.assoc (coconeLegNatInv q j f y), hnat_inv_hom q j f y, Category.id_comp]
      exact h1.symm
    have hcmod :
        coconeCompareHom c g b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) ≫
            coconeLegNatHom c i f x =
          (coconeLegF c j b).map
              (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).hom.toNatTrans.app x) ≫
            coconeLegNatHom c j f y ≫
            (Y.map f).toFunctor.map (coconeCompareHom c g a x) := by
      have hm := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app x)
        ((c.compare g).hom.as.naturality f)
      change coconeCompareHom c g b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x) ≫
            coconeLegNatHom c i f x =
          (𝟙 _ ≫ (coconeLegF c j b).map
              (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.naturality f).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ coconeLegNatHom c j f y ≫ 𝟙 _) ≫
            (Y.map f).toFunctor.map (coconeCompareHom c g a x) at hm
      simp only [Category.id_comp, Category.comp_id, Category.assoc] at hm
      exact hm
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map _), ← CategoryTheory.Functor.map_comp, hqmod',
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      hF_map_leg j b _, hF_map_compare_hom g b _]
    repeat rw [Category.assoc]
    rw [← Category.assoc (eqToHom (hObj j b _).symm), eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← Category.assoc (eqToHom (hObj i b _).symm), eqToHom_trans,
      eqToHom_refl, Category.id_comp, ← Category.assoc (coconeCompareHom c g b _), hcmod]
    repeat rw [Category.assoc]
    rw [← Category.assoc ((coconeLegF c j b).map _), ← CategoryTheory.Functor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc ((Y.map f).toFunctor.map (eqToHom (hObj j a y).symm)),
      ← CategoryTheory.Functor.map_comp (Y.map f).toFunctor (eqToHom (hObj j a y).symm),
      eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hF_nat_naturality_compare_inv : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
      {i j : I} (g : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj a),
      let y := ((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map (coconeCompareInv q g a x)) ≫
          F_nat_hom_pt f j y =
        F_nat_hom_pt f i x ≫
          (Y.map f).toFunctor.map ((Fapp a.as.unop).map (coconeCompareInv q g a x)) := by
    intro a b f i j g x y
    have hh := hF_nat_naturality_compare_hom f g x
    have h1 := congrArg (fun α =>
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map (coconeCompareInv q g a x)) ≫ α ≫
        (Y.map f).toFunctor.map ((Fapp a.as.unop).map (coconeCompareInv q g a x))) hh
    dsimp only at h1
    simp only [Category.assoc] at h1
    rw [← Category.assoc ((Fapp b.as.unop).map _), ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, hcmp_inv_hom q g a x,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      hcmp_hom_inv q g a x, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id] at h1
    exact h1.symm
  have hF_nat_naturality : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
      {X X' : Q.obj a} (φ : X ⟶ X'),
      (Fapp b.as.unop).map ((Q.map f).toFunctor.map φ) ≫ F_nat_hom_app f X' =
        F_nat_hom_app f X ≫ (Y.map f).toFunctor.map ((Fapp a.as.unop).map φ) := by
    rintro ⟨⟨U⟩⟩ b f X X' φ
    let p := objEquiv U X
    let p' := objEquiv U X'
    let hX_eq : (objEquiv U).symm ⟨p.1, p.2⟩ = X := (objEquiv U).symm_apply_apply X
    let hX'_eq : (objEquiv U).symm ⟨p'.1, p'.2⟩ = X' := (objEquiv U).symm_apply_apply X'
    let φ_pt : (objEquiv U).symm ⟨p.1, p.2⟩ ⟶ (objEquiv U).symm ⟨p'.1, p'.2⟩ :=
      eqToHom hX_eq ≫ φ ≫ eqToHom hX'_eq.symm
    obtain ⟨r, hr⟩ := represents_surjective U p.1 p'.1 p.2 p'.2 φ_pt
    have hφ_eq : φ =
        eqToHom ((hLeg p.1 U p.2).trans hX_eq).symm ≫
        commonStageTransportRep q U r ≫
        eqToHom ((hLeg p'.1 U p'.2).trans hX'_eq) := by
      have hrep := commonStage_represents_eq_transportRep q objEquiv stageIncl_obj Represents
        compare_represents represents_unique stageIncl_map comp_induced U r φ_pt hr
      have h1 := congrArg (fun α => eqToHom hX_eq.symm ≫ α ≫ eqToHom hX'_eq) hrep
      dsimp only [φ_pt] at h1
      simp only [Category.assoc] at h1
      rw [← Category.assoc (eqToHom hX_eq.symm), eqToHom_trans, eqToHom_refl, Category.id_comp,
        eqToHom_trans, eqToHom_refl, Category.comp_id,
        ← Category.assoc (eqToHom hX_eq.symm), eqToHom_trans] at h1
      erw [Category.assoc] at h1
      rw [eqToHom_trans] at h1
      exact h1
    dsimp only [F_nat_hom_app]
    rw [hφ_eq]
    dsimp only [commonStageTransportRep]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map ((Q.map f).toFunctor.map
          (eqToHom ((hLeg p'.1 U p'.2).trans ((objEquiv U).symm_apply_apply X'))))),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rw [← Category.assoc ((Y.map f).toFunctor.map ((Fapp U).map
          (eqToHom ((hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X))))),
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rw [← Category.assoc ((Fapp b.as.unop).map ((Q.map f).toFunctor.map
          (coconeCompareHom q r.fj ⟨op U⟩ p'.2))),
      hF_nat_naturality_compare_hom f r.fj p'.2, Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map ((Q.map f).toFunctor.map
          ((coconeLegF q r.k ⟨op U⟩).map r.mor))),
      hF_nat_naturality_leg f r.k r.mor, Category.assoc]
    rw [← Category.assoc ((Fapp b.as.unop).map ((Q.map f).toFunctor.map
          (coconeCompareInv q r.fi ⟨op U⟩ p.2))),
      hF_nat_naturality_compare_inv f r.fi p.2, Category.assoc]
  let F_nat_iso : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (Q.map f ≫ (Fapp b.as.unop).toCatHom) ≅ ((Fapp a.as.unop).toCatHom ≫ Y.map f) :=
    fun {a b} f =>
      Cat.Hom.isoMk
        { hom :=
            { app := F_nat_hom_app f
              naturality := fun {X X'} φ => hF_nat_naturality f φ }
          inv :=
            { app := F_nat_inv_app f
              naturality := fun {X X'} φ => by
                symm
                change F_nat_inv_app f X ≫ (Fapp b.as.unop).map ((Q.map f).toFunctor.map φ) =
                  (Y.map f).toFunctor.map ((Fapp a.as.unop).map φ) ≫ F_nat_inv_app f X'
                calc
                  F_nat_inv_app f X ≫ (Fapp b.as.unop).map ((Q.map f).toFunctor.map φ)
                      = F_nat_inv_app f X ≫ (Fapp b.as.unop).map ((Q.map f).toFunctor.map φ) ≫
                          (F_nat_hom_app f X' ≫ F_nat_inv_app f X') := by
                        rw [hF_nat_hom_inv_app f X', Category.comp_id]
                  _ = F_nat_inv_app f X ≫
                        ((Fapp b.as.unop).map ((Q.map f).toFunctor.map φ) ≫ F_nat_hom_app f X') ≫
                        F_nat_inv_app f X' := by
                        rw [← Category.assoc ((Fapp b.as.unop).map ((Q.map f).toFunctor.map φ))]
                  _ = F_nat_inv_app f X ≫
                        (F_nat_hom_app f X ≫ (Y.map f).toFunctor.map ((Fapp a.as.unop).map φ)) ≫
                        F_nat_inv_app f X' := by
                        rw [hF_nat_naturality f φ]
                  _ = (F_nat_inv_app f X ≫ F_nat_hom_app f X) ≫
                        (Y.map f).toFunctor.map ((Fapp a.as.unop).map φ) ≫ F_nat_inv_app f X' := by
                        rw [Category.assoc (F_nat_hom_app f X), ← Category.assoc (F_nat_inv_app f X)]
                  _ = (Y.map f).toFunctor.map ((Fapp a.as.unop).map φ) ≫ F_nat_inv_app f X' := by
                        rw [hF_nat_inv_hom_app f X, Category.id_comp] }
          hom_inv_id := by ext Z; exact hF_nat_hom_inv_app f Z
          inv_hom_id := by ext Z; exact hF_nat_inv_hom_app f Z }
  let F : Q ⟶ Y :=
    { app := fun a => (Fapp a.as.unop).toCatHom
      naturality := fun {a b} f => F_nat_iso f
      naturality_naturality := fun {a b} {f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        have hη : η = 𝟙 f := Subsingleton.elim _ _
        subst hη
        simp
      naturality_id := fun a => by
        rcases a with ⟨⟨U⟩⟩
        ext X
        let p := objEquiv U X
        let hX : (coconeLegF q p.1 ⟨op U⟩).obj p.2 = X :=
          (hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X)
        have hq_id :
            coconeLegNatHom q p.1 (𝟙 ⟨op U⟩) p.2 ≫
                (Q.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
              (coconeLegF q p.1 ⟨op U⟩).map
                (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2) := by
          have hh := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app p.2)
            ((q.leg p.1).naturality_id ⟨op U⟩)
          change coconeLegNatHom q p.1 (𝟙 ⟨op U⟩) p.2 ≫
              (Q.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
            (coconeLegF q p.1 ⟨op U⟩).map
              (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2) ≫ 𝟙 _ ≫ 𝟙 _ at hh
          simp only [Category.comp_id] at hh
          exact hh
        have hq_id' :
            coconeLegNatInv q p.1 (𝟙 ⟨op U⟩) p.2 ≫
                (coconeLegF q p.1 ⟨op U⟩).map
                  (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2) =
              (Q.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) := by
          rw [← hq_id, ← Category.assoc, hnat_inv_hom q p.1 (𝟙 ⟨op U⟩) p.2, Category.id_comp]
        have hc_id :
            coconeLegNatHom c p.1 (𝟙 ⟨op U⟩) p.2 ≫
                (Y.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) =
              (coconeLegF c p.1 ⟨op U⟩).map
                (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2) := by
          have hh := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app p.2)
            ((c.leg p.1).naturality_id ⟨op U⟩)
          change coconeLegNatHom c p.1 (𝟙 ⟨op U⟩) p.2 ≫
              (Y.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) =
            (coconeLegF c p.1 ⟨op U⟩).map
              (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2) ≫ 𝟙 _ ≫ 𝟙 _ at hh
          simp only [Category.comp_id] at hh
          exact hh
        have hQnat :
            (Q.map (𝟙 ⟨op U⟩)).toFunctor.map (eqToHom hX.symm) ≫
                (Q.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
              (Q.mapId ⟨op U⟩).hom.toNatTrans.app X ≫ eqToHom hX.symm :=
          (Q.mapId ⟨op U⟩).hom.toNatTrans.naturality (eqToHom hX.symm)
        have hYnat :
            (Y.map (𝟙 ⟨op U⟩)).toFunctor.map ((Fapp U).map (eqToHom hX)) ≫
                (Y.mapId ⟨op U⟩).hom.toNatTrans.app ((Fapp U).obj X) =
              (Y.mapId ⟨op U⟩).hom.toNatTrans.app
                  ((Fapp U).obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) ≫
                (Fapp U).map (eqToHom hX) :=
          (Y.mapId ⟨op U⟩).hom.toNatTrans.naturality ((Fapp U).map (eqToHom hX))
        have hYnat2 :
            (Y.map (𝟙 ⟨op U⟩)).toFunctor.map (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm) ≫
                (Y.mapId ⟨op U⟩).hom.toNatTrans.app
                  ((Fapp U).obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) =
              (Y.mapId ⟨op U⟩).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) ≫
                eqToHom (hObj p.1 ⟨op U⟩ p.2).symm :=
          (Y.mapId ⟨op U⟩).hom.toNatTrans.naturality (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm)
        change F_nat_hom_app (𝟙 ⟨op U⟩) X ≫
            (Y.mapId ⟨op U⟩).hom.toNatTrans.app ((Fapp U).obj X) =
          (Fapp U).map ((Q.mapId ⟨op U⟩).hom.toNatTrans.app X) ≫ 𝟙 _ ≫ 𝟙 _
        simp only [Category.comp_id]
        dsimp only [F_nat_hom_app, F_nat_hom_pt]
        simp only [Category.assoc]
        rw [hYnat, ← Category.assoc ((Y.map (𝟙 ⟨op U⟩)).toFunctor.map (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm)),
          hYnat2, Category.assoc]
        rw [← Category.assoc (coconeLegNatHom c p.1 (𝟙 ⟨op U⟩) p.2), hc_id]
        have hleg_id := hF_map_leg p.1 ⟨op U⟩
          (((D.obj ⟨p.1⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app p.2)
        rw [← Category.assoc ((coconeLegF c p.1 ⟨op U⟩).map _),
          ← Category.assoc (eqToHom (hObj p.1 ⟨op U⟩ _)), ← hleg_id]
        rw [← Category.assoc ((Fapp U).map (coconeLegNatInv q p.1 (𝟙 ⟨op U⟩) p.2)),
          ← CategoryTheory.Functor.map_comp, hq_id']
        rw [← Category.assoc ((Fapp U).map ((Q.map (𝟙 ⟨op U⟩)).toFunctor.map (eqToHom hX.symm))),
          ← CategoryTheory.Functor.map_comp, hQnat, CategoryTheory.Functor.map_comp,
          Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.comp_id]
      naturality_comp := fun {a b d} f g => by
        rcases a with ⟨⟨U⟩⟩
        rcases b with ⟨⟨V⟩⟩
        rcases d with ⟨⟨W⟩⟩
        ext X
        let p := objEquiv U X
        let hX : (coconeLegF q p.1 ⟨op U⟩).obj p.2 = X :=
          (hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X)
        have hq_comp :
            coconeLegNatHom q p.1 (f ≫ g) p.2 ≫
                (Q.mapComp f g).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
              (coconeLegF q p.1 ⟨op W⟩).map
                  (((D.obj ⟨p.1⟩).val.mapComp f g).hom.toNatTrans.app p.2) ≫
                coconeLegNatHom q p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                (Q.map g).toFunctor.map (coconeLegNatHom q p.1 f p.2) := by
          have hh := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app p.2)
            ((q.leg p.1).naturality_comp f g)
          change coconeLegNatHom q p.1 (f ≫ g) p.2 ≫
              (Q.mapComp f g).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
            (coconeLegF q p.1 ⟨op W⟩).map
                (((D.obj ⟨p.1⟩).val.mapComp f g).hom.toNatTrans.app p.2) ≫
              𝟙 _ ≫
              coconeLegNatHom q p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
              𝟙 _ ≫
              (Q.map g).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫ 𝟙 _ at hh
          simp only [Category.id_comp, Category.comp_id] at hh
          exact hh
        have hq_comp' :
            (Q.mapComp f g).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫
                (Q.map g).toFunctor.map (coconeLegNatInv q p.1 f p.2) ≫
                coconeLegNatInv q p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                (coconeLegF q p.1 ⟨op W⟩).map
                  (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2) =
              coconeLegNatInv q p.1 (f ≫ g) p.2 := by
          have h1 := congrArg (fun α =>
            coconeLegNatInv q p.1 (f ≫ g) p.2 ≫ α ≫
              (Q.map g).toFunctor.map (coconeLegNatInv q p.1 f p.2) ≫
              coconeLegNatInv q p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
              (coconeLegF q p.1 ⟨op W⟩).map
                (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2)) hq_comp
          simp only [Category.assoc] at h1
          rw [← Category.assoc (coconeLegNatInv q p.1 (f ≫ g) p.2),
            hnat_inv_hom q p.1 (f ≫ g) p.2, Category.id_comp,
            ← Category.assoc ((Q.map g).toFunctor.map (coconeLegNatHom q p.1 f p.2)),
            ← CategoryTheory.Functor.map_comp, hnat_hom_inv q p.1 f p.2,
            CategoryTheory.Functor.map_id, Category.id_comp,
            ← Category.assoc (coconeLegNatHom q p.1 g _), hnat_hom_inv q p.1 g _,
            Category.id_comp,
            ← CategoryTheory.Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
            CategoryTheory.Functor.map_id, Category.comp_id] at h1
          exact h1
        have hc_comp :
            coconeLegNatHom c p.1 (f ≫ g) p.2 ≫
                (Y.mapComp f g).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) =
              (coconeLegF c p.1 ⟨op W⟩).map
                  (((D.obj ⟨p.1⟩).val.mapComp f g).hom.toNatTrans.app p.2) ≫
                coconeLegNatHom c p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                (Y.map g).toFunctor.map (coconeLegNatHom c p.1 f p.2) := by
          have hh := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app p.2)
            ((c.leg p.1).naturality_comp f g)
          change coconeLegNatHom c p.1 (f ≫ g) p.2 ≫
              (Y.mapComp f g).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) =
            (coconeLegF c p.1 ⟨op W⟩).map
                (((D.obj ⟨p.1⟩).val.mapComp f g).hom.toNatTrans.app p.2) ≫
              𝟙 _ ≫
              coconeLegNatHom c p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
              𝟙 _ ≫
              (Y.map g).toFunctor.map (coconeLegNatHom c p.1 f p.2) ≫ 𝟙 _ at hh
          simp only [Category.id_comp, Category.comp_id] at hh
          exact hh
        have hfnat := hF_nat_naturality g
          (((Q.map f).toFunctor.map (eqToHom hX.symm)) ≫ coconeLegNatInv q p.1 f p.2)
        rw [hF_nat_hom_at_leg g p.1 (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2)] at hfnat
        have hQnat :
            (Q.map (f ≫ g)).toFunctor.map (eqToHom hX.symm) ≫
                (Q.mapComp f g).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
              (Q.mapComp f g).hom.toNatTrans.app X ≫
                (Q.map g).toFunctor.map ((Q.map f).toFunctor.map (eqToHom hX.symm)) :=
          (Q.mapComp f g).hom.toNatTrans.naturality (eqToHom hX.symm)
        have hYnat :
            (Y.map (f ≫ g)).toFunctor.map ((Fapp U).map (eqToHom hX)) ≫
                (Y.mapComp f g).hom.toNatTrans.app ((Fapp U).obj X) =
              (Y.mapComp f g).hom.toNatTrans.app
                  ((Fapp U).obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) ≫
                (Y.map g).toFunctor.map ((Y.map f).toFunctor.map ((Fapp U).map (eqToHom hX))) :=
          (Y.mapComp f g).hom.toNatTrans.naturality ((Fapp U).map (eqToHom hX))
        have hYnat2 :
            (Y.map (f ≫ g)).toFunctor.map (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm) ≫
                (Y.mapComp f g).hom.toNatTrans.app
                  ((Fapp U).obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) =
              (Y.mapComp f g).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) ≫
                (Y.map g).toFunctor.map ((Y.map f).toFunctor.map (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm)) :=
          (Y.mapComp f g).hom.toNatTrans.naturality (eqToHom (hObj p.1 ⟨op U⟩ p.2).symm)
        change F_nat_hom_app (f ≫ g) X ≫
            (Y.mapComp f g).hom.toNatTrans.app ((Fapp U).obj X) =
          (Fapp W).map ((Q.mapComp f g).hom.toNatTrans.app X) ≫
            𝟙 _ ≫ F_nat_hom_app g ((Q.map f).toFunctor.obj X) ≫
            𝟙 _ ≫ (Y.map g).toFunctor.map (F_nat_hom_app f X) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        symm
        have hfnat' :
            F_nat_hom_app g ((Q.map f).toFunctor.obj X) ≫
                (Y.map g).toFunctor.map ((Fapp V).map ((Q.map f).toFunctor.map (eqToHom hX.symm))) ≫
                (Y.map g).toFunctor.map ((Fapp V).map (coconeLegNatInv q p.1 f p.2)) =
              (Fapp W).map ((Q.map g).toFunctor.map ((Q.map f).toFunctor.map (eqToHom hX.symm))) ≫
                (Fapp W).map ((Q.map g).toFunctor.map (coconeLegNatInv q p.1 f p.2)) ≫
                F_nat_hom_pt g p.1 (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) := by
          simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using hfnat.symm
        conv_lhs =>
          arg 2; arg 2
          dsimp only [F_nat_hom_app, F_nat_hom_pt]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [← Category.assoc (F_nat_hom_app g ((Q.map f).toFunctor.obj X)),
          ← Category.assoc (F_nat_hom_app g ((Q.map f).toFunctor.obj X) ≫ _),
          Category.assoc (F_nat_hom_app g ((Q.map f).toFunctor.obj X)), hfnat']
        dsimp only [F_nat_hom_app, F_nat_hom_pt]
        simp only [Category.assoc]
        rw [← Category.assoc ((Fapp W).map ((Q.mapComp f g).hom.toNatTrans.app X)),
          ← CategoryTheory.Functor.map_comp, ← hQnat, CategoryTheory.Functor.map_comp,
          Category.assoc]
        rw [← Category.assoc ((Y.map g).toFunctor.map (eqToHom (hObj p.1 ⟨op V⟩ _).symm)),
          ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        have hc_comp' :
            coconeLegNatHom c p.1 g (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                (Y.map g).toFunctor.map (coconeLegNatHom c p.1 f p.2) =
              (coconeLegF c p.1 ⟨op W⟩).map
                  (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2) ≫
                coconeLegNatHom c p.1 (f ≫ g) p.2 ≫
                (Y.mapComp f g).hom.toNatTrans.app ((coconeLegF c p.1 ⟨op U⟩).obj p.2) := by
          rw [hc_comp, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id, Category.id_comp]
        rw [← Category.assoc (coconeLegNatHom c p.1 g _), hc_comp']
        simp only [Category.assoc]
        have hmc_leg := hF_map_leg p.1 ⟨op W⟩
          (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2)
        have hmc_leg' :
            eqToHom (hObj p.1 ⟨op W⟩ (((D.obj ⟨p.1⟩).val.map g).toFunctor.obj
                (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2))) ≫
              (coconeLegF c p.1 ⟨op W⟩).map
                (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2) =
            (Fapp W).map
                ((coconeLegF q p.1 ⟨op W⟩).map
                  (((D.obj ⟨p.1⟩).val.mapComp f g).inv.toNatTrans.app p.2)) ≫
              eqToHom (hObj p.1 ⟨op W⟩ (((D.obj ⟨p.1⟩).val.map (f ≫ g)).toFunctor.obj p.2)) := by
          rw [hmc_leg]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc (eqToHom (hObj p.1 ⟨op W⟩ _)), hmc_leg']
        simp only [Category.assoc]
        rw [← Category.assoc ((Fapp W).map ((Q.mapComp f g).hom.toNatTrans.app _)),
          ← CategoryTheory.Functor.map_comp,
          ← Category.assoc ((Fapp W).map (_ ≫ _)), ← CategoryTheory.Functor.map_comp,
          ← Category.assoc ((Fapp W).map (_ ≫ _)), ← CategoryTheory.Functor.map_comp,
          Category.assoc ((Q.mapComp f g).hom.toNatTrans.app _),
          Category.assoc ((Q.mapComp f g).hom.toNatTrans.app _),
          Category.assoc ((Q.map g).toFunctor.map (coconeLegNatInv q p.1 f p.2)),
          hq_comp']
        rw [← Category.assoc ((Y.mapComp f g).hom.toNatTrans.app _), ← hYnat2,
          Category.assoc, ← hYnat] }
  let e : ∀ i : I, q.leg i ≫ F ≅ c.leg i := fun i =>
    Pseudofunctor.StrongTrans.isoMk
      (fun a =>
        Cat.Hom.isoMk
          { hom :=
              { app := fun x => eqToHom (hObj i a x)
                naturality := fun {x y} φ => by
                  change (Fapp a.as.unop).map ((coconeLegF q i a).map φ) ≫ eqToHom (hObj i a y) =
                    eqToHom (hObj i a x) ≫ (coconeLegF c i a).map φ
                  rw [hF_map_leg i a φ]
                  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
            inv :=
              { app := fun x => eqToHom (hObj i a x).symm
                naturality := fun {x y} φ => by
                  change (coconeLegF c i a).map φ ≫ eqToHom (hObj i a y).symm =
                    eqToHom (hObj i a x).symm ≫ (Fapp a.as.unop).map ((coconeLegF q i a).map φ)
                  rw [hF_map_leg i a φ]
                  simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
            hom_inv_id := by
              ext x
              change eqToHom (hObj i a x) ≫ eqToHom (hObj i a x).symm = 𝟙 _
              rw [eqToHom_trans, eqToHom_refl]
            inv_hom_id := by
              ext x
              change eqToHom (hObj i a x).symm ≫ eqToHom (hObj i a x) = 𝟙 _
              rw [eqToHom_trans, eqToHom_refl] })
      (fun {a b} f => by
        ext x
        change eqToHom (hObj i b (((D.obj ⟨i⟩).val.map f).toFunctor.obj x)) ≫
            coconeLegNatHom c i f x =
          (𝟙 _ ≫ (Fapp b.as.unop).map (coconeLegNatHom q i f x) ≫
            𝟙 _ ≫ F_nat_hom_app f ((coconeLegF q i a).obj x) ≫ 𝟙 _) ≫
            (Y.map f).toFunctor.map (eqToHom (hObj i a x))
        simp only [Category.id_comp, Category.comp_id]
        rw [hF_nat_hom_at_leg f i x]
        dsimp only [F_nat_hom_pt]
        simp only [Category.assoc]
        rw [← Category.assoc ((Fapp b.as.unop).map (coconeLegNatHom q i f x)),
          ← CategoryTheory.Functor.map_comp, hnat_hom_inv q i f x,
          CategoryTheory.Functor.map_id, Category.id_comp,
          ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.comp_id])
  refine ⟨F, e, ?_⟩
  intro i j g
  ext a x
  change (Fapp a.as.unop).map (coconeCompareHom q g a x) ≫ eqToHom (hObj i a x) =
    𝟙 _ ≫
      eqToHom (hObj j a (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x)) ≫
      coconeCompareHom c g a x
  rw [Category.id_comp, hF_map_compare_hom g a x]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem commonStage_bicolimit_unique
    {Q Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (q : BicategoricalCocone (D.comp ((Bicategory.InducedBicategory.forget :
      StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
        (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (compare_represents :
      ∀ {i j : I} (f : i ⟶ j) (U : C)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        let y := ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x
        Represents U i j x y
          ⟨j, f, 𝟙 j,
            ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.compare f).inv.as.app ⟨op U⟩).toNatTrans.app x ≫
            eqToHom (congrArg (fun F => F.obj x)
              (Cat.Hom.comp_toFunctor
                ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((q.leg j).app ⟨op U⟩))) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj j U y))))
    (represents_surjective :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        ∃ r, Represents U i j x y r φ)
    (represents_unique :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y),
        ∃! φ, Represents U i j x y r φ)
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ))
    (F G : Q ⟶ Y)
    (η : ∀ i : I, q.leg i ≫ F ⟶ q.leg i ≫ G)
    (hη : ∀ (i j : I) (a : i ⟶ j),
      (q.compare a).hom ▷ F ≫ η i =
        (α_ ((D.comp ((Bicategory.InducedBicategory.forget :
          StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
            (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩) (q.leg j) F).hom ≫
          (D.comp ((Bicategory.InducedBicategory.forget :
            StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
              (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩ ◁ η j ≫
          (α_ ((D.comp ((Bicategory.InducedBicategory.forget :
            StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
              (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)).map ⟨a⟩) (q.leg j) G).inv ≫
          (q.compare a).hom ▷ G) :
    ∃! θ : F ⟶ G, ∀ i : I, q.leg i ◁ θ = η i := by
  have hLeg : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      (coconeLegF q i ⟨op U⟩).obj x = (objEquiv U).symm ⟨i, x⟩ :=
    fun i U x => (Equiv.eq_symm_apply (objEquiv U)).mpr (stageIncl_obj i U x)
  have hcmp_hom_inv : ∀ {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      coconeCompareHom q f a x ≫ coconeCompareInv q f a x = 𝟙 _ :=
    fun f a x => congrArg (fun (m : _ ⟶ _) => (m.as.app a).toNatTrans.app x)
      (q.compare f).hom_inv_id
  have hcmp_inv_hom : ∀ {i j : I} (f : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      coconeCompareInv q f a x ≫ coconeCompareHom q f a x = 𝟙 _ :=
    fun f a x => congrArg (fun (m : _ ⟶ _) => (m.as.app a).toNatTrans.app x)
      (q.compare f).inv_hom_id
  have hnat_inv_hom : ∀ (i : I) {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
      (x : (D.obj ⟨i⟩).val.obj a),
      coconeLegNatInv q i f x ≫ coconeLegNatHom q i f x = 𝟙 _ :=
    fun i {_ _} f x => Cat.Hom.inv_hom_id_toNatTrans_app ((q.leg i).naturality f) x
  let ηApp : ∀ (i : I) (a : LocallyDiscrete Cᵒᵖ) (x : (D.obj ⟨i⟩).val.obj a),
      (F.app a).toFunctor.obj ((coconeLegF q i a).obj x) ⟶
        (G.app a).toFunctor.obj ((coconeLegF q i a).obj x) :=
    fun i a x => ((η i).as.app a).toNatTrans.app x
  have hη_compat : ∀ {i j : I} (g : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      (F.app a).toFunctor.map (coconeCompareHom q g a x) ≫ ηApp i a x =
        ηApp j a (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x) ≫
          (G.app a).toFunctor.map (coconeCompareHom q g a x) := by
    intro i j g a x
    have hh := congrArg (fun (t : _ ⟶ _) => (t.as.app a).toNatTrans.app x) (hη i j g)
    change (F.app a).toFunctor.map (coconeCompareHom q g a x) ≫ ηApp i a x =
      𝟙 _ ≫
        ηApp j a (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x) ≫
        𝟙 _ ≫ (G.app a).toFunctor.map (coconeCompareHom q g a x) at hh
    simp only [Category.id_comp] at hh
    exact hh
  have hη_compat_inv : ∀ {i j : I} (g : i ⟶ j) (a : LocallyDiscrete Cᵒᵖ)
      (x : (D.obj ⟨i⟩).val.obj a),
      (F.app a).toFunctor.map (coconeCompareInv q g a x) ≫
          ηApp j a (((D.map (⟨g⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩)).hom.app a).toFunctor.obj x) =
        ηApp i a x ≫ (G.app a).toFunctor.map (coconeCompareInv q g a x) := by
    intro i j g a x
    have h1 := congrArg (fun α =>
      (F.app a).toFunctor.map (coconeCompareInv q g a x) ≫ α ≫
        (G.app a).toFunctor.map (coconeCompareInv q g a x)) (hη_compat g a x)
    simp only [Category.assoc] at h1
    rw [← Category.assoc ((F.app a).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
      hcmp_inv_hom g a x, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_comp, hcmp_hom_inv g a x,
      CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1.symm
  let θ_app : ∀ (a : LocallyDiscrete Cᵒᵖ) (X : Q.obj a),
      (F.app a).toFunctor.obj X ⟶ (G.app a).toFunctor.obj X :=
    fun a X =>
      let p := objEquiv a.as.unop X
      let h : (coconeLegF q p.1 a).obj p.2 = X :=
        (hLeg p.1 a.as.unop p.2).trans ((objEquiv a.as.unop).symm_apply_apply X)
      (F.app a).toFunctor.map (eqToHom h.symm) ≫ ηApp p.1 a p.2 ≫
        (G.app a).toFunctor.map (eqToHom h)
  have hθ_at_leg : ∀ (a : LocallyDiscrete Cᵒᵖ) (i : I) (x : (D.obj ⟨i⟩).val.obj a),
      θ_app a ((coconeLegF q i a).obj x) = ηApp i a x := by
    rintro ⟨⟨U⟩⟩ i x
    have hcongr : ∀ {p₁ p₂ : Σ k : I, (D.obj ⟨k⟩).val.obj ⟨op U⟩} (hp : p₁ = p₂)
        (h₁ : (coconeLegF q p₁.1 ⟨op U⟩).obj p₁.2 = (coconeLegF q p₂.1 ⟨op U⟩).obj p₂.2),
        (F.app ⟨op U⟩).toFunctor.map (eqToHom h₁.symm) ≫ ηApp p₁.1 ⟨op U⟩ p₁.2 ≫
          (G.app ⟨op U⟩).toFunctor.map (eqToHom h₁) = ηApp p₂.1 ⟨op U⟩ p₂.2 := by
      rintro p₁ _ rfl h₁
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hcongr (stageIncl_obj i U x) _
  have hθ_nat : ∀ (a : LocallyDiscrete Cᵒᵖ) {X X' : Q.obj a} (φ : X ⟶ X'),
      (F.app a).toFunctor.map φ ≫ θ_app a X' = θ_app a X ≫ (G.app a).toFunctor.map φ := by
    rintro ⟨⟨U⟩⟩ X X' φ
    let p := objEquiv U X
    let p' := objEquiv U X'
    let hX_eq : (objEquiv U).symm ⟨p.1, p.2⟩ = X := (objEquiv U).symm_apply_apply X
    let hX'_eq : (objEquiv U).symm ⟨p'.1, p'.2⟩ = X' := (objEquiv U).symm_apply_apply X'
    let φ_pt : (objEquiv U).symm ⟨p.1, p.2⟩ ⟶ (objEquiv U).symm ⟨p'.1, p'.2⟩ :=
      eqToHom hX_eq ≫ φ ≫ eqToHom hX'_eq.symm
    obtain ⟨r, hr⟩ := represents_surjective U p.1 p'.1 p.2 p'.2 φ_pt
    have hφ_eq : φ =
        eqToHom ((hLeg p.1 U p.2).trans hX_eq).symm ≫
        commonStageTransportRep q U r ≫
        eqToHom ((hLeg p'.1 U p'.2).trans hX'_eq) := by
      have hrep := commonStage_represents_eq_transportRep q objEquiv stageIncl_obj Represents
        compare_represents represents_unique stageIncl_map comp_induced U r φ_pt hr
      have h1 := congrArg (fun α => eqToHom hX_eq.symm ≫ α ≫ eqToHom hX'_eq) hrep
      dsimp only [φ_pt] at h1
      simp only [Category.assoc] at h1
      rw [← Category.assoc (eqToHom hX_eq.symm), eqToHom_trans, eqToHom_refl, Category.id_comp,
        eqToHom_trans, eqToHom_refl, Category.comp_id,
        ← Category.assoc (eqToHom hX_eq.symm), eqToHom_trans] at h1
      erw [Category.assoc] at h1
      rw [eqToHom_trans] at h1
      exact h1
    dsimp only [θ_app]
    rw [hφ_eq]
    dsimp only [commonStageTransportRep]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((F.app ⟨op U⟩).toFunctor.map
          (eqToHom ((hLeg p'.1 U p'.2).trans ((objEquiv U).symm_apply_apply X')))),
      ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Category.assoc ((G.app ⟨op U⟩).toFunctor.map
          (eqToHom ((hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X)))),
      ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
    have hnat_k :
        (F.app ⟨op U⟩).toFunctor.map ((coconeLegF q r.k ⟨op U⟩).map r.mor) ≫
            ηApp r.k ⟨op U⟩
              (((D.map (⟨r.fj⟩ : (⟨p'.1⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj p'.2) =
          ηApp r.k ⟨op U⟩
              (((D.map (⟨r.fi⟩ : (⟨p.1⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app ⟨op U⟩).toFunctor.obj p.2) ≫
            (G.app ⟨op U⟩).toFunctor.map ((coconeLegF q r.k ⟨op U⟩).map r.mor) :=
      ((η r.k).as.app ⟨op U⟩).toNatTrans.naturality r.mor
    rw [← Category.assoc ((F.app ⟨op U⟩).toFunctor.map (coconeCompareHom q r.fj ⟨op U⟩ p'.2)),
      hη_compat r.fj ⟨op U⟩ p'.2, Category.assoc,
      ← Category.assoc ((F.app ⟨op U⟩).toFunctor.map ((coconeLegF q r.k ⟨op U⟩).map r.mor)),
      hnat_k, Category.assoc,
      ← Category.assoc ((F.app ⟨op U⟩).toFunctor.map (coconeCompareInv q r.fi ⟨op U⟩ p.2)),
      hη_compat_inv r.fi ⟨op U⟩ p.2, Category.assoc]
  let θ : F ⟶ G :=
    { as :=
        { app := fun a =>
            { toNatTrans :=
                { app := θ_app a
                  naturality := fun {X X'} φ => hθ_nat a φ } }
          naturality := fun {a b} f => by
            rcases a with ⟨⟨U⟩⟩
            ext X
            let p := objEquiv U X
            let hX : (coconeLegF q p.1 ⟨op U⟩).obj p.2 = X :=
              (hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X)
            have hη_mod :
                ηApp p.1 b (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                    (G.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫
                    (G.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
                  (F.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫
                    (F.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫
                    (Y.map f).toFunctor.map (ηApp p.1 ⟨op U⟩ p.2) := by
              have hm := congrArg (fun (t : _ ⟶ _) => Cat.Hom₂.toNatTrans t |>.app p.2)
                ((η p.1).as.naturality f)
              change ηApp p.1 b (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                  (𝟙 _ ≫ (G.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫
                    𝟙 _ ≫ (G.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫ 𝟙 _) =
                (𝟙 _ ≫ (F.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫
                    𝟙 _ ≫ (F.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫ 𝟙 _) ≫
                  (Y.map f).toFunctor.map (ηApp p.1 ⟨op U⟩ p.2) at hm
              simp only [Category.id_comp, Category.comp_id, Category.assoc] at hm
              exact hm
            have hnat_q :
                (F.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) ≫
                    θ_app b ((Q.map f).toFunctor.obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) =
                  ηApp p.1 b (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2) ≫
                    (G.app b).toFunctor.map (coconeLegNatHom q p.1 f p.2) := by
              have hh := hθ_nat b (coconeLegNatHom q p.1 f p.2)
              rwa [hθ_at_leg b p.1 (((D.obj ⟨p.1⟩).val.map f).toFunctor.obj p.2)] at hh
            have hmod_leg :
                θ_app b ((Q.map f).toFunctor.obj ((coconeLegF q p.1 ⟨op U⟩).obj p.2)) ≫
                    (G.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
                  (F.naturality f).hom.toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫
                    (Y.map f).toFunctor.map (ηApp p.1 ⟨op U⟩ p.2) := by
              have h1 := congrArg (fun α =>
                (F.app b).toFunctor.map (coconeLegNatInv q p.1 f p.2) ≫ α) hη_mod
              rw [← Category.assoc (ηApp p.1 b _), ← hnat_q] at h1
              simp only [Category.assoc] at h1
              rw [← Category.assoc ((F.app b).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
                hnat_inv_hom p.1 f p.2, CategoryTheory.Functor.map_id, Category.id_comp,
                ← Category.assoc ((F.app b).toFunctor.map _), ← CategoryTheory.Functor.map_comp,
                hnat_inv_hom p.1 f p.2, CategoryTheory.Functor.map_id, Category.id_comp] at h1
              exact h1
            change θ_app b ((Q.map f).toFunctor.obj X) ≫ (G.naturality f).hom.toNatTrans.app X =
              (F.naturality f).hom.toNatTrans.app X ≫ (Y.map f).toFunctor.map (θ_app ⟨op U⟩ X)
            have htrans : ∀ (X' : Q.obj ⟨op U⟩) (h : (coconeLegF q p.1 ⟨op U⟩).obj p.2 = X'),
                θ_app b ((Q.map f).toFunctor.obj X') ≫ (G.naturality f).hom.toNatTrans.app X' =
                  (F.naturality f).hom.toNatTrans.app X' ≫
                    (Y.map f).toFunctor.map
                      ((F.app ⟨op U⟩).toFunctor.map (eqToHom h.symm) ≫
                        ηApp p.1 ⟨op U⟩ p.2 ≫
                        (G.app ⟨op U⟩).toFunctor.map (eqToHom h)) := by
              rintro _ rfl
              simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
                Category.comp_id]
              exact hmod_leg
            exact htrans X hX } }
  refine ⟨θ, ?_, ?_⟩
  · intro i
    ext a x
    change θ_app a ((coconeLegF q i a).obj x) = ηApp i a x
    exact hθ_at_leg a i x
  · intro θ' hθ'
    ext a X
    rcases a with ⟨⟨U⟩⟩
    let p := objEquiv U X
    let hX : (coconeLegF q p.1 ⟨op U⟩).obj p.2 = X :=
      (hLeg p.1 U p.2).trans ((objEquiv U).symm_apply_apply X)
    have h1 := congrArg (fun (t : _ ⟶ _) => (t.as.app ⟨op U⟩).toNatTrans.app p.2) (hθ' p.1)
    change (θ'.as.app ⟨op U⟩).toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) =
      ηApp p.1 ⟨op U⟩ p.2 at h1
    have hnat := (θ'.as.app ⟨op U⟩).toNatTrans.naturality (eqToHom hX)
    dsimp only [θ, θ_app]
    calc
      (θ'.as.app ⟨op U⟩).toNatTrans.app X
          = (F.app ⟨op U⟩).toFunctor.map (eqToHom hX.symm) ≫
              (F.app ⟨op U⟩).toFunctor.map (eqToHom hX) ≫ (θ'.as.app ⟨op U⟩).toNatTrans.app X := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
              eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (F.app ⟨op U⟩).toFunctor.map (eqToHom hX.symm) ≫
            (θ'.as.app ⟨op U⟩).toNatTrans.app ((coconeLegF q p.1 ⟨op U⟩).obj p.2) ≫
            (G.app ⟨op U⟩).toFunctor.map (eqToHom hX) := by
            rw [← hnat]
      _ = (F.app ⟨op U⟩).toFunctor.map (eqToHom hX.symm) ≫
            ηApp p.1 ⟨op U⟩ p.2 ≫
            (G.app ⟨op U⟩).toFunctor.map (eqToHom hX) := by
            rw [h1]


/-- The common-stage descriptions of objects, arrows and restrictions
give a bicolimit already in the bicategory of pseudofunctors. -/
@[blueprint "objectwise_common_stage_bicolimit"]
theorem objectwiseCommonStageBicolimit
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type z} [Category.{w} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J)
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
    (q : BicategoricalCocone
      (D.comp ((Bicategory.InducedBicategory.forget :
        StrictPseudofunctor (StackInGroupoidsOn (C := C) J)
          (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})).toPseudofunctor)) Q)
    (objEquiv : ∀ U : C,
      (Q.obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z))
    (stageIncl_obj : ∀ (i : I) (U : C) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
      objEquiv U ((q.leg i).app ⟨op U⟩ |>.toFunctor.obj x) = ⟨i, x⟩)
    (Represents :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩),
        ObjectwiseBicolimitHomRep J D U i j x y →
          ((objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩) → Prop)
    (compare_represents :
      ∀ {i j : I} (f : i ⟶ j) (U : C)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        let y := ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x
        Represents U i j x y
          ⟨j, f, 𝟙 j,
            ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.compare f).inv.as.app ⟨op U⟩).toNatTrans.app x ≫
            eqToHom (congrArg (fun F => F.obj x)
              (Cat.Hom.comp_toFunctor
                ((D.map ⟨f⟩).hom.app ⟨op U⟩) ((q.leg j).app ⟨op U⟩))) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj j U y))))
    (represents_surjective :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        ∃ r, Represents U i j x y r φ)
    (represents_agree :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r s : ObjectwiseBicolimitHomRep J D U i j x y)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩),
        Represents U i j x y r φ →
          (Represents U i j x y s φ ↔ r.Agree s))
    (represents_unique :
      ∀ (U : C) (i j : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
        (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y),
        ∃! φ, Represents U i j x y r φ)
    (stageIncl_map :
      ∀ (i : I) (U : C) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y),
        Represents U i i x y (.ofHom i φ)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U x)).symm ≫
            ((q.leg i).app ⟨op U⟩).toFunctor.map φ ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv U)).mpr
              (stageIncl_obj i U y))))
    (comp_induced :
      ∀ (U : C) (i j l : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (z : (D.obj ⟨l⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (s : ObjectwiseBicolimitHomRep J D U j l y z)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (ψ : (objEquiv U).symm ⟨j, y⟩ ⟶ (objEquiv U).symm ⟨l, z⟩)
        (_hr : Represents U i j x y r φ) (_hs : Represents U j l y z s ψ)
        (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (_hjoin : r.fj ≫ p = s.fi ≫ q),
        ∃ t : ObjectwiseBicolimitHomRep J D U i l x z,
          t.k = m ∧ HEq t.fi (r.fi ≫ p) ∧ HEq t.fj (s.fj ≫ q) ∧
            HEq t.mor
              (ObjectwiseBicolimitHomRep.past r.fi r.fj p r.mor ≫
                eqToHom (congrArg
                  (fun e : j ⟶ m =>
                    ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) _hjoin) ≫
                ObjectwiseBicolimitHomRep.past s.fi s.fj q s.mor) ∧
            Represents U i l x z t (φ ≫ ψ))
    (restrict_obj :
      ∀ {V U : C} (f : V ⟶ U) (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩),
        objEquiv V
          (((Q.map ⟨f.op⟩).toFunctor.obj ((objEquiv U).symm ⟨i, x⟩))) =
          ⟨i, ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x⟩)
    (restrict_mor :
      ∀ {V U : C} (f : V ⟶ U) (i j : I)
        (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩)
        (r : ObjectwiseBicolimitHomRep J D U i j x y)
        (φ : (objEquiv U).symm ⟨i, x⟩ ⟶ (objEquiv U).symm ⟨j, y⟩)
        (_hr : Represents U i j x y r φ),
        Represents V i j
          (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x)
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y)
          (r.restrict f)
          (eqToHom ((Equiv.eq_symm_apply (objEquiv V)).mpr
              (restrict_obj f i x)).symm ≫
            ((Q.map ⟨f.op⟩).toFunctor.map φ) ≫
            eqToHom ((Equiv.eq_symm_apply (objEquiv V)).mpr
              (restrict_obj f j y)))) :
    q.IsBicolimit := by
  let _ := hQ
  have _ := @restrict_mor
  exact
    ⟨fun _Y c =>
      commonStage_bicolimit_exists q c objEquiv stageIncl_obj Represents compare_represents
        represents_surjective represents_agree represents_unique stageIncl_map comp_induced,
     fun _Y F G η hη =>
      commonStage_bicolimit_unique q objEquiv stageIncl_obj Represents compare_represents
        represents_surjective represents_unique stageIncl_map comp_induced F G η hη⟩

end HodgeAtoms
