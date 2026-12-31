module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.MorphismProperty.Representable
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

section SliceFiniteIsomAux

open scoped Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

private theorem spaceRep_of_yonedaPullback
    {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (R' : SpaceRep
      (Pseudofunctor.yonedaPullbackObj.{u + 1} G T ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))
      (Pseudofunctor.yonedaPullbackObj.{u + 1} G T ((b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) :
    ∃ (R : SpaceRep a b) (eS : R.space ≅ R'.space),
      R.toSource = eS.hom ≫ R'.toSource ∧ R.toBase = eS.hom ≫ R'.toBase := by
  let a' : (schemeStack T).toSchPseudofunctor ⟶ G :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} G T ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  let b' : (schemeStack T).toSchPseudofunctor ⟶ G :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} G T ((b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  let ea : a' ≅ a := ((Pseudofunctor.yonedaEquiv.{u + 1} G T).unitIso.app a).symm
  let eb : b' ≅ b := ((Pseudofunctor.yonedaEquiv.{u + 1} G T).unitIso.app b).symm
  let eaIso (B : Scheme.{u}ᵒᵖ) : a'.app ⟨B⟩ ≅ a.app ⟨B⟩ :=
    { hom := ea.hom.as.app ⟨B⟩
      inv := ea.inv.as.app ⟨B⟩
      hom_inv_id := congrArg (fun η => η.as.app ⟨B⟩) ea.hom_inv_id
      inv_hom_id := congrArg (fun η => η.as.app ⟨B⟩) ea.inv_hom_id }
  let ebIso (B : Scheme.{u}ᵒᵖ) : b'.app ⟨B⟩ ≅ b.app ⟨B⟩ :=
    { hom := eb.hom.as.app ⟨B⟩
      inv := eb.inv.as.app ⟨B⟩
      hom_inv_id := congrArg (fun η => η.as.app ⟨B⟩) eb.hom_inv_id
      inv_hom_id := congrArg (fun η => η.as.app ⟨B⟩) eb.inv_hom_id }
  let eaAt (B : Scheme.{u}ᵒᵖ) : (a'.app ⟨B⟩).toFunctor ≅ (a.app ⟨B⟩).toFunctor :=
    Cat.Hom.toNatIso (eaIso B)
  let ebAt (B : Scheme.{u}ᵒᵖ) : (b'.app ⟨B⟩).toFunctor ≅ (b.app ⟨B⟩).toFunctor :=
    Cat.Hom.toNatIso (ebIso B)
  let toTarget (B : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨B⟩).toFunctor (b'.app ⟨B⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨B⟩).toFunctor (b.app ⟨B⟩).toFunctor :=
    { obj := fun x => ⟨x.fst, x.snd, (eaAt B).symm.app x.fst ≪≫ x.iso ≪≫ (ebAt B).app x.snd⟩
      map := fun {x y} φ => ⟨φ.fst, φ.snd, by
        simp only [Iso.trans_hom, Category.assoc]
        have ha_nat := (eaAt B).inv.naturality φ.fst
        have hb_nat := (ebAt B).hom.naturality φ.snd
        calc (a.app ⟨B⟩).toFunctor.map φ.fst ≫ (eaAt B).inv.app y.fst ≫ y.iso.hom ≫ (ebAt B).hom.app y.snd
            = ((a.app ⟨B⟩).toFunctor.map φ.fst ≫ (eaAt B).inv.app y.fst) ≫ y.iso.hom ≫ (ebAt B).hom.app y.snd := by
              simp [Category.assoc]
          _ = ((eaAt B).inv.app x.fst ≫ (a'.app ⟨B⟩).toFunctor.map φ.fst) ≫ y.iso.hom ≫ (ebAt B).hom.app y.snd := by
              rw [ha_nat]
          _ = (eaAt B).inv.app x.fst ≫ ((a'.app ⟨B⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ (ebAt B).hom.app y.snd := by
              simp [Category.assoc]
          _ = (eaAt B).inv.app x.fst ≫ (x.iso.hom ≫ (b'.app ⟨B⟩).toFunctor.map φ.snd) ≫ (ebAt B).hom.app y.snd := by
              rw [φ.w]
          _ = (eaAt B).inv.app x.fst ≫ x.iso.hom ≫ ((b'.app ⟨B⟩).toFunctor.map φ.snd ≫ (ebAt B).hom.app y.snd) := by
              simp [Category.assoc]
          _ = (eaAt B).inv.app x.fst ≫ x.iso.hom ≫ ((ebAt B).hom.app x.snd ≫ (b.app ⟨B⟩).toFunctor.map φ.snd) := by
              rw [hb_nat]
          _ = _ := by simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
  let fromTarget (B : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨B⟩).toFunctor (b.app ⟨B⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨B⟩).toFunctor (b'.app ⟨B⟩).toFunctor :=
    { obj := fun x => ⟨x.fst, x.snd, (eaAt B).app x.fst ≪≫ x.iso ≪≫ (ebAt B).symm.app x.snd⟩
      map := fun {x y} φ => ⟨φ.fst, φ.snd, by
        simp only [Iso.trans_hom, Category.assoc]
        have ha_nat := (eaAt B).hom.naturality φ.fst
        have hb_nat := (ebAt B).inv.naturality φ.snd
        calc (a'.app ⟨B⟩).toFunctor.map φ.fst ≫ (eaAt B).hom.app y.fst ≫ y.iso.hom ≫ (ebAt B).inv.app y.snd
            = ((a'.app ⟨B⟩).toFunctor.map φ.fst ≫ (eaAt B).hom.app y.fst) ≫ y.iso.hom ≫ (ebAt B).inv.app y.snd := by
              simp [Category.assoc]
          _ = ((eaAt B).hom.app x.fst ≫ (a.app ⟨B⟩).toFunctor.map φ.fst) ≫ y.iso.hom ≫ (ebAt B).inv.app y.snd := by
              rw [ha_nat]
          _ = (eaAt B).hom.app x.fst ≫ ((a.app ⟨B⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ (ebAt B).inv.app y.snd := by
              simp [Category.assoc]
          _ = (eaAt B).hom.app x.fst ≫ (x.iso.hom ≫ (b.app ⟨B⟩).toFunctor.map φ.snd) ≫ (ebAt B).inv.app y.snd := by
              rw [φ.w]
          _ = (eaAt B).hom.app x.fst ≫ x.iso.hom ≫ ((b.app ⟨B⟩).toFunctor.map φ.snd ≫ (ebAt B).inv.app y.snd) := by
              simp [Category.assoc]
          _ = (eaAt B).hom.app x.fst ≫ x.iso.hom ≫ ((ebAt B).inv.app x.snd ≫ (b'.app ⟨B⟩).toFunctor.map φ.snd) := by
              rw [hb_nat]
          _ = _ := by simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
  have hEquiv (B : Scheme.{u}ᵒᵖ) : (toTarget B).IsEquivalence := by
    refine CategoryTheory.Functor.IsEquivalence.mk' (fromTarget B) ?_ ?_
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj, toTarget,
          fromTarget, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.comp_id, Iso.trans_hom, Category.assoc]
        change ((eaAt B).app x.fst).hom ≫ ((eaAt B).app x.fst).inv ≫
          x.iso.hom ≫ ((ebAt B).app x.snd).hom ≫ ((ebAt B).app x.snd).inv = x.iso.hom
        rw [((eaAt B).app x.fst).hom_inv_id_assoc, ((ebAt B).app x.snd).hom_inv_id, Category.comp_id]
      · intro x y φ; apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj, toTarget,
          fromTarget, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.comp_id, Iso.trans_hom, Category.assoc]
        change x.iso.hom = ((eaAt B).app x.fst).inv ≫ ((eaAt B).app x.fst).hom ≫
          x.iso.hom ≫ ((ebAt B).app x.snd).inv ≫ ((ebAt B).app x.snd).hom
        rw [((eaAt B).app x.fst).inv_hom_id_assoc, ((ebAt B).app x.snd).inv_hom_id, Category.comp_id]
      · intro x y φ; apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
  have hNat : ∀ {B B' : Scheme.{u}ᵒᵖ} (v : B ⟶ B'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v ⋙ toTarget B' ≅
        toTarget B ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v := by
    intro B B' v
    refine NatIso.ofComponents (fun x => ?_) ?_
    · have hmodA' :
          ((eaAt B').symm.app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.fst)).hom ≫
              (a'.naturality v.toLoc).hom.toNatTrans.app x.fst =
            (a.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map v.toLoc).toFunctor.map (((eaAt B).symm.app x.fst).hom) := by
        exact congrArg (fun η => η.toNatTrans.app x.fst) (ea.inv.as.naturality v.toLoc)
      have hmodB' :
          ((ebAt B').app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.snd)).hom ≫
              (b.naturality v.toLoc).hom.toNatTrans.app x.snd =
            (b'.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
              (G.map v.toLoc).toFunctor.map (((ebAt B).app x.snd).hom) := by
        exact congrArg (fun η => η.toNatTrans.app x.snd) (eb.hom.as.naturality v.toLoc)
      have hstarB :
          (G.map v.toLoc).toFunctor.map (((ebAt B).app x.snd).hom) ≫
              (b.naturality v.toLoc).inv.toNatTrans.app x.snd =
            (b'.naturality v.toLoc).inv.toNatTrans.app x.snd ≫
              ((ebAt B').app (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.snd)).hom := by
        have h1' : (b'.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
            (b'.naturality v.toLoc).inv.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app _ _
        have h2 : (b.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
            (b.naturality v.toLoc).inv.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app _ _
        apply (cancel_epi ((b'.naturality v.toLoc).hom.toNatTrans.app x.snd)).mp
        calc (b'.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
                ((G.map v.toLoc).toFunctor.map (((ebAt B).app x.snd).hom) ≫
                  (b.naturality v.toLoc).inv.toNatTrans.app x.snd)
            = ((b'.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
                  (G.map v.toLoc).toFunctor.map (((ebAt B).app x.snd).hom)) ≫
                (b.naturality v.toLoc).inv.toNatTrans.app x.snd := (Category.assoc _ _ _).symm
          _ = (((ebAt B').app _).hom ≫ (b.naturality v.toLoc).hom.toNatTrans.app x.snd) ≫
                (b.naturality v.toLoc).inv.toNatTrans.app x.snd := by rw [← hmodB']
          _ = ((ebAt B').app _).hom ≫ ((b.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
                (b.naturality v.toLoc).inv.toNatTrans.app x.snd) := Category.assoc _ _ _
          _ = ((ebAt B').app _).hom := by rw [h2]; exact Category.comp_id _
          _ = (b'.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
                ((b'.naturality v.toLoc).inv.toNatTrans.app x.snd ≫ ((ebAt B').app _).hom) := by
              rw [← Category.assoc, h1']; exact (Category.id_comp _).symm
      refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      change (a.app ⟨B'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b v).obj ((toTarget B).obj x)).iso.hom =
        (((eaAt B').symm.app _).hom ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' v).obj x).iso.hom ≫
          ((ebAt B').app _).hom) ≫ (b.app ⟨B'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      change (a.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map v.toLoc).toFunctor.map (((eaAt B).symm.app x.fst).hom ≫ x.iso.hom ≫ ((ebAt B).app x.snd).hom) ≫
          (b.naturality v.toLoc).inv.toNatTrans.app x.snd =
        (((eaAt B').symm.app _).hom ≫
          ((a'.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map v.toLoc).toFunctor.map x.iso.hom ≫
            (b'.naturality v.toLoc).inv.toNatTrans.app x.snd) ≫
          ((ebAt B').app _).hom)
      calc (a.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map v.toLoc).toFunctor.map (((eaAt B).symm.app x.fst).hom ≫ x.iso.hom ≫ ((ebAt B).app x.snd).hom) ≫
              (b.naturality v.toLoc).inv.toNatTrans.app x.snd
          = ((a.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map v.toLoc).toFunctor.map ((eaAt B).symm.app x.fst).hom) ≫
              (G.map v.toLoc).toFunctor.map x.iso.hom ≫
              ((G.map v.toLoc).toFunctor.map ((ebAt B).app x.snd).hom ≫
              (b.naturality v.toLoc).inv.toNatTrans.app x.snd) := by
                simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = (((eaAt B').symm.app _).hom ≫ (a'.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
              (G.map v.toLoc).toFunctor.map x.iso.hom ≫
              ((b'.naturality v.toLoc).inv.toNatTrans.app x.snd ≫ ((ebAt B').app _).hom) := by
                rw [← hmodA', hstarB]
        _ = _ := by simp only [Category.assoc]
    · intro x y φ
      apply CategoricalPullback.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
  let R : SpaceRep a b :=
    { space := R'.space
      isAlgebraicSpace := R'.isAlgebraicSpace
      equiv := fun B => R'.equiv B ⋙ toTarget B
      isEquivalence := fun B =>
        @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R'.isEquivalence B) (hEquiv B)
      naturality := fun {B B'} v =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R'.naturality v) _ ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R'.equiv B) (hNat v) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  refine ⟨R, Iso.refl _, ?_, ?_⟩
  · ext B x
    change R.toSource.app B x = (𝟙 R.space ≫ R'.toSource).app B x
    rw [Category.id_comp]
    exact (SpaceRep.toSource_app R B x).trans (SpaceRep.toSource_app R' B x).symm
  · ext B x
    change R.toBase.app B x = (𝟙 R.space ≫ R'.toBase).app B x
    rw [Category.id_comp]
    exact (SpaceRep.toBase_app R B x).trans (SpaceRep.toBase_app R' B x).symm

private theorem isomToBase_finite_of_pullback
    {S T Z : Scheme.{u}} [Scheme.IsSeparated S]
    {G : SchPseudofunctor.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (g₁ g₂ : T ⟶ S) (π : Z ⟶ pullback g₁ g₂) (hπ : IsFinite π)
    (R : SpaceRep a b) (eS : R.space ≅ yoneda.obj Z)
    (hsrc : R.toSource = eS.hom ≫ yoneda.map (π ≫ pullback.fst g₁ g₂))
    (hbase : R.toBase = eS.hom ≫ yoneda.map (π ≫ pullback.snd g₁ g₂)) :
    MorphismProperty.presheaf @IsFinite R.isomToBase := by
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let Q : Scheme.{u} := equalizer g₁ g₂
  let j : Q ⟶ T := equalizer.ι g₁ g₂
  have hj_closed : IsClosedImmersion j :=
    AlgebraicGeometry.isClosedImmersion_equalizer_ι (terminal.from S) (by simp)
  have hj_fin : IsFinite j := by
    have hle : (@IsClosedImmersion : MorphismProperty Scheme.{u}) ≤ @IsFinite := by
      rw [IsClosedImmersion.eq_isFinite_inf_mono]
      exact inf_le_left
    exact hle _ _ j hj_closed
  let ι_Q : Q ⟶ pullback g₁ g₂ := pullback.lift j j (equalizer.condition g₁ g₂)
  let E_Q : Scheme.{u} := pullback π ι_Q
  let e₁ : E_Q ⟶ Z := pullback.fst π ι_Q
  let e₂ : E_Q ⟶ Q := pullback.snd π ι_Q
  have : IsFinite π := hπ
  have : IsFinite j := hj_fin
  have : IsFinite e₂ := inferInstance
  have hcomp_fin : IsFinite (e₂ ≫ j) := inferInstance
  have he₁_cond : e₁ ≫ (π ≫ p₁) = e₁ ≫ (π ≫ p₂) := by
    rw [← Category.assoc, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      pullback.lift_fst, pullback.lift_snd]
  have hEq_limit : IsLimit (Fork.ofι e₁ he₁_cond) := by
    refine Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
    · have hu : (s.ι ≫ π ≫ p₁) ≫ g₁ = (s.ι ≫ π ≫ p₁) ≫ g₂ := by
        calc (s.ι ≫ π ≫ p₁) ≫ g₁
            = (s.ι ≫ π) ≫ (p₁ ≫ g₁) := by simp [Category.assoc]
          _ = (s.ι ≫ π) ≫ (p₂ ≫ g₂) := by rw [pullback.condition]
          _ = (s.ι ≫ π ≫ p₂) ≫ g₂ := by simp [Category.assoc]
          _ = (s.ι ≫ π ≫ p₁) ≫ g₂ := by rw [← s.condition]
      refine pullback.lift s.ι (equalizer.lift (s.ι ≫ π ≫ p₁) hu) ?_
      apply pullback.hom_ext
      · simp [ι_Q, j, p₁, Category.assoc]
      · simp [ι_Q, j, p₂, Category.assoc, s.condition]
    · simp [e₁]
    · apply pullback.hom_ext
      · simpa [e₁] using hm
      · rw [← cancel_mono j]
        have hm' : m ≫ e₁ = s.ι := hm
        calc (m ≫ e₂) ≫ j
            = m ≫ (e₂ ≫ ι_Q) ≫ p₁ := by simp [ι_Q, j, p₁, Category.assoc]
          _ = m ≫ (e₁ ≫ π) ≫ p₁ := by rw [← pullback.condition]
          _ = (m ≫ e₁) ≫ π ≫ p₁ := by simp [Category.assoc]
          _ = s.ι ≫ π ≫ p₁ := by rw [hm']
          _ = (pullback.lift s.ι (equalizer.lift (s.ι ≫ π ≫ p₁) _) _ ≫ e₂) ≫ j := by
              simp [e₂, j]
  have hc : IsLimit (yoneda.mapCone (Fork.ofι e₁ he₁_cond)) :=
    isLimitOfPreserves yoneda hEq_limit
  have hF_cond : (yoneda.map e₁ ≫ eS.inv) ≫ R.toSource = (yoneda.map e₁ ≫ eS.inv) ≫ R.toBase := by
    rw [Category.assoc, hsrc, Iso.inv_hom_id_assoc, Category.assoc, hbase, Iso.inv_hom_id_assoc,
      ← yoneda.map_comp, ← yoneda.map_comp, he₁_cond]
  let F_yon : Fork R.toSource R.toBase := Fork.ofι (yoneda.map e₁ ≫ eS.inv) hF_cond
  have hF_yon : IsLimit F_yon := by
    let mkCone (s : Fork R.toSource R.toBase) : Cone (parallelPair (π ≫ p₁) (π ≫ p₂) ⋙ yoneda) :=
      { pt := s.pt
        π :=
          { app := fun
              | WalkingParallelPair.zero => s.ι ≫ eS.hom
              | WalkingParallelPair.one => s.ι ≫ eS.hom ≫ yoneda.map (π ≫ p₁)
            naturality := by
              rintro (_ | _) (_ | _) f
              · cases f; simp
              · cases f
                · simp [Category.assoc]
                · simp only [CategoryTheory.Functor.const_obj_map,
                    CategoryTheory.Functor.comp_map, parallelPair_map_right]
                  calc 𝟙 s.pt ≫ s.ι ≫ eS.hom ≫ yoneda.map (π ≫ p₁)
                      = s.ι ≫ (eS.hom ≫ yoneda.map (π ≫ p₁)) := by rw [Category.id_comp]
                    _ = s.ι ≫ R.toSource := congrArg (s.ι ≫ ·) hsrc.symm
                    _ = s.ι ≫ R.toBase := s.condition
                    _ = s.ι ≫ (eS.hom ≫ yoneda.map (π ≫ p₂)) := congrArg (s.ι ≫ ·) hbase
                    _ = (s.ι ≫ eS.hom) ≫ yoneda.map (π ≫ p₂) := (Category.assoc _ _ _).symm
              · cases f
              · cases f; simp } }
    refine Fork.IsLimit.mk _ (fun s => hc.lift (mkCone s)) (fun s => ?_) (fun s m hm => ?_)
    · have hfac := hc.fac (mkCone s) WalkingParallelPair.zero
      change hc.lift (mkCone s) ≫ yoneda.map e₁ = s.ι ≫ eS.hom at hfac
      change hc.lift (mkCone s) ≫ (yoneda.map e₁ ≫ eS.inv) = s.ι
      rw [← Category.assoc, hfac, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · refine hc.uniq (mkCone s) m ?_
      rintro (_ | _)
      · dsimp [mkCone]
        have hm' : m ≫ yoneda.map e₁ ≫ eS.inv = s.ι := hm
        calc m ≫ yoneda.map e₁
            = (m ≫ yoneda.map e₁ ≫ eS.inv) ≫ eS.hom := by simp [Category.assoc]
          _ = s.ι ≫ eS.hom := by rw [hm']
      · dsimp [mkCone]
        have hm' : m ≫ yoneda.map e₁ ≫ eS.inv = s.ι := hm
        rw [yoneda.map_comp]
        calc m ≫ yoneda.map e₁ ≫ yoneda.map (π ≫ p₁)
            = (m ≫ yoneda.map e₁ ≫ eS.inv) ≫ eS.hom ≫ yoneda.map (π ≫ p₁) := by
                simp [Category.assoc]
          _ = s.ι ≫ (eS.hom ≫ yoneda.map (π ≫ p₁)) := by rw [hm']
  let isoEq : equalizer R.toSource R.toBase ≅ yoneda.obj E_Q :=
    (limit.isLimit (parallelPair R.toSource R.toBase)).conePointUniqueUpToIso hF_yon
  have hisoEq_ι : isoEq.hom ≫ (yoneda.map e₁ ≫ eS.inv) = equalizer.ι R.toSource R.toBase := by
    simpa [isoEq, F_yon] using
      (limit.isLimit (parallelPair R.toSource R.toBase)).conePointUniqueUpToIso_hom_comp hF_yon
        WalkingParallelPair.zero
  have hisom_eq : R.isomToBase = isoEq.hom ≫ yoneda.map (e₂ ≫ j) := by
    rw [SpaceRep.isomToBase_eq, ← hisoEq_ι]
    calc (isoEq.hom ≫ yoneda.map e₁ ≫ eS.inv) ≫ R.toBase
        = (isoEq.hom ≫ yoneda.map e₁ ≫ eS.inv) ≫ (eS.hom ≫ yoneda.map (π ≫ p₂)) :=
            congrArg ((isoEq.hom ≫ yoneda.map e₁ ≫ eS.inv) ≫ ·) hbase
      _ = isoEq.hom ≫ yoneda.map e₁ ≫ (eS.inv ≫ eS.hom) ≫ yoneda.map (π ≫ p₂) := by
            simp [Category.assoc]
      _ = isoEq.hom ≫ yoneda.map (e₁ ≫ π ≫ p₂) := by
            rw [Iso.inv_hom_id, Category.id_comp, ← yoneda.map_comp]
      _ = isoEq.hom ≫ yoneda.map (e₂ ≫ j) := by
            congr 2
            rw [← Category.assoc, pullback.condition, Category.assoc, pullback.lift_snd]
  have hfin_yon : MorphismProperty.presheaf @IsFinite (yoneda.map (e₂ ≫ j)) :=
    MorphismProperty.relative_map (P := @IsFinite) (F := yoneda) hcomp_fin
  have : (MorphismProperty.presheaf @IsFinite).RespectsIso :=
    MorphismProperty.relative_respectsIso (@IsFinite)
  rw [hisom_eq]
  exact MorphismProperty.RespectsIso.precomp (MorphismProperty.presheaf @IsFinite)
    isoEq.hom (yoneda.map (e₂ ≫ j)) hfin_yon

private def sliceToDelta
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    {W : Scheme.{u}} (f : W ⟶ E.left.left) :
    (K.map (Over.homMk (U := Over.mk ((f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) ≫ g₁))
      (V := Over.mk g₁) (f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) rfl).op.toLoc).toFunctor.obj x₁ ⟶
    (K.map (Over.homMk (U := Over.mk ((f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) ≫ g₁))
      (V := Over.mk g₂) (f ≫ (E.hom.left ≫ pullback.snd g₁ g₂)) (by
        calc (f ≫ (E.hom.left ≫ pullback.snd g₁ g₂)) ≫ g₂
            = (f ≫ E.hom.left) ≫ (pullback.snd g₁ g₂ ≫ g₂) := by simp [Category.assoc]
          _ = (f ≫ E.hom.left) ≫ (pullback.fst g₁ g₂ ≫ g₁) := by rw [← pullback.condition]
          _ = (f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) ≫ g₁ := by simp [Category.assoc])).op.toLoc).toFunctor.obj x₂ :=
  let U_P : Over S := Over.mk (pullback.fst g₁ g₂ ≫ g₁)
  let q₁ : U_P ⟶ Over.mk g₁ := Over.homMk (pullback.fst g₁ g₂) rfl
  let q₂ : U_P ⟶ Over.mk g₂ := Over.homMk (pullback.snd g₁ g₂) pullback.condition.symm
  let W_S : Over S := Over.mk ((f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) ≫ g₁)
  let u_S : W_S ⟶ Over.mk g₁ := Over.homMk (f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) rfl
  let v_S : W_S ⟶ Over.mk g₂ := Over.homMk (f ≫ (E.hom.left ≫ pullback.snd g₁ g₂)) (by
    calc (f ≫ (E.hom.left ≫ pullback.snd g₁ g₂)) ≫ g₂
        = (f ≫ E.hom.left) ≫ (pullback.snd g₁ g₂ ≫ g₂) := by simp [Category.assoc]
      _ = (f ≫ E.hom.left) ≫ (pullback.fst g₁ g₂ ≫ g₁) := by rw [← pullback.condition]
      _ = (f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)) ≫ g₁ := by simp [Category.assoc])
  let w_S : W_S ⟶ U_P := Over.homMk (f ≫ E.hom.left) (by simp [W_S, U_P, Category.assoc])
  let W_U : Over U_P := Over.mk w_S
  let f_S : W_S ⟶ E.left := Over.homMk f (by
    have hEw : E.hom.left ≫ (pullback.fst g₁ g₂ ≫ g₁) = E.left.hom := Over.w E.hom
    rw [← hEw]; simp [W_S, Category.assoc])
  let f_U : W_U ⟶ E := Over.homMk f_S (by ext; rfl)
  let γ := eIso.hom.app (op W_U) f_U
  let c₁ := (K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc
    (by change (w_S ≫ q₁).op.toLoc = u_S.op.toLoc; congr 2)).hom.toNatTrans.app x₁
  let c₂ := (K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc
    (by change (w_S ≫ q₂).op.toLoc = v_S.op.toLoc; congr 2)).inv.toNatTrans.app x₂
  c₁ ≫ γ ≫ c₂

private theorem sliceToDelta_pullHom
    {S T W W' : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (f : W ⟶ E.left.left) (t : W' ⟶ W) :
    let u := f ≫ (E.hom.left ≫ pullback.fst g₁ g₂)
    let v := f ≫ (E.hom.left ≫ pullback.snd g₁ g₂)
    let u' := (t ≫ f) ≫ (E.hom.left ≫ pullback.fst g₁ g₂)
    let v' := (t ≫ f) ≫ (E.hom.left ≫ pullback.snd g₁ g₂)
    have htu : t ≫ u = u' := (Category.assoc _ _ _).symm
    have htv : t ≫ v = v' := (Category.assoc _ _ _).symm
    have hw' : v' ≫ g₂ = u' ≫ g₁ := by
      calc v' ≫ g₂ = ((t ≫ f) ≫ E.hom.left) ≫ (pullback.snd g₁ g₂ ≫ g₂) := by simp [v', Category.assoc]
        _ = ((t ≫ f) ≫ E.hom.left) ≫ (pullback.fst g₁ g₂ ≫ g₁) := by rw [← pullback.condition]
        _ = u' ≫ g₁ := by simp [u', Category.assoc]
    sliceToDelta K g₁ g₂ x₁ x₂ E eIso (t ≫ f) =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := K)
        (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)
        (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk (u ≫ g₁)) t (by
          dsimp only [Over.mk_hom]; rw [← htu, Category.assoc]))
        (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₁) u' rfl)
        (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₂) v' hw')
        (by ext; exact htu)
        (by ext; exact htv) := by
  intro u v u' v' htu htv hw'
  have hw : v ≫ g₂ = u ≫ g₁ := by
    calc v ≫ g₂ = (f ≫ E.hom.left) ≫ (pullback.snd g₁ g₂ ≫ g₂) := by simp [v, Category.assoc]
      _ = (f ≫ E.hom.left) ≫ (pullback.fst g₁ g₂ ≫ g₁) := by rw [← pullback.condition]
      _ = u ≫ g₁ := by simp [u, Category.assoc]
  let U_P : Over S := Over.mk (pullback.fst g₁ g₂ ≫ g₁)
  let q₁ : U_P ⟶ Over.mk g₁ := Over.homMk (pullback.fst g₁ g₂) rfl
  let q₂ : U_P ⟶ Over.mk g₂ := Over.homMk (pullback.snd g₁ g₂) pullback.condition.symm
  let x_P : K.obj ⟨op U_P⟩ := (K.map q₁.op.toLoc).toFunctor.obj x₁
  let y_P : K.obj ⟨op U_P⟩ := (K.map q₂.op.toLoc).toFunctor.obj x₂
  let W_S : Over S := Over.mk (u ≫ g₁)
  let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
  let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hw
  let w_S : W_S ⟶ U_P := Over.homMk (f ≫ E.hom.left) (by simp [W_S, U_P, u, Category.assoc])
  let W_U : Over U_P := Over.mk w_S
  let f_S : W_S ⟶ E.left := Over.homMk f (by
    have hEw : E.hom.left ≫ (pullback.fst g₁ g₂ ≫ g₁) = E.left.hom := Over.w E.hom
    rw [← hEw]; simp [W_S, u, Category.assoc])
  let f_U : W_U ⟶ E := Over.homMk f_S (by ext; rfl)
  let W_S' : Over S := Over.mk (u' ≫ g₁)
  let u_S' : W_S' ⟶ Over.mk g₁ := Over.homMk u' rfl
  let v_S' : W_S' ⟶ Over.mk g₂ := Over.homMk v' hw'
  let w_S' : W_S' ⟶ U_P := Over.homMk ((t ≫ f) ≫ E.hom.left) (by simp [W_S', U_P, u', Category.assoc])
  let W_U' : Over U_P := Over.mk w_S'
  let f_S' : W_S' ⟶ E.left := Over.homMk (t ≫ f) (by
    have hEw : E.hom.left ≫ (pullback.fst g₁ g₂ ≫ g₁) = E.left.hom := Over.w E.hom
    rw [← hEw]; simp [W_S', u', Category.assoc])
  let f_U' : W_U' ⟶ E := Over.homMk f_S' (by ext; rfl)
  let t_S : W_S' ⟶ W_S := Over.homMk t (by dsimp only [W_S, W_S', Over.mk_hom]; rw [← htu, Category.assoc])
  let t_U : W_U' ⟶ W_U := Over.homMk t_S (by ext; simp [W_U', W_U, w_S', w_S, t_S, Category.assoc])
  have ht_f : t_U ≫ f_U = f_U' := by ext; rfl
  have hnat_e := congrArg (fun k => k f_U) (eIso.hom.naturality t_U.op)
  dsimp at hnat_e
  rw [ht_f] at hnat_e
  dsimp only [sliceToDelta]
  rw [hnat_e]
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hq₁w : q₁.op.toLoc ≫ w_S.op.toLoc = u_S.op.toLoc := by
    change (w_S ≫ q₁).op.toLoc = u_S.op.toLoc; congr 2
  have hwt : w_S.op.toLoc ≫ t_S.op.toLoc = w_S'.op.toLoc := by
    change (t_S ≫ w_S).op.toLoc = w_S'.op.toLoc; congr 2
  have hq₁w' : q₁.op.toLoc ≫ w_S'.op.toLoc = u_S'.op.toLoc := by
    change (w_S' ≫ q₁).op.toLoc = u_S'.op.toLoc; congr 2
  have hut : u_S.op.toLoc ≫ t_S.op.toLoc = u_S'.op.toLoc := by
    change (t_S ≫ u_S).op.toLoc = u_S'.op.toLoc; congr 2
  have hq₂w : q₂.op.toLoc ≫ w_S.op.toLoc = v_S.op.toLoc := by
    change (w_S ≫ q₂).op.toLoc = v_S.op.toLoc; congr 2
  have hq₂w' : q₂.op.toLoc ≫ w_S'.op.toLoc = v_S'.op.toLoc := by
    change (w_S' ≫ q₂).op.toLoc = v_S'.op.toLoc; congr 2
  have hvt : v_S.op.toLoc ≫ t_S.op.toLoc = v_S'.op.toLoc := by
    change (t_S ≫ v_S).op.toLoc = v_S'.op.toLoc; congr 2
  have hL := K.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app
    q₁.op.toLoc w_S.op.toLoc t_S.op.toLoc u_S.op.toLoc w_S'.op.toLoc u_S'.op.toLoc
    hq₁w hwt hq₁w' x₁
  have hR := K.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app
    q₂.op.toLoc w_S.op.toLoc t_S.op.toLoc v_S.op.toLoc w_S'.op.toLoc v_S'.op.toLoc
    hq₂w hwt hvt x₂
  have hL' :
      (K.mapComp' q₁.op.toLoc w_S'.op.toLoc u_S'.op.toLoc hq₁w').hom.toNatTrans.app x₁ ≫
      (K.mapComp' w_S.op.toLoc t_S.op.toLoc w_S'.op.toLoc hwt).hom.toNatTrans.app x_P =
      (K.mapComp' u_S.op.toLoc t_S.op.toLoc u_S'.op.toLoc hut).hom.toNatTrans.app x₁ ≫
      (K.map t_S.op.toLoc).toFunctor.map
        ((K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc hq₁w).hom.toNatTrans.app x₁) := by
    rw [← cancel_epi ((K.mapComp' q₁.op.toLoc w_S'.op.toLoc u_S'.op.toLoc hq₁w').inv.toNatTrans.app x₁)]
    rw [← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
    rw [← Category.assoc, hL, Category.assoc, ← CategoryTheory.Functor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hR' :
      (K.mapComp' w_S.op.toLoc t_S.op.toLoc w_S'.op.toLoc hwt).inv.toNatTrans.app y_P ≫
      (K.mapComp' q₂.op.toLoc w_S'.op.toLoc v_S'.op.toLoc hq₂w').inv.toNatTrans.app x₂ =
      (K.map t_S.op.toLoc).toFunctor.map
        ((K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc hq₂w).inv.toNatTrans.app x₂) ≫
      (K.mapComp' v_S.op.toLoc t_S.op.toLoc v_S'.op.toLoc hvt).inv.toNatTrans.app x₂ := by
    rw [← cancel_mono ((K.mapComp' q₂.op.toLoc w_S'.op.toLoc v_S'.op.toLoc hq₂w').hom.toNatTrans.app x₂)]
    rw [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [Category.comp_id]
    rw [Category.assoc, hR, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hlhs :
      (K.mapComp' q₁.op.toLoc w_S'.op.toLoc u_S'.op.toLoc hq₁w').hom.toNatTrans.app x₁ ≫
      (K.mapComp' w_S.op.toLoc t_S.op.toLoc w_S'.op.toLoc hwt).hom.toNatTrans.app x_P ≫
      (K.map t_S.op.toLoc).toFunctor.map (eIso.hom.app (op W_U) f_U) ≫
      (K.mapComp' w_S.op.toLoc t_S.op.toLoc w_S'.op.toLoc hwt).inv.toNatTrans.app y_P ≫
      (K.mapComp' q₂.op.toLoc w_S'.op.toLoc v_S'.op.toLoc hq₂w').inv.toNatTrans.app x₂ =
      (K.mapComp' u_S.op.toLoc t_S.op.toLoc u_S'.op.toLoc hut).hom.toNatTrans.app x₁ ≫
      (K.map t_S.op.toLoc).toFunctor.map ((K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc hq₁w).hom.toNatTrans.app x₁) ≫
      (K.map t_S.op.toLoc).toFunctor.map (eIso.hom.app (op W_U) f_U) ≫
      (K.map t_S.op.toLoc).toFunctor.map ((K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc hq₂w).inv.toNatTrans.app x₂) ≫
      (K.mapComp' v_S.op.toLoc t_S.op.toLoc v_S'.op.toLoc hvt).inv.toNatTrans.app x₂ := by
    rw [← Category.assoc, hL', Category.assoc, hR']
  exact hlhs

private def slicePullbackFun
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGrp : ∀ B : Scheme.{u}ᵒᵖ,
      IsGroupoid ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩))
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (B : Scheme.{u}ᵒᵖ) :
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj E.left.left)).obj ⟨B⟩ ⥤
      CategoricalPullback
        ((Pseudofunctor.yonedaPullbackObj.{u + 1}
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)).app ⟨B⟩).toFunctor
        ((Pseudofunctor.yonedaPullbackObj.{u + 1}
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)).app ⟨B⟩).toFunctor :=
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let π : E.left.left ⟶ pullback g₁ g₂ := E.hom.left
  have hw_of (f : B.unop ⟶ E.left.left) : (f ≫ (π ≫ p₂)) ≫ g₂ = (f ≫ (π ≫ p₁)) ≫ g₁ := by
    calc (f ≫ (π ≫ p₂)) ≫ g₂
        = (f ≫ π) ≫ (p₂ ≫ g₂) := by simp [Category.assoc]
      _ = (f ≫ π) ≫ (p₁ ≫ g₁) := by rw [← pullback.condition]
      _ = (f ≫ (π ≫ p₁)) ≫ g₁ := by simp [Category.assoc]
  { obj := fun x =>
      let f := x.down.as
      ⟨⟨⟨f ≫ (π ≫ p₁)⟩⟩, ⟨⟨f ≫ (π ≫ p₂)⟩⟩,
        @asIso _ _ _ _ (lam (F := K)
          (Over.homMk (U := Over.mk ((f ≫ (π ≫ p₁)) ≫ g₁)) (V := Over.mk g₁) (f ≫ (π ≫ p₁)) rfl)
          (Over.homMk (U := Over.mk ((f ≫ (π ≫ p₁)) ≫ g₁)) (V := Over.mk g₂) (f ≫ (π ≫ p₂)) (hw_of f))
          (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)) (@IsGroupoid.all_isIso _ _ (hGrp B) _ _ _)⟩
    map := fun {x y} φ => eqToHom (by obtain rfl := IsDiscrete.eq_of_hom φ; rfl)
    map_id := fun _ => by simp
    map_comp := fun {x y z} φ ψ => by
      obtain rfl := IsDiscrete.eq_of_hom φ
      obtain rfl := IsDiscrete.eq_of_hom ψ
      simp }

private def slicePullbackInvObj
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (B : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback
      ((Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)).app ⟨B⟩).toFunctor
      ((Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)).app ⟨B⟩).toFunctor) :
    B.unop ⟶ E.left.left :=
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let U_P : Over S := Over.mk (p₁ ≫ g₁)
  let q₁ : U_P ⟶ Over.mk g₁ := Over.homMk p₁ rfl
  let q₂ : U_P ⟶ Over.mk g₂ := Over.homMk p₂ pullback.condition.symm
  let x_P : K.obj ⟨op U_P⟩ := (K.map q₁.op.toLoc).toFunctor.obj x₁
  let y_P : K.obj ⟨op U_P⟩ := (K.map q₂.op.toLoc).toFunctor.obj x₂
  let u : B.unop ⟶ T := Pseudofunctor.ofPresheaf.objEquiv B c.fst
  let v : B.unop ⟶ T := Pseudofunctor.ofPresheaf.objEquiv B c.snd
  have hv_eq : v ≫ g₂ = u ≫ g₁ := by
    have hg := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom c.iso.hom
    change HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
        ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull u).obj
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)) =
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
        ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull v).obj
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)) at hg
    rw [HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pullObj_g,
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pullObj_g] at hg
    exact hg.symm
  let w : B.unop ⟶ pullback g₁ g₂ := pullback.lift u v hv_eq.symm
  let W_S : Over S := Over.mk (u ≫ g₁)
  let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
  let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hv_eq
  let w_S : W_S ⟶ U_P := Over.homMk w (by
    dsimp only [W_S, U_P, Over.mk_hom]
    rw [← Category.assoc]
    exact congrArg (· ≫ g₁) (pullback.lift_fst u v hv_eq.symm))
  let hq₁ : w_S ≫ q₁ = u_S := by ext; simp [w_S, q₁, u_S, w, p₁]
  let hq₂ : w_S ≫ q₂ = v_S := by ext; simp [w_S, q₂, v_S, w, p₂]
  let W_U : Over U_P := Over.mk w_S
  let δ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop (u ≫ g₁))).preimage
    ((isoP (F := K) u_S x₁).hom ≫ c.iso.hom ≫ (isoP (F := K) v_S x₂).inv)
  let c₁_inv := (K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc
    (by change (w_S ≫ q₁).op.toLoc = u_S.op.toLoc; rw [hq₁])).inv.toNatTrans.app x₁
  let c₂_hom := (K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc
    (by change (w_S ≫ q₂).op.toLoc = v_S.op.toLoc; rw [hq₂])).hom.toNatTrans.app x₂
  let γ : (K.presheafHom x_P y_P).obj (op W_U) := c₁_inv ≫ δ ≫ c₂_hom
  (eIso.inv.app (op W_U) γ).left.left

private theorem slicePullbackFun_leftInv
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGrp : ∀ B : Scheme.{u}ᵒᵖ,
      IsGroupoid ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩))
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (B : Scheme.{u}ᵒᵖ) (f : B.unop ⟶ E.left.left) :
    slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B
      ((slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso B).obj ⟨⟨f⟩⟩) = f := by
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let U_P : Over S := Over.mk (p₁ ≫ g₁)
  let q₁ : U_P ⟶ Over.mk g₁ := Over.homMk p₁ rfl
  let q₂ : U_P ⟶ Over.mk g₂ := Over.homMk p₂ pullback.condition.symm
  let π : E.left.left ⟶ pullback g₁ g₂ := E.hom.left
  let u : B.unop ⟶ T := f ≫ (π ≫ p₁)
  let v : B.unop ⟶ T := f ≫ (π ≫ p₂)
  let w : B.unop ⟶ pullback g₁ g₂ := f ≫ π
  have hw_of : v ≫ g₂ = u ≫ g₁ := by
    calc v ≫ g₂ = (f ≫ π) ≫ (p₂ ≫ g₂) := by simp [v, Category.assoc]
      _ = (f ≫ π) ≫ (p₁ ≫ g₁) := by rw [← pullback.condition]
      _ = u ≫ g₁ := by simp [u, Category.assoc]
  have hf_over_S : f ≫ E.left.hom = u ≫ g₁ := by
    have hEw : π ≫ (p₁ ≫ g₁) = E.left.hom := Over.w E.hom
    rw [← hEw]; simp [u, Category.assoc]
  have hw_lift : pullback.lift u v hw_of.symm = w := by
    apply pullback.hom_ext <;> simp [u, v, w, p₁, p₂, Category.assoc]
  let W_S : Over S := Over.mk (u ≫ g₁)
  let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
  let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hw_of
  let w_S : W_S ⟶ U_P := Over.homMk w (by simp [W_S, U_P, u, w, Category.assoc])
  let W_U : Over U_P := Over.mk w_S
  let f_S : W_S ⟶ E.left := Over.homMk f hf_over_S
  let f_U : W_U ⟶ E := Over.homMk f_S (by ext; rfl)
  have hconj_iso : ∀ {a b c d : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩}
      (i₁ : a ≅ b) (m : a ⟶ c) (i₂ : c ≅ d),
      i₁.hom ≫ (i₁.inv ≫ m ≫ i₂.hom) ≫ i₂.inv = m := by
    intros; simp
  have hpre :
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop (u ≫ g₁))).preimage
        ((isoP (F := K) u_S x₁).hom ≫
          (lam (F := K) u_S v_S (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)) ≫
          (isoP (F := K) v_S x₂).inv) = sliceToDelta K g₁ g₂ x₁ x₂ E eIso f := by
    have hmid :
        (isoP (F := K) u_S x₁).hom ≫
          (lam (F := K) u_S v_S (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)) ≫
          (isoP (F := K) v_S x₂).inv =
        (inclFibre (F := K) B.unop (u ≫ g₁)).map (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f) :=
      hconj_iso (isoP (F := K) u_S x₁)
        ((inclFibre (F := K) B.unop (u ≫ g₁)).map (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f))
        (isoP (F := K) v_S x₂)
    exact (congrArg (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      (inclFibre (F := K) B.unop (u ≫ g₁))).preimage hmid).trans
      ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := K) B.unop (u ≫ g₁))).preimage_map _)
  have hconj : ∀ (w_S' : W_S ⟶ U_P) (hEq : w_S' = w_S)
      (h₁ : q₁.op.toLoc ≫ w_S'.op.toLoc = u_S.op.toLoc)
      (h₂ : q₂.op.toLoc ≫ w_S'.op.toLoc = v_S.op.toLoc),
      (eIso.inv.app (op (Over.mk w_S'))
        ((K.mapComp' q₁.op.toLoc w_S'.op.toLoc u_S.op.toLoc h₁).inv.toNatTrans.app x₁ ≫
          sliceToDelta K g₁ g₂ x₁ x₂ E eIso f ≫
        (K.mapComp' q₂.op.toLoc w_S'.op.toLoc v_S.op.toLoc h₂).hom.toNatTrans.app x₂)).left.left = f := by
    rintro _ rfl h₁ h₂
    have hγ :
        (K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc h₁).inv.toNatTrans.app x₁ ≫
          sliceToDelta K g₁ g₂ x₁ x₂ E eIso f ≫
        (K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc h₂).hom.toNatTrans.app x₂ =
          eIso.hom.app (op W_U) f_U := by
      dsimp only [sliceToDelta, W_S, u_S, v_S, w_S, U_P, q₁, q₂, π, p₁, p₂, u, v, w]
      simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
    rw [hγ]
    have hinv := congrArg (fun k => k f_U) (congrArg (fun η => η.app (op W_U)) eIso.hom_inv_id)
    dsimp at hinv
    rw [hinv]
    rfl
  dsimp only [slicePullbackInvObj, slicePullbackFun]
  change (eIso.inv.app (op (Over.mk (Over.homMk (pullback.lift u v hw_of.symm) _)))
    ((K.mapComp' q₁.op.toLoc _ u_S.op.toLoc _).inv.toNatTrans.app x₁ ≫
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop (u ≫ g₁))).preimage
        ((isoP (F := K) u_S x₁).hom ≫
          (lam (F := K) u_S v_S (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)) ≫
          (isoP (F := K) v_S x₂).inv) ≫
      (K.mapComp' q₂.op.toLoc _ v_S.op.toLoc _).hom.toNatTrans.app x₂)).left.left = f
  rw [hpre]
  exact hconj _ (by ext; exact hw_lift) _ _

private theorem slicePullbackFun_rightInv
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGrp : ∀ B : Scheme.{u}ᵒᵖ,
      IsGroupoid ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩))
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (B : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback
      ((Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)).app ⟨B⟩).toFunctor
      ((Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)).app ⟨B⟩).toFunctor) :
    (slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso B).obj
      ⟨⟨slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B c⟩⟩ = c := by
  let a₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
    Pseudofunctor.yonedaPullbackObj.{u + 1}
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)
  let b₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
    Pseudofunctor.yonedaPullbackObj.{u + 1}
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let U_P : Over S := Over.mk (p₁ ≫ g₁)
  let q₁ : U_P ⟶ Over.mk g₁ := Over.homMk p₁ rfl
  let q₂ : U_P ⟶ Over.mk g₂ := Over.homMk p₂ pullback.condition.symm
  let x_P : K.obj ⟨op U_P⟩ := (K.map q₁.op.toLoc).toFunctor.obj x₁
  let y_P : K.obj ⟨op U_P⟩ := (K.map q₂.op.toLoc).toFunctor.obj x₂
  let π : E.left.left ⟶ pullback g₁ g₂ := E.hom.left
  have hconj_iso' : ∀ {a b c d : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩}
      (i₁ : a ≅ b) (m : b ⟶ d) (i₂ : c ≅ d),
      i₁.inv ≫ (i₁.hom ≫ m ≫ i₂.inv) ≫ i₂.hom = m := by
    intros; simp
  obtain ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, α⟩ := c
  have hv_eq : v ≫ g₂ = u ≫ g₁ := by
    have hg := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom α.hom
    change HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
        ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull u).obj
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)) =
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
        ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull v).obj
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)) at hg
    rw [HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pullObj_g,
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pullObj_g] at hg
    exact hg.symm
  let w : B.unop ⟶ pullback g₁ g₂ := pullback.lift u v hv_eq.symm
  let W_S : Over S := Over.mk (u ≫ g₁)
  let u_S : W_S ⟶ Over.mk g₁ := Over.homMk u rfl
  let v_S : W_S ⟶ Over.mk g₂ := Over.homMk v hv_eq
  let w_S : W_S ⟶ U_P := Over.homMk w (by
    dsimp only [W_S, U_P, Over.mk_hom]
    rw [← Category.assoc]
    exact congrArg (· ≫ g₁) (pullback.lift_fst u v hv_eq.symm))
  have hq₁ : q₁.op.toLoc ≫ w_S.op.toLoc = u_S.op.toLoc := by
    change (w_S ≫ q₁).op.toLoc = u_S.op.toLoc
    congr 2; ext; simp [w_S, q₁, u_S, w, p₁]
  have hq₂ : q₂.op.toLoc ≫ w_S.op.toLoc = v_S.op.toLoc := by
    change (w_S ≫ q₂).op.toLoc = v_S.op.toLoc
    congr 2; ext; simp [w_S, q₂, v_S, w, p₂]
  let W_U : Over U_P := Over.mk w_S
  let δ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop (u ≫ g₁))).preimage
    ((isoP (F := K) u_S x₁).hom ≫ α.hom ≫ (isoP (F := K) v_S x₂).inv)
  let c₁_inv := (K.mapComp' q₁.op.toLoc w_S.op.toLoc u_S.op.toLoc hq₁).inv.toNatTrans.app x₁
  let c₂_hom := (K.mapComp' q₂.op.toLoc w_S.op.toLoc v_S.op.toLoc hq₂).hom.toNatTrans.app x₂
  let γ : (K.presheafHom x_P y_P).obj (op W_U) := c₁_inv ≫ δ ≫ c₂_hom
  let f_U : W_U ⟶ E := eIso.inv.app (op W_U) γ
  let f : B.unop ⟶ E.left.left := f_U.left.left
  have hfπ : f ≫ π = w := congrArg Over.Hom.left (Over.w f_U)
  have hfu : f ≫ (π ≫ p₁) = u := by rw [← Category.assoc, hfπ]; simp [w, p₁]
  have hfv : f ≫ (π ≫ p₂) = v := by rw [← Category.assoc, hfπ]; simp [w, p₂]
  have hf_over_S : f ≫ E.left.hom = (f ≫ (π ≫ p₁)) ≫ g₁ := by
    have hEw : π ≫ (p₁ ≫ g₁) = E.left.hom := Over.w E.hom
    rw [← hEw]; simp [Category.assoc]
  have hmain : ∀ (u' v' : B.unop ⟶ T) (hu' : f ≫ (π ≫ p₁) = u') (hv' : f ≫ (π ≫ p₂) = v')
      (huv : v' ≫ g₂ = u' ≫ g₁)
      (α' : (a₁.app ⟨B⟩).toFunctor.obj ⟨⟨u'⟩⟩ ≅ (b₁.app ⟨B⟩).toFunctor.obj ⟨⟨v'⟩⟩)
      (w_S' : Over.mk (u' ≫ g₁) ⟶ U_P) (hw_S' : w_S'.left = f ≫ π)
      (hq₁' : q₁.op.toLoc ≫ w_S'.op.toLoc =
        (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₁) u' rfl).op.toLoc)
      (hq₂' : q₂.op.toLoc ≫ w_S'.op.toLoc =
        (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₂) v' huv).op.toLoc)
      (f_U' : Over.mk w_S' ⟶ E),
      f_U'.left.left = f →
      eIso.hom.app (op (Over.mk w_S')) f_U' =
        (K.mapComp' q₁.op.toLoc w_S'.op.toLoc _ hq₁').inv.toNatTrans.app x₁ ≫
        (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop (u' ≫ g₁))).preimage
          ((isoP (F := K) (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₁) u' rfl) x₁).hom ≫
            α'.hom ≫
            (isoP (F := K) (Over.homMk (U := Over.mk (u' ≫ g₁)) (V := Over.mk g₂) v' huv) x₂).inv) ≫
        (K.mapComp' q₂.op.toLoc w_S'.op.toLoc _ hq₂').hom.toNatTrans.app x₂ →
      (slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso B).obj ⟨⟨f⟩⟩ = ⟨⟨⟨u'⟩⟩, ⟨⟨v'⟩⟩, α'⟩ := by
    rintro _ _ rfl rfl huv α' w_S' hw_S' hq₁' hq₂' f_U' hfU' heq
    have hw_S'_eq : w_S' = Over.homMk (U := Over.mk ((f ≫ (π ≫ p₁)) ≫ g₁)) (V := U_P) (f ≫ π)
        (by simp [U_P, Category.assoc]) := by
      ext; exact hw_S'
    subst hw_S'_eq
    dsimp only [slicePullbackFun]
    congr 1
    apply Iso.ext
    dsimp only [asIso]
    let W_S' : Over S := Over.mk ((f ≫ (π ≫ p₁)) ≫ g₁)
    let u_S' : W_S' ⟶ Over.mk g₁ := Over.homMk (f ≫ (π ≫ p₁)) rfl
    let v_S' : W_S' ⟶ Over.mk g₂ := Over.homMk (f ≫ (π ≫ p₂)) huv
    have hfU'_eq : Over.homMk (Over.homMk f hf_over_S : W_S' ⟶ E.left)
        (by ext; rfl) = f_U' := by
      ext; exact hfU'.symm
    have hδ : sliceToDelta K g₁ g₂ x₁ x₂ E eIso f =
        (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := K) B.unop ((f ≫ (π ≫ p₁)) ≫ g₁))).preimage
          ((isoP (F := K) u_S' x₁).hom ≫ α'.hom ≫ (isoP (F := K) v_S' x₂).inv) := by
      dsimp only [sliceToDelta]
      rw [hfU'_eq, heq]
      dsimp only [W_S', u_S', v_S', U_P, q₁, q₂, π, p₁, p₂]
      simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
        Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
    rw [hδ]
    change (isoP (F := K) u_S' x₁).inv ≫
        (inclFibre (F := K) B.unop ((f ≫ (π ≫ p₁)) ≫ g₁)).map
          ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
            (inclFibre (F := K) B.unop ((f ≫ (π ≫ p₁)) ≫ g₁))).preimage
            ((isoP (F := K) u_S' x₁).hom ≫ α'.hom ≫ (isoP (F := K) v_S' x₂).inv)) ≫
        (isoP (F := K) v_S' x₂).hom = α'.hom
    rw [CategoryTheory.Functor.FullyFaithful.map_preimage]
    exact hconj_iso' (isoP (F := K) u_S' x₁) α'.hom (isoP (F := K) v_S' x₂)
  dsimp only [slicePullbackInvObj]
  exact hmain u v hfu hfv hv_eq α w_S hfπ.symm hq₁ hq₂ f_U rfl
    (congrArg (fun k => k γ) (congrArg (fun η => η.app (op W_U)) eIso.inv_hom_id))

private theorem slicePullbackFun_isEquivalence
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGrp : ∀ B : Scheme.{u}ᵒᵖ,
      IsGroupoid ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩))
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂))
    (B : Scheme.{u}ᵒᵖ) :
    (slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso B).IsEquivalence := by
  let a₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
    Pseudofunctor.yonedaPullbackObj.{u + 1}
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)
  let b₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
    Pseudofunctor.yonedaPullbackObj.{u + 1}
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)
  have hCP_eq : ∀ {c₁ c₂ : CategoricalPullback (a₁.app ⟨B⟩).toFunctor (b₁.app ⟨B⟩).toFunctor},
      Nonempty (c₁ ⟶ c₂) → c₁ = c₂ := by
    intro c₁ c₂ ⟨φ⟩
    obtain ⟨f₁, s₁, i₁⟩ := c₁
    obtain ⟨f₂, s₂, i₂⟩ := c₂
    have hf : f₁ = f₂ := IsDiscrete.eq_of_hom φ.fst
    have hs' : s₁ = s₂ := IsDiscrete.eq_of_hom φ.snd
    subst hf hs'
    have hφ₁ : φ.fst = 𝟙 f₁ := Subsingleton.elim _ _
    have hφ₂ : φ.snd = 𝟙 s₁ := Subsingleton.elim _ _
    have hw := φ.w
    rw [hφ₁, hφ₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hw
    congr 1
    exact Iso.ext hw.symm
  have hCP_sub : ∀ (c₁ c₂ : CategoricalPullback (a₁.app ⟨B⟩).toFunctor (b₁.app ⟨B⟩).toFunctor),
      Subsingleton (c₁ ⟶ c₂) :=
    fun _ _ => ⟨fun _ _ => CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let F := slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso B
  have hFaithful : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hFull : F.Full :=
    { map_surjective := fun {x y} φ => by
        have hxy : x = y := by
          have heq : F.obj x = F.obj y := hCP_eq ⟨φ⟩
          obtain ⟨⟨f⟩⟩ := x
          obtain ⟨⟨g⟩⟩ := y
          apply ULift.ext
          apply Discrete.ext
          calc f = slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B (F.obj ⟨⟨f⟩⟩) :=
                (slicePullbackFun_leftInv K hGrp g₁ g₂ x₁ x₂ E eIso B f).symm
            _ = slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B (F.obj ⟨⟨g⟩⟩) :=
                congrArg (slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B) heq
            _ = g := slicePullbackFun_leftInv K hGrp g₁ g₂ x₁ x₂ E eIso B g
        subst hxy
        exact ⟨𝟙 x, (hCP_sub _ _).elim _ _⟩ }
  have hEssSurj : F.EssSurj :=
    ⟨fun c => ⟨⟨⟨slicePullbackInvObj K g₁ g₂ x₁ x₂ E eIso B c⟩⟩,
      ⟨eqToIso (slicePullbackFun_rightInv K hGrp g₁ g₂ x₁ x₂ E eIso B c)⟩⟩⟩
  exact ⟨hFaithful, hFull, hEssSurj⟩

private theorem slice_yonedaPullback_spaceRep
    {S T : Scheme.{u}}
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGrp : ∀ B : Scheme.{u}ᵒᵖ,
      IsGroupoid ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).obj ⟨B⟩))
    (g₁ g₂ : T ⟶ S)
    (x₁ : K.obj ⟨op (Over.mk g₁)⟩)
    (x₂ : K.obj ⟨op (Over.mk g₂)⟩)
    (E : Over (Over.mk (pullback.fst g₁ g₂ ≫ g₁)))
    (eIso : yoneda.obj E ≅
      K.presheafHom
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₁)
          (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁)
        ((K.map (Over.homMk (U := Over.mk (pullback.fst g₁ g₂ ≫ g₁)) (V := Over.mk g₂)
          (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂)) :
    let a₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
      Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁)
    let b₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) :=
      Pseudofunctor.yonedaPullbackObj.{u + 1}
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K) T
        (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂)
    ∃ (R' : SpaceRep a₁ b₁) (eS : R'.space ≅ yoneda.obj E.left.left),
      R'.toSource = eS.hom ≫ yoneda.map (E.hom.left ≫ pullback.fst g₁ g₂) ∧
      R'.toBase = eS.hom ≫ yoneda.map (E.hom.left ≫ pullback.snd g₁ g₂) := by
  intro a₁ b₁
  let p₁ : pullback g₁ g₂ ⟶ T := pullback.fst g₁ g₂
  let p₂ : pullback g₁ g₂ ⟶ T := pullback.snd g₁ g₂
  let Z : Scheme.{u} := E.left.left
  let π : Z ⟶ pullback g₁ g₂ := E.hom.left
  have hw_of (W : Scheme.{u}) (f : W ⟶ Z) : (f ≫ (π ≫ p₂)) ≫ g₂ = (f ≫ (π ≫ p₁)) ≫ g₁ := by
    calc (f ≫ (π ≫ p₂)) ≫ g₂
        = (f ≫ π) ≫ (p₂ ≫ g₂) := by simp [Category.assoc]
      _ = (f ≫ π) ≫ (p₁ ≫ g₁) := by rw [← pullback.condition]
      _ = (f ≫ (π ≫ p₁)) ≫ g₁ := by simp [Category.assoc]
  let equivFun := slicePullbackFun K hGrp g₁ g₂ x₁ x₂ E eIso
  have hNatFun : ∀ {B B' : Scheme.{u}ᵒᵖ} (s : B ⟶ B'),
      ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).map s.toLoc).toFunctor ⋙ equivFun B' ≅
        equivFun B ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ b₁ s := by
    rintro ⟨W⟩ ⟨W'⟩ ⟨t⟩
    refine IsDiscrete.natIso (fun x => ?_)
    obtain ⟨⟨f⟩⟩ := x
    have hfst : (t ≫ f) ≫ (π ≫ p₁) = t ≫ (f ≫ (π ≫ p₁)) := Category.assoc _ _ _
    have hsnd : (t ≫ f) ≫ (π ≫ p₂) = t ≫ (f ≫ (π ≫ p₂)) := Category.assoc _ _ _
    refine eqToIso ?_
    change (equivFun (op W')).obj ⟨⟨t ≫ f⟩⟩ =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ b₁ t.op).obj ((equivFun (op W)).obj ⟨⟨f⟩⟩)
    let u : W ⟶ T := f ≫ (π ≫ p₁)
    let v : W ⟶ T := f ≫ (π ≫ p₂)
    let u' : W' ⟶ T := (t ≫ f) ≫ (π ≫ p₁)
    let v' : W' ⟶ T := (t ≫ f) ≫ (π ≫ p₂)
    let eW : (a₁.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (b₁.app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩ :=
      @asIso _ _ _ _ (lam (F := K)
        (Over.homMk (U := Over.mk (u ≫ g₁)) (V := Over.mk g₁) u rfl)
        (Over.homMk (U := Over.mk (u ≫ g₁)) (V := Over.mk g₂) v (hw_of W f))
        (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f)) (@IsGroupoid.all_isIso _ _ (hGrp (op W)) _ _ _)
    have hCP_mk : ∀ {x₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op W'⟩}
        {y₁ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op W'⟩}
        {i₁ i₂ : (a₁.app ⟨op W'⟩).toFunctor.obj x₁ ≅ (b₁.app ⟨op W'⟩).toFunctor.obj y₁},
        i₁.hom = i₂.hom →
        (⟨x₁, y₁, i₁⟩ : CategoricalPullback (a₁.app ⟨op W'⟩).toFunctor (b₁.app ⟨op W'⟩).toFunctor) =
          ⟨x₁, y₁, i₂⟩ := by
      intro _ _ _ _ h
      cases Iso.ext h
      rfl
    have hpull_gen : ∀ (e : (a₁.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (b₁.app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ b₁ t.op).obj ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, e⟩).iso.hom =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (F := HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K)
            e.hom t (t ≫ u) (t ≫ v) rfl rfl := by
      intro e
      have hcomp_a :
          (a₁.naturality t.op.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩ =
            ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).mapComp'
              u.op.toLoc t.op.toLoc (t ≫ u).op.toLoc rfl).hom.toNatTrans.app
                (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁) := rfl
      have hcomp_b :
          (b₁.naturality t.op.toLoc).inv.toNatTrans.app ⟨⟨v⟩⟩ =
            ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K).mapComp'
              v.op.toLoc t.op.toLoc (t ≫ v).op.toLoc rfl).inv.toNatTrans.app
                (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂) := rfl
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
      rw [hcomp_a, hcomp_b]
      rfl
    have hlam_eq :
        ∀ (tu tv : W' ⟶ T) (htu : t ≫ u = tu) (htv : t ≫ v = tv)
          (hfu' : u' = tu) (hfv' : v' = tv),
          (equivFun (op W')).obj ⟨⟨t ≫ f⟩⟩ =
            ⟨⟨⟨tu⟩⟩, ⟨⟨tv⟩⟩, @asIso _ _ _ _
              (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
                (F := HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K)
                eW.hom t tu tv htu htv) (@IsGroupoid.all_isIso _ _ (hGrp (op W')) _ _ _)⟩ := by
      rintro _ _ htu htv rfl rfl
      dsimp only [equivFun, slicePullbackFun, eW]
      apply hCP_mk
      dsimp only [asIso]
      rw [pullHom_lam (F := K) (x₁ := x₁) (x₂ := x₂) u v (hw_of W f)
        (sliceToDelta K g₁ g₂ x₁ x₂ E eIso f) t u' v' htu htv]
      congr 1
      exact sliceToDelta_pullHom K g₁ g₂ x₁ x₂ E eIso f t
    have hobj := hlam_eq (t ≫ u) (t ≫ v) rfl rfl hfst hsnd
    rw [hobj]
    have hstep : ∀ (e : (a₁.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (b₁.app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩),
        (⟨⟨⟨t ≫ u⟩⟩, ⟨⟨t ≫ v⟩⟩, @asIso _ _ _ _
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (F := HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension K)
            e.hom t (t ≫ u) (t ≫ v) rfl rfl) (@IsGroupoid.all_isIso _ _ (hGrp (op W')) _ _ _)⟩ :
          CategoricalPullback (a₁.app ⟨op W'⟩).toFunctor (b₁.app ⟨op W'⟩).toFunctor) =
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ b₁ t.op).obj ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, e⟩ := by
      intro e
      dsimp only [TauCeti.Stack.twoFiberProduct.map]
      apply hCP_mk
      dsimp only [asIso]
      exact (hpull_gen e).symm
    dsimp only [equivFun, slicePullbackFun]
    exact hstep eW
  refine ⟨{
    space := yoneda.obj Z
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj Z
    equiv := equivFun
    isEquivalence := slicePullbackFun_isEquivalence K hGrp g₁ g₂ x₁ x₂ E eIso
    naturality := fun {B B'} s => hNatFun s }, Iso.refl _, ?_, ?_⟩
  · ext B f
    change (SpaceRep.toSource _).app B f = (𝟙 (yoneda.obj Z) ≫ yoneda.map (E.hom.left ≫ pullback.fst g₁ g₂)).app B f
    rw [Category.id_comp]
    erw [SpaceRep.toSource_app]
  · ext B f
    change (SpaceRep.toBase _).app B f = (𝟙 (yoneda.obj Z) ≫ yoneda.map (E.hom.left ≫ pullback.snd g₁ g₂)).app B f
    rw [Category.id_comp]
    erw [SpaceRep.toBase_app]

end SliceFiniteIsomAux

/-- Finite relative Isom schemes over a separated base give finite absolute Isom spaces. -/
@[blueprint "slice_finite_isom_diagonal"]
theorem sliceFiniteIsomDiagonal
    {S : Scheme.{u}} [Scheme.IsSeparated S]
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
    (hs : K.IsStack (Scheme.fppfTopology.over S))
    (hfin : ∀ (U : Over S) (x y : K.obj ⟨op U⟩),
      ∃ E : Over U, IsFinite E.hom.left ∧ Nonempty (yoneda.obj E ≅ K.presheafHom x y)) :
      let X := StackOver.ofSlice K hG hs
      ∀ (T : Scheme.{u})
        (a b : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor),
        ∃ (R : SpaceRep a b), MorphismProperty.presheaf @IsFinite R.isomToBase := by
  intro X T a b
  let a₀ : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj K).Fiber T :=
    (a.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let b₀ : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj K).Fiber T :=
    (b.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let g₁ : T ⟶ S := HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g a₀
  let g₂ : T ⟶ S := HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g b₀
  let x₁ : K.obj ⟨op (Over.mk g₁)⟩ :=
    (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq a₀).symm ▸ a₀.1.fiber
  let x₂ : K.obj ⟨op (Over.mk g₂)⟩ :=
    (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq b₀).symm ▸ b₀.1.fiber
  have ha₀ : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₁ x₁ = a₀ :=
    HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta a₀
  have hb₀ : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g₂ x₂ = b₀ :=
    HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta b₀
  let U_P : Over S := Over.mk (pullback.fst g₁ g₂ ≫ g₁)
  let x_P : K.obj ⟨op U_P⟩ :=
    (K.map (Over.homMk (U := U_P) (V := Over.mk g₁) (pullback.fst g₁ g₂) rfl).op.toLoc).toFunctor.obj x₁
  let y_P : K.obj ⟨op U_P⟩ :=
    (K.map (Over.homMk (U := U_P) (V := Over.mk g₂) (pullback.snd g₁ g₂) pullback.condition.symm).op.toLoc).toFunctor.obj x₂
  obtain ⟨E, hEfin, ⟨eIso⟩⟩ := hfin U_P x_P y_P
  obtain ⟨R₁, eS₁, hsrc₁, hbase₁⟩ :=
    slice_yonedaPullback_spaceRep K (fun B => X.X.isGroupoid B.unop) g₁ g₂ x₁ x₂ E eIso
  have hR' : ∃ (R' : SpaceRep
        (Pseudofunctor.yonedaPullbackObj.{u + 1} X.X.toSchPseudofunctor T a₀)
        (Pseudofunctor.yonedaPullbackObj.{u + 1} X.X.toSchPseudofunctor T b₀))
      (eS : R'.space ≅ yoneda.obj E.left.left),
        R'.toSource = eS.hom ≫ yoneda.map (E.hom.left ≫ pullback.fst g₁ g₂) ∧
        R'.toBase = eS.hom ≫ yoneda.map (E.hom.left ≫ pullback.snd g₁ g₂) := by
    rw [← ha₀, ← hb₀]
    exact ⟨R₁, eS₁, hsrc₁, hbase₁⟩
  obtain ⟨R', eS', hsrc', hbase'⟩ := hR'
  obtain ⟨R, eS₀, hsrc₀, hbase₀⟩ := spaceRep_of_yonedaPullback a b R'
  refine ⟨R, isomToBase_finite_of_pullback g₁ g₂ E.hom.left hEfin R (eS₀ ≪≫ eS') ?_ ?_⟩
  · rw [Iso.trans_hom, Category.assoc, ← hsrc', hsrc₀]
  · rw [Iso.trans_hom, Category.assoc, ← hbase', hbase₀]

end HodgeAtoms.Stack
