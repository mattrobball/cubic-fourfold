module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.reindex_helpers

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.coherent_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u r

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

variable (A : TargetPresheafAction sY 𝒢) (n : ℕ)
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (σ : Equiv.Perm (Fin n))
  (hReindex : ∀ (U : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj U),
    P.prop U η → P.prop U ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
  {a b c : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}

/-- Pulling back a relabelled morphism of pointed families gives the same
map on total spaces as pulling back the original morphism. -/
theorem pullbackMap_reindex_total {U V : Scheme.{u}} {m l : ℕ}
    {C D : PointedPrestableFamily U m} (g : V ⟶ U) (e : Fin l ↪ Fin m)
    (φ : C ⟶ D) (ψ : C.reindex e ⟶ D.reindex e) (h : ψ.hom = φ.hom) :
    (PointedPrestableFamily.pullbackMap g ψ).hom =
      (PointedPrestableFamily.pullbackMap g φ).hom := by
  have hψ : ψ = (PointedPrestableFamily.reindexFunctor e).map φ :=
    PointedPrestableFamily.hom_ext h
  subst ψ
  erw [PointedPrestableFamily.pullbackMap_hom, PointedPrestableFamily.pullbackMap_hom]
  rfl

/-- Relabelling before acting on a morphism of marked maps leaves its underlying
map of pulled-back curves unchanged. -/
theorem markedMapActPull_reindex_curve (f : a ⟶ b)
    {x y : P.fullsubcategory.obj ⟨a.base⟩} (φ : x ⟶ y) :
    HEq (((markedMapActPull A n f).map
      ((markedMapReindexSliceApp sY n P σ hReindex ⟨a.base⟩).map φ).hom).iso.hom.hom.curve.hom)
      (((markedMapActPull A n f).map φ.hom).iso.hom.hom.curve.hom) := by
  let R := markedMapReindexSliceApp sY n P σ hReindex ⟨a.base⟩
  have h₁ := congrArg (fun u => u.hom)
    (markedMapActPull_map_curve A n f (R.map φ).hom)
  have h₂ := congrArg (fun u => u.hom) (markedMapActPull_map_curve A n f φ.hom)
  have h₃ := pullbackMap_reindex_total f.base.unop.left σ.toEmbedding
    φ.hom.iso.hom.hom.curve (R.map φ).hom.iso.hom.hom.curve
    (markedMapReindexSliceApp_map_curve_hom sY n P σ hReindex ⟨a.base⟩ φ)
  exact (heq_of_eq h₁).trans ((heq_of_eq h₃).trans (heq_of_eq h₂.symm))

variable (hPost : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
  P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

/-- Arrows in a full subcategory of marked maps are determined by the
underlying map of total spaces, even when endpoints are identified separately. -/
theorem markedMapFull_hom_ext {U : LocallyDiscrete (Over S)ᵒᵖ}
    {x y x' y' : P.fullsubcategory.obj U} (φ : x ⟶ y) (ψ : x' ⟶ y')
    (hx : x = x') (hy : y = y')
    (h : HEq φ.hom.iso.hom.hom.curve.hom ψ.hom.iso.hom.hom.curve.hom) : HEq φ ψ := by
  subst x' y'
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  exact eq_of_heq h

/-- To recognize a relabelled arrow it suffices to identify the
endpoints and compare the maps of total spaces before relabelling. -/
theorem markedMapFull_reindex_ext (U : LocallyDiscrete (Over S)ᵒᵖ)
    {x y x' y' : P.fullsubcategory.obj U} (φ : x ⟶ y) (ψ : x' ⟶ y')
    (hx : x = (markedMapReindexSliceApp sY n P σ hReindex U).obj x')
    (hy : y = (markedMapReindexSliceApp sY n P σ hReindex U).obj y')
    (h : HEq φ.hom.iso.hom.hom.curve.hom ψ.hom.iso.hom.hom.curve.hom) :
    HEq φ ((markedMapReindexSliceApp sY n P σ hReindex U).map ψ) :=
  markedMapFull_hom_ext n P φ _ hx hy
    (h.trans (heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY n P σ hReindex U ψ).symm))

/-- Relabelling a family preserves the inverse map of the comparison
between the composite pullback and successive pullbacks. -/
theorem pullbackCompIso_reindex_total {U V W : Scheme.{u}} {m : ℕ}
    (C : PointedPrestableFamily U m) (e : Fin m ↪ Fin m) (f : V ⟶ U) (g : W ⟶ V) :
    HEq (((C.reindex e).pullbackCompIso f g).inv.hom) ((C.pullbackCompIso f g).inv.hom) := by
  apply heq_of_eq
  erw [PointedPrestableFamily.pullbackCompIso_inv_hom, PointedPrestableFamily.pullbackCompIso_inv_hom]
  congr 2

set_option quotPrecheck false
local notation "Idx" => LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
local notation "Act" => (restrictMarkedMapCoherentAction A n P hPost).action
local notation "R[" i "]" => (markedMapReindexSliceApp sY n P σ hReindex ⟨(i).as.base⟩).toCatHom

/-- The underlying map of curves of a transition on a restricted
action is computed by the unrestricted transition. -/
theorem markedMapCoherentAction_map_total {i j : Idx} (f : i ⟶ j)
    {x y : (Act).obj i} (φ : x ⟶ y) :
    HEq ((((Act).map f).toFunctor.map φ).hom.iso.hom.hom.curve.hom)
      (((markedMapActPull A n f.as).map φ.hom).iso.hom.hom.curve.hom) := by
  exact heq_of_eq (congrArg (fun u => u.iso.hom.hom.curve.hom)
    (markedMapCoherentAction_map_hom A n P hPost f φ))

/-- The underlying map of curves of a compositor on a restricted action
is the inverse comparison of successive pullbacks. -/
theorem markedMapCoherentAction_comp_total {i j k : Idx} (f : i ⟶ j) (g : j ⟶ k)
    (x : (Act).obj i) :
    HEq ((((Act).mapComp f g).hom.toNatTrans.app x).hom.iso.hom.hom.curve.hom)
      ((x.obj.of.obj.curve.pullbackCompIso f.as.base.unop.left g.as.base.unop.left).inv.hom) := by
  have h : (((Act).mapComp f g).hom.toNatTrans.app x).hom =
      (markedMapActPullComp A n f.as g.as).hom.app x.obj := rfl
  have hc := congrArg (fun u => u.iso.hom.hom.curve.hom) h
  refine (heq_of_eq hc).trans (heq_of_eq ?_)
  simp only [markedMapActPullComp]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  rfl

/-- The functor for a labelled arrow in the coherent action commutes with
permuting the markings on arrows as well as on objects. -/
theorem markedMapCoherentAction_map_reindex
    {i j : LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
    (f : i ⟶ j) {x y : P.fullsubcategory.obj ⟨i.as.base⟩} (φ : x ⟶ y) :
    let F := (restrictMarkedMapCoherentAction A n P hPost).action
    HEq ((F.map f).toFunctor.map ((markedMapReindexSliceApp sY n P σ hReindex ⟨i.as.base⟩).map φ))
      ((markedMapReindexSliceApp sY n P σ hReindex ⟨j.as.base⟩).map
        ((F.map f).toFunctor.map φ)) := by
  intro F
  refine markedMapFull_reindex_ext n P σ hReindex ⟨j.as.base⟩
    ((F.map f).toFunctor.map ((markedMapReindexSliceApp sY n P σ hReindex ⟨i.as.base⟩).map φ))
    ((F.map f).toFunctor.map φ)
    (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex f x)
    (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex f y) ?_
  have h₁ := markedMapCoherentAction_map_total A n P hPost f
    ((markedMapReindexSliceApp sY n P σ hReindex ⟨i.as.base⟩).map φ)
  have h₂ := markedMapCoherentAction_map_total A n P hPost f φ
  exact h₁.trans ((markedMapActPull_reindex_curve A n P σ hReindex f.as φ).trans h₂.symm)

/-- The unit of the coherent action respects the permutation of the markings. -/
theorem markedMapCoherentAction_id_reindex (i : Idx) (x : (Act).obj i) :
    HEq (((Act).mapId i).hom.toNatTrans.app (R[i].toFunctor.obj x))
      (R[i].toFunctor.map (((Act).mapId i).hom.toNatTrans.app x)) := by
  refine markedMapFull_hom_ext n P (U := ⟨i.as.base⟩) _ _
    (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex (𝟙 i) x) rfl ?_
  have h : ((markedMapActPullId A n i.as).hom.app x.obj).iso.hom.hom.curve.hom =
      Limits.pullback.fst x.obj.of.obj.curve.toBase (𝟙 i.as.base.unop.left) := by
    simp only [markedMapActPullId]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve,
      PointedPrestableFamily.pullbackIdIso_hom_hom]
    rfl
  exact (heq_of_eq (markedMapActPullId_reindex_curve A n P σ hReindex i.as x)).trans
    ((heq_of_eq h.symm).trans (heq_of_eq (markedMapReindexSliceApp_map_curve_hom sY n P σ hReindex ⟨i.as.base⟩
      (((Act).mapId i).hom.toNatTrans.app x)).symm))

/-- The compositor of the coherent action respects the permutation of the markings. -/
theorem markedMapCoherentAction_comp_reindex {i j k : Idx} (f : i ⟶ j) (g : j ⟶ k)
    (x : (Act).obj i) :
    HEq (((Act).mapComp f g).hom.toNatTrans.app (R[i].toFunctor.obj x))
      (R[k].toFunctor.map (((Act).mapComp f g).hom.toNatTrans.app x)) := by
  refine markedMapFull_reindex_ext n P σ hReindex ⟨k.as.base⟩
    (((Act).mapComp f g).hom.toNatTrans.app (R[i].toFunctor.obj x))
    (((Act).mapComp f g).hom.toNatTrans.app x)
    (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex (f ≫ g) x)
    ((congrArg ((Act).map g).toFunctor.obj
      (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex f x)).trans
        (markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex g
          (((Act).map f).toFunctor.obj x))) ?_
  have h₁ := markedMapCoherentAction_comp_total A n P hPost f g (R[i].toFunctor.obj x)
  have h₂ := markedMapCoherentAction_comp_total A n P hPost f g x
  have h₃ := pullbackCompIso_reindex_total x.obj.of.obj.curve σ.toEmbedding
    f.as.base.unop.left g.as.base.unop.left
  exact h₁.trans (h₃.trans h₂.symm)

/-- Fibrewise endofunctors commuting with all transition functors on
objects and arrows and respecting both comparison cells assemble to a
strong endotransformation with identity comparisons up to transport. -/
theorem exists_strongEndo_of_heq {C : Type*} [Category C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{u, u+1}) (R : ∀ i, F.obj i ⟶ F.obj i)
    (ho : ∀ {i j} (f : i ⟶ j) (x : F.obj i),
      (F.map f).toFunctor.obj ((R i).toFunctor.obj x) =
        (R j).toFunctor.obj ((F.map f).toFunctor.obj x))
    (hm : ∀ {i j} (f : i ⟶ j) {x y : F.obj i} (φ : x ⟶ y),
      HEq ((F.map f).toFunctor.map ((R i).toFunctor.map φ))
        ((R j).toFunctor.map ((F.map f).toFunctor.map φ)))
    (hi : ∀ i (x : F.obj i),
      HEq ((F.mapId i).hom.toNatTrans.app ((R i).toFunctor.obj x))
        ((R i).toFunctor.map ((F.mapId i).hom.toNatTrans.app x)))
    (hc : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) (x : F.obj i),
      HEq ((F.mapComp f g).hom.toNatTrans.app ((R i).toFunctor.obj x))
        ((R k).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x))) :
    ∃ t : F ⟶ F, (∀ i, t.app i = R i) ∧
      ∀ {i j} (f : i ⟶ j) (x : F.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((R j).toFunctor.obj ((F.map f).toFunctor.obj x))) := by
  let e : ∀ {i j} (f : i ⟶ j), F.map f ≫ R j ≅ R i ≫ F.map f :=
    fun {i j} f => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (ho f x).symm) (by
      intro x y φ
      exact eq_of_heq ((CategoryTheory.comp_eqToHom_heq
        ((R j).toFunctor.map ((F.map f).toFunctor.map φ)) (ho f y).symm).trans
        ((hm f φ).symm.trans (CategoryTheory.eqToHom_comp_heq
          ((F.map f).toFunctor.map ((R i).toFunctor.map φ)) (ho f x).symm).symm))))
  have he {i j} (f : i ⟶ j) (x : F.obj i) :
      (e f).hom.toNatTrans.app x = eqToHom (ho f x).symm := rfl
  refine ⟨{ app := R
            naturality := fun f => e f
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, fun _ => rfl,
            fun f x => eqToHom_heq_id_dom _ _ (ho f x).symm⟩
  · intro i j f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id,
      Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro i
    refine cat_strongTrans_nat_id_ext (e (𝟙 i)).hom (F.mapId i).hom (F.mapId i).hom ?_
    intro x
    rw [he]
    exact eq_of_heq ((CategoryTheory.eqToHom_comp_heq _ _).trans (hi i x))
  · intro i j k f g
    refine cat_strongTrans_nat_comp_ext (e (f ≫ g)).hom (e f).hom (e g).hom
      (F.mapComp f g).hom (F.mapComp f g).hom ?_
    intro x
    rw [he, he, he, eqToHom_map, eqToHom_trans]
    exact eq_of_heq ((CategoryTheory.eqToHom_comp_heq _ _).trans
      ((hc f g x).trans (CategoryTheory.comp_eqToHom_heq _ _).symm))

/-- A permutation preserving the chosen full subcategory acts on the entire
postcomposition pseudofunctor, with identity comparison on every labelled arrow. -/
theorem exists_markedMapCoherentAction_reindex :
    ∃ t : (Act) ⟶ (Act), (∀ i, t.app i = R[i]) ∧
      ∀ {i j : Idx} (f : i ⟶ j) (x : (Act).obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 (R[j].toFunctor.obj (((Act).map f).toFunctor.obj x))) := by
  exact exists_strongEndo_of_heq (Act) (fun i => R[i])
    (fun f x => markedMapCoherentAction_obj_map_reindex A n P hPost σ hReindex f x)
    (fun {_ _} f {_ _} φ => markedMapCoherentAction_map_reindex A n P σ hReindex hPost f φ)
    (markedMapCoherentAction_id_reindex A n P σ hReindex hPost)
    (fun f g x => markedMapCoherentAction_comp_reindex A n P σ hReindex hPost f g x)

end HodgeAtoms.Stack
