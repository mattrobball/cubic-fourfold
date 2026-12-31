module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation3 (prettyPrint := false) "pt(" U "," p ")" =>
  (⟨_, show ULift (Discrete (_ ⟶ U)) from ⟨⟨p⟩⟩⟩ :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck)

local notation3 (prettyPrint := false) "chart(" F "," U "," j "," h ")" =>
  (⟨⟨AlgSpace.ofScheme.obj U, j, h⟩, U, Iso.refl _⟩ :
    SchemeChartEtaleObjectData (F).toSchPseudofunctor)

/-- Realize a prescribed arrow between étale scheme points by a morphism of
étale charts, keeping its factorization through the fibre at the identity. -/
theorem exists_etaleChartBaseArrow_of_schemePoint
    {F : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (j : StackInGroupoids.Hom (schemeStack U) F)
    (k : StackInGroupoids.Hom (schemeStack V) F)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hk : IsRepresentableWith (HoldsViaSome @Etale) k)
    (a : schemePointObject j ⟶ schemePointObject k) :
    let A : SchemeChartEtaleObjectData F.toSchPseudofunctor := chart(F,U,j,hj)
    let B : SchemeChartEtaleObjectData F.toSchPseudofunctor := chart(F,V,k,hk)
    ∃ (f : A.object ⟶ B.object)
      (l : pt(V, f.φ.hom.app (op U) (𝟙 U)) ⟶ pt(V, 𝟙 V)),
      l.base = a.base ∧ dmEtaleChartMap (W := B) (W' := A) f = a.base ∧
      etaleChartBaseArrow A B f = a ∧
      (ι F.toSchPseudofunctor U).map (f.α (op U) (𝟙 U)).hom ≫
        (Pseudofunctor.CoGrothendieck.map k).map l = a := by
  intro A B
  let b : U ⟶ V := a.base
  obtain ⟨l, hl⟩ := exists_schemeStack_arrow (𝟙 U ≫ b) (𝟙 V) b
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let L := Pseudofunctor.CoGrothendieck.map k
  obtain ⟨e, he, ha⟩ := StackBigFlatSite.factor_over F.toSchPseudofunctor F.isGroupoid
    a (L.map l) (𝟙 U) ((Category.id_comp _).trans hl)
  obtain ⟨γ, hγ⟩ := exists_ι_map_of_base_eq_id (x := (schemePointObject j).fiber)
    (y := (L.obj (pt(V, 𝟙 U ≫ b))).fiber) e he
  let E := (Pseudofunctor.yonedaEquiv.{u + 1} F.toSchPseudofunctor U).functor
  let _ := F.isGroupoid U
  let δ : @Iso ((schemeStack U).toSchPseudofunctor ⟶ F.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory j ((schemeStackMap b).vcomp k) :=
    E.preimageIso (X := j) (Y := (schemeStackMap b).vcomp k) (asIso γ)
  let f : A.object ⟶ B.object := ⟨AlgSpace.ofScheme.map b, δ⟩
  have hφ : dmEtaleChartMap (W := B) (W' := A) f = b := by
    rw [dmEtaleChartMap_def]
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
    change 𝟙 _ ≫ AlgSpace.ofScheme.map b ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hδ : (f.α (op U) (𝟙 U)).hom = γ := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨op U⟩)).hom.app
      (ULift.up (Discrete.mk (𝟙 U))) = γ
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change E.map δ.hom = γ
    exact E.map_preimage _
  have hfactor : (ι F.toSchPseudofunctor U).map (f.α (op U) (𝟙 U)).hom ≫ L.map l = a := by
    rw [hδ]
    exact (congrArg (· ≫ L.map l) hγ).trans ha
  refine ⟨f, l, hl, hφ, ?_, hfactor⟩
  have hs : ∀ m : pt(V, 𝟙 U ≫ b) ⟶ pt(V, 𝟙 V), m.base = b →
      (ι F.toSchPseudofunctor U).map (f.α (op U) (𝟙 U)).hom ≫ L.map m = a := by
    intro m hm
    rw [schemeStack_arrow_ext m l (hm.trans hl.symm)]
    exact hfactor
  exact hs _ hφ

theorem exists_etaleChartBaseArrow_of_chartPoint
    {F : StackInGroupoids.{u}} {V : Scheme.{u}}
    (A : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (k : StackInGroupoids.Hom (schemeStack V) F)
    (hj : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom A.chart.inv.hom).vcomp A.object.v))
    (hk : IsRepresentableWith (HoldsViaSome @Etale) k)
    (a : etaleElemToCoGroth A.object (etaleChartInitElem A) ⟶ schemePointObject k) :
    let B : SchemeChartEtaleObjectData F.toSchPseudofunctor := chart(F,V,k,hk)
    let x := A.chart.inv.hom.app (op A.U) (𝟙 A.U)
    ∃ (f : A.object ⟶ B.object)
      (l : pt(V, f.φ.hom.app (op A.U) x) ⟶ pt(V, 𝟙 V)),
      dmEtaleChartMap (W := B) (W' := A) f = a.base ∧
      etaleChartBaseArrow A B f = a ∧
      (ι F.toSchPseudofunctor A.U).map (f.α (op A.U) x).hom ≫
        (Pseudofunctor.CoGrothendieck.map k).map l = a := by
  intro B x
  let j := (ofPresheafHom A.chart.inv.hom).vcomp A.object.v
  let C := chart(F,A.U,j,hj)
  let g : C.object ⟶ A.object := ⟨A.chart.inv, Iso.refl _⟩
  have : IsIso g.φ := by change IsIso A.chart.inv; infer_instance
  have := etaleSiteHom_isIso_of_underlying_isIso g
  obtain ⟨f₀, l₀, hl₀, _, _, he⟩ := exists_etaleChartBaseArrow_of_schemePoint j k hj hk a
  let f : A.object ⟶ B.object := inv g ≫ f₀
  have h : ∃ l : pt(V, f₀.φ.hom.app (op A.U) (𝟙 A.U)) ⟶ pt(V, 𝟙 V),
      l.base = a.base ∧
      (ι F.toSchPseudofunctor A.U).map (f₀.α (op A.U) (𝟙 A.U)).hom ≫
        (Pseudofunctor.CoGrothendieck.map k).map l = a := ⟨l₀, hl₀, he⟩
  have hgf : g ≫ f = f₀ := IsIso.hom_inv_id_assoc g _
  rw [← hgf] at h
  obtain ⟨l, hl, he'⟩ := h
  have hf : (ι F.toSchPseudofunctor A.U).map (f.α (op A.U) x).hom ≫
      (Pseudofunctor.CoGrothendieck.map k).map l = a := by
    rw [EtaleSiteHom.comp_α_hom] at he'
    have hg : (g.α (op A.U) (𝟙 A.U)).hom = 𝟙 _ := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp g.iso ⟨op A.U⟩)).hom.app
        (ULift.up (Discrete.mk (𝟙 A.U))) = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [hg] at he'
    rw [Category.id_comp] at he'
    exact he'
  have hφ : dmEtaleChartMap (W := B) (W' := A) f = a.base := by
    have hbase := schemeStack_arrow_base l
    rw [dmEtaleChartMap_def]
    let b := AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.φ ≫ B.chart.hom)
    have hh := congrArg (fun m : AlgSpace.ofScheme.obj A.U ⟶ AlgSpace.ofScheme.obj V =>
      m.hom.app (op A.U) (𝟙 A.U)) (AlgSpace.ofScheme.map_preimage (A.chart.inv ≫ f.φ ≫ B.chart.hom))
    change 𝟙 A.U ≫ b = f.φ.hom.app (op A.U) x at hh
    exact (Category.id_comp b).symm.trans (hh.trans (hbase.symm.trans
      ((Category.comp_id _).trans hl)))
  refine ⟨f, l, hφ, ?_, hf⟩
  have hs : ∀ m : pt(V, f.φ.hom.app (op A.U) x) ⟶ pt(V, 𝟙 V), m.base = a.base →
      (ι F.toSchPseudofunctor A.U).map (f.α (op A.U) x).hom ≫
        (Pseudofunctor.CoGrothendieck.map k).map m = a := by
    intro m hm
    rw [schemeStack_arrow_ext m l (hm.trans hl.symm)]
    exact hf
  exact hs _ hφ

end HodgeAtoms.Stack
