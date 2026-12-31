module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pasting the pullback cells and then applying a fixed map on the intermediate stack. -/
theorem etalePullbackCell_paste_map {Z U V : Scheme.{u}} {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (w : StackInGroupoids.Hom X (schemeStack Z))
    (m : StackInGroupoids.Hom (schemeStack U) X)
    (v : StackInGroupoids.Hom (schemeStack V) X)
    (h : V ⟶ U) (gU : U ⟶ Z)
    (μ : Cell(schemeStack V, X; v, (schemeStackMap h).vcomp m))
    (l : Cell(schemeStack U, schemeStack Z; schemeStackMap gU, m.vcomp w))
    (l' : Cell(schemeStack V, schemeStack Z; schemeStackMap (h ≫ gU), v.vcomp w))
    (A : DifferentialStackModules (schemeStack Z)) (B : DifferentialStackModules X)
    (k : (etalePullback (SDM Z) hX w).obj A ⟶ B) :
    (etalePullbackCell (SDM Z) hX (SDM V) w v l').hom.app A ≫
        (etalePullback hX (SDM V) v).map k =
      (etalePullbackCell (SDM Z) (SDM U) (SDM V) (schemeStackMap gU) (schemeStackMap h)
        (eqToIso (schemeStackMap_comp_eq h gU))).hom.app A ≫
      (etalePullback (SDM U) (SDM V) (schemeStackMap h)).map
        ((etalePullbackCell (SDM Z) hX (SDM U) w m l).hom.app A ≫
          (etalePullback hX (SDM U) m).map k) ≫
      (etalePullbackCell hX (SDM U) (SDM V) m (schemeStackMap h) μ).inv.app B := by
  have hp := etalePullbackCell_paste (SDM Z) hX (SDM U) (SDM V) w m l (schemeStackMap h) μ
    (eqToIso (schemeStackMap_comp_eq h gU)) l' (by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _) A
  have hn := (etalePullbackCell hX (SDM U) (SDM V) m (schemeStackMap h) μ).inv.naturality k
  rw [Functor.comp_map] at hn
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Reexpress a cell by the two isomorphisms used for ordinary module pullback. -/
theorem etalePullbackCell_compIso {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (w : StackInGroupoids.Hom Y X) (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w))
    (A : DifferentialStackModules X) :
    (etalePullbackCell hX hY hZ w m l).hom.app A =
      (dmModulePullbackTwoIso hX hZ l A).hom ≫
        (dmModulePullbackCompIso hX hY hZ w m A).hom := by
  unfold dmModulePullbackTwoIso dmModulePullbackCompIso
  rw [etalePullbackCell_eq, HodgeAtoms.etaleModuleTwoIso_eq, HodgeAtoms.etaleModuleCompIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.app_hom]

/-- Cell comparison in the composite form of the ringed-topos mate. -/
theorem etalePullbackCell_modulePullback {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (w : StackInGroupoids.Hom Y X) (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp w))
    (A : DifferentialStackModules X) :
    (etalePullbackCell hX hY hZ w m l).hom.app A =
      (Sheaf.modulePullbackTwoIso.{u + 1} ((etaleRingedToposTwoCellIso hX hZ l).trans
        (etaleRingedToposCompositionIso w m hX hY hZ))).hom.app A ≫
      (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism w hX hY)
        (inducedEtaleRingedToposMorphism m hY hZ)).hom.app A := by
  have e := mpTwoIso_trans (etaleRingedToposTwoCellIso hX hZ l)
    (etaleRingedToposCompositionIso w m hX hY hZ)
  rw [etalePullbackCell_eq, e]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]

/-- Pasting written in terms of ordinary pullback of modules and the ringed-topos mate. -/
theorem etalePullbackCell_paste_dm {Z U V : Scheme.{u}} {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (w : StackInGroupoids.Hom X (schemeStack Z))
    (m : StackInGroupoids.Hom (schemeStack U) X)
    (v : StackInGroupoids.Hom (schemeStack V) X)
    (h : V ⟶ U) (gU : U ⟶ Z)
    (μ : Cell(schemeStack V, X; v, (schemeStackMap h).vcomp m))
    (l : Cell(schemeStack U, schemeStack Z; schemeStackMap gU, m.vcomp w))
    (l' : Cell(schemeStack V, schemeStack Z; schemeStackMap (h ≫ gU), v.vcomp w))
    (A : DifferentialStackModules (schemeStack Z)) (B : DifferentialStackModules X)
    (k : dmModulePullbackObj (SDM Z) hX w A ⟶ B) :
    let F := etalePullback (SDM U) (SDM V) (schemeStackMap h)
    let G := etalePullback hX (SDM U) m
    let H := etalePullback hX (SDM V) v
    let Φ : F.obj (G.obj B) ⟶ H.obj B :=
      (etalePullbackCell hX (SDM U) (SDM V) m (schemeStackMap h) μ).inv.app B
    (dmModulePullbackTwoIso (SDM Z) (SDM V) l' A).hom ≫
      (dmModulePullbackCompIso (SDM Z) hX (SDM V) w v A).hom ≫ H.map (X := dmModulePullbackObj (SDM Z) hX w A) (Y := B) k =
    (etalePullbackCell (SDM Z) (SDM U) (SDM V) (schemeStackMap gU) (schemeStackMap h)
      (eqToIso (schemeStackMap_comp_eq h gU))).hom.app A ≫
    F.map (X := dmModulePullbackObj (SDM Z) (SDM U) (schemeStackMap gU) A) (Y := G.obj B) ((dmModulePullbackTwoIso (SDM Z) (SDM U) l A).hom ≫
      (dmModulePullbackCompIso (SDM Z) hX (SDM U) w m A).hom ≫ G.map (X := dmModulePullbackObj (SDM Z) hX w A) (Y := B) k) ≫ Φ := by
  intro F G H Φ
  have hp := etalePullbackCell_paste_map hX w m v h gU μ l l' A B k
  rw [etalePullbackCell_compIso (SDM Z) hX (SDM V),
    etalePullbackCell_compIso (SDM Z) hX (SDM U), Category.assoc, Category.assoc
      (dmModulePullbackTwoIso (SDM Z) (SDM U) l A).hom] at hp
  exact hp

/-- The direct comparison over a composite agrees with the iterated comparison over its factors. -/
theorem chartPullbackComparisonHom_arrow
    {Z U V : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (A : DifferentialStackModules (schemeStack Z))
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU))
    (v : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace X)) (h : V ⟶ U)
    (μ : Cell(schemeStack V, ofAlgSpace X; v, (schemeStackMap h).vcomp uMap))
    (eV : Cell(schemeStack V, schemeStack Z;
      v.vcomp (algebraicSpaceStackMap g), schemeStackMap (h ≫ gU))) :
    let hX := algebraicSpace_isDeligneMumford X
    let B := dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Z) hP fP A)
    let F := etalePullback (SDM U) (SDM V) (schemeStackMap h)
    let MU := dmModulePullbackObj hX (SDM U) uMap B
    let MV := dmModulePullbackObj hX (SDM V) v B
    let Φ : F.obj MU ⟶ MV :=
      (etalePullbackCell hX (SDM U) (SDM V) uMap (schemeStackMap h) μ).inv.app B
    chartPullbackComparisonHom hP fP X r g eg A v (h ≫ gU) eV =
      (etalePullbackCell (SDM Z) (SDM U) (SDM V) (schemeStackMap gU) (schemeStackMap h)
        (eqToIso (schemeStackMap_comp_eq h gU))).hom.app A ≫
      F.map (X := dmModulePullbackObj (SDM Z) (SDM U) (schemeStackMap gU) A) (Y := MU)
        (chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp) ≫ Φ := by
  intro hX B F MU MV Φ
  exact etalePullbackCell_paste_dm hX (r.vcomp fP) uMap v h gU μ
    (eComp.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uMap eg.symm)
    (eV.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v eg.symm)
    A B (dmModulePullbackCompIso (SDM Z) hP hX fP r A).hom

end HodgeAtoms.Stack
