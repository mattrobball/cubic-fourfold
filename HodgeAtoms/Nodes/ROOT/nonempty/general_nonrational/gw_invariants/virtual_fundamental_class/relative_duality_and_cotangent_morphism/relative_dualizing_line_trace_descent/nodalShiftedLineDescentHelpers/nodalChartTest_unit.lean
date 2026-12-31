module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

private theorem nodalUnitCell_comp {Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {a b c : StackInGroupoids.Hom Y X}
    (e : Cell(Y, X; a,b)) (d : Cell(Y, X; b,c)) :
    etaleModuleTwoIso (e ≪≫ d) hX hY =
      etaleModuleTwoIso e hX hY ≪≫ etaleModuleTwoIso d hX hY := by
  have H := etalePullbackTwoIso_trans hX hY e d
  rw [etalePullbackTwoIso_eq, etalePullbackTwoIso_eq, etalePullbackTwoIso_eq] at H
  rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq]
  exact H

private theorem nodalUnitCell_read {Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : Mod[X]) (M : Mod[Y]) (v : StackInGroupoids.Hom Y X)
    (b : (P(E[v,hX,hY])).obj L ≅ M)
    {g : StackInGroupoids.Hom Y X} (e : Cell(Y, X; g, v))
    (i : StackInGroupoids.Hom Y Y) (hi : i = Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) :
    let δ : Cell(Y, Y; i, Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) := eqToIso hi
    let e' := e ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hi.symm) v
    (etaleModuleTwoIso e' hX hY).hom.app L ≫
      ((etaleModuleCompIso v i hX hY hY).hom.app L ≫ (P(E[i,hY,hY])).map b.hom) ≫
        (etaleModuleTwoIso δ hY hY).hom.app M ≫ (etaleModuleIdIso Y hY).hom.app M =
      (etaleModuleTwoIso e hX hY).hom.app L ≫ b.hom := by
  subst i
  let j := Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor
  let u := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v).symm
  have hc := nodalUnitCell_comp hX hY e u
  have hnat := (etaleModuleIdIso Y hY).hom.naturality b.hom
  dsimp only [Functor.id_map] at hnat
  intro δ e'
  have he : e' = e ≪≫ u := by
    apply Iso.ext
    simp only [e', u, Iso.trans_hom, Bicategory.whiskerRightIso_hom, eqToIso.hom,
      eqToHom_refl, Bicategory.id_whiskerRight]
    erw [Category.comp_id]
  have hd : δ = Iso.refl _ := by rfl
  rw [he, hd, etaleModuleTwoIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    hc, Iso.trans_hom, NatTrans.comp_app, Category.assoc, Category.assoc,
    hnat, ← Category.assoc ((etaleModuleCompIso v j hX hY hY).hom.app L),
    ← Category.assoc ((etaleModuleTwoIso u hX hY).hom.app L),
    etaleModule_leftUnit_cancel hX hY v L, Category.id_comp]

theorem nodalChartTest_unit (hX : IsDeligneMumford X) (L : Mod[X]) (V : NodalSchemeChart f)
    (b : (P(E[V.toCurve,hX,DM[V.curve]])).obj L ≅ V.etaleLine)
    {g : StackInGroupoids.Hom (schemeStack V.curve) X}
    (e : Cell(schemeStack V.curve, X; g, V.toCurve)) :
    let δ := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack V.curve).toSchPseudofunctor)
      (G := (schemeStack V.curve).toSchPseudofunctor)) _ _ (schemeStackMap_id_eq V.curve)
    let e' := e ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) V.toCurve).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V.curve).toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor)) _ _ (schemeStackMap_id_eq V.curve).symm) V.toCurve
    (etaleModuleTwoIso e' hX DM[V.curve]).hom.app L ≫
      nodalLineAtTest hX L V b (𝟙 V.curve) ≫
        (etaleModuleTwoIso δ DM[V.curve] DM[V.curve]).hom.app V.etaleLine ≫
        (etaleModuleIdIso (schemeStack V.curve) DM[V.curve]).hom.app V.etaleLine =
      (etaleModuleTwoIso e hX DM[V.curve]).hom.app L ≫ b.hom := by
  intro δ e'
  rw [nodalLineAtTest_def]
  exact nodalUnitCell_read (Y := schemeStack V.curve) hX DM[V.curve] L V.etaleLine V.toCurve b e
    (schemeStackMap (𝟙 V.curve)) (schemeStackMap_id_eq V.curve)

end HodgeAtoms


