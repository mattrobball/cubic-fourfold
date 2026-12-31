module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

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

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "pt[" k "]" => ULift.up (Discrete.mk k)
private theorem nodalRefinementTransport (U V : NodalSchemeChart f) (R : Scheme.{u})
    (a x : R ⟶ U.curve) (b b' y : R ⟶ V.curve)
    (c c' : R ⟶ U.base) (d' : R ⟶ V.base)
    (hb : b = b') (hc : c = c') (hd : b ≫ V.family = d')
    (dv : pt[b] ⟶ pt[b'])
    (p : pt[a ≫ U.family] ⟶ pt[c]) (p' : pt[a ≫ U.family] ⟶ pt[c'])
    (q' : pt[b' ≫ V.family] ⟶ pt[d'])
    (i : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[x] ⟶ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[y])
    (e : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[a] ⟶ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[b])
    (α : (U.toBase.app ⟨op R⟩).toFunctor.obj pt[c] ⟶ (V.toBase.app ⟨op R⟩).toFunctor.obj pt[b ≫ V.family])
    (β : (U.toBase.app ⟨op R⟩).toFunctor.obj pt[c'] ⟶ (V.toBase.app ⟨op R⟩).toFunctor.obj pt[d'])
    (pu : pt[x ≫ U.family] ⟶ pt[c]) (pu' : pt[x ≫ U.family] ⟶ pt[c'])
    (pv : pt[y ≫ V.family] ⟶ pt[b ≫ V.family]) (pv' : pt[y ≫ V.family] ⟶ pt[d'])
    (h : ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map p ≫ α =
      (f.app ⟨op R⟩).toFunctor.map e ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[b]) )
    (h' : ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map p' ≫ β =
      (f.app ⟨op R⟩).toFunctor.map (e ≫ (V.toCurve.app ⟨op R⟩).toFunctor.map dv) ≫
        ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[b']) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map q')
    (hi : (f.app ⟨op R⟩).toFunctor.map i ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map pv =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map pu ≫ α) :
    (f.app ⟨op R⟩).toFunctor.map i ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map pv' =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map pu' ≫ β := by
  subst b' c' d'
  erw [show dv = 𝟙 _ from Discrete.hom_eq, show q' = 𝟙 _ from Discrete.hom_eq,
    CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id,
    Category.comp_id, show p' = p from Discrete.hom_eq] at h'
  have he : α = β := by
    apply (cancel_epi ((U.toBase.app ⟨op R⟩).toFunctor.map p)).mp
    apply (cancel_epi ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a])).mp
    exact h.trans h'.symm
  rw [show pu' = pu from Discrete.hom_eq, show pv' = pv from Discrete.hom_eq, ← he]
  exact hi


private theorem nodalRefinementPoint {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    {R : Scheme.{u}} (y : R ⟶ V.curve) (d : R ⟶ V.base) (h : y ≫ V.family = d) :
    ∃ (hx : (y ≫ r.curveMap) ≫ U.family = d ≫ r.baseMap)
      (i : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[y ≫ r.curveMap] ≅ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[y]),
      (f.app ⟨op R⟩).toFunctor.map i.hom ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫
        (V.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ V.base => pt[z]) h)) =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y ≫ r.curveMap]) ≫
        (U.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ U.base => pt[z]) hx)) ≫
        ((r.baseCell.hom.as.app ⟨op R⟩).toNatTrans.app pt[d]) := by
  subst d
  refine ⟨by rw [Category.assoc, r.cartesian.w, Category.assoc],
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.curveCell ⟨op R⟩)).app pt[y], ?_⟩
  erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  have H := refinement_coheres_pt U V r.baseMap r.curveMap r.cartesian.w r.baseCell r.curveCell
    (schemeNodalSquareCell r.cartesian) (congrArg Iso.hom r.coheres) R y
  simp only [cartesianSquareCell_eq_comm, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom] at H ⊢
  exact H

theorem nodalChartRelated_refinement {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    {R : Scheme.{u}} (q y : R ⟶ V.curve) (hy : y ≫ V.family = q ≫ V.family)
    (δ : Cell(schemeStack V.curve, schemeStack V.curve;
      𝟙 (schemeStack V.curve).toSchPseudofunctor, schemeStackMap (𝟙 V.curve))) :
    let e := r.curveCell ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) V.toCurve).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ V.toCurve
    nodalChartRelated U V (baseCellOfCurveCell U V r.curveMap (𝟙 V.curve) e) q
      (y ≫ r.curveMap) y := by
  intro e
  obtain ⟨hx,i,hi⟩ := nodalRefinementPoint r y _ hy
  have hc : (q ≫ V.family) ≫ r.baseMap = q ≫ r.curveMap ≫ U.family := by
    rw [r.cartesian.w, Category.assoc]
  have hd : q ≫ V.family = q ≫ 𝟙 V.curve ≫ V.family := by rw [Category.id_comp]
  rw [nodalChartRelated_iff]
  refine ⟨hx.trans hc, hy.trans hd, i, ?_⟩
  let dv := (δ.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]
  have he : (e.hom.as.app ⟨op R⟩).toNatTrans.app pt[q] =
      (r.curveCell.hom.as.app ⟨op R⟩).toNatTrans.app pt[q] ≫
        (V.toCurve.app ⟨op R⟩).toFunctor.map dv := by
    change (r.curveCell.hom.as.app ⟨op R⟩).toNatTrans.app pt[q] ≫
      𝟙 _ ≫ (V.toCurve.app ⟨op R⟩).toFunctor.map dv = _
    rw [Category.id_comp]
  have h2 := baseCellOfCurveCell_app U V r.curveMap (𝟙 V.curve) e R q
  rw [he] at h2
  have H := refinement_coheres_pt U V r.baseMap r.curveMap r.cartesian.w r.baseCell r.curveCell
      (schemeNodalSquareCell r.cartesian) (congrArg Iso.hom r.coheres) R q
  simp only [cartesianSquareCell_eq_comm, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom] at H
  exact nodalRefinementTransport U V R (q ≫ r.curveMap) _ q _ y _ _ _ (Category.comp_id q).symm
    hc hd dv _ _ _ i.hom _ _ _ _ _ _ _
    H.symm h2 hi
end HodgeAtoms

