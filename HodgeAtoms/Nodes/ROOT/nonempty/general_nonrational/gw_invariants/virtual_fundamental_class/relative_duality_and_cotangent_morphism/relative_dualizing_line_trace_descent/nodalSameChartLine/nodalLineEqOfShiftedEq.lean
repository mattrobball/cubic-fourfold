module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalFinalCalc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalTwoSingleCompEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalLineNormalizedEquation

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁ w

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem nodalLineEqOfShiftedEq {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (W : NodalSchemeChart f)
    (tB : StackInGroupoids.Hom (schemeStack W.base) S)
    (tC : StackInGroupoids.Hom (schemeStack W.curve) X)
    (cart : Square[(schemeStack W.curve).toSchPseudofunctor;
      tC, schemeStackMap W.family; f, tB])
    (κ : Cell(schemeStack W.curve, X; W.toCurve, tC))
    (hshift : (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
        tB, tC, W.family, W.prestable, cart⟩).shifted.hom =
      (dmEtaleDerivedTwoMorphism hX (DM[W.curve]) κ).inv.app
          ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.data.line) ≫
        (D.data.chart W).shifted.hom) :
    (etaleModuleTwoIso κ hX (DM[W.curve])).hom.app D.data.line ≫
      (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, tB, tC,
        W.family, W.prestable, cart⟩).line.hom =
      (D.data.chart W).line.hom := by
  let V : NodalSchemeChart f := ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
    tB, tC, W.family, W.prestable, cart⟩
  have hnormW := nodalLineNormalizedEquation D W
  have hnormV := nodalLineNormalizedEquation D V
  have hn := nodalTwoSingleCompEq (hX := hX) W (DM[W.curve]) tC κ D.data.line
  have hu := hnormW.2
  have hv := hnormV.2
  dsimp only [V] at hv
  have hs := hnormW.1
  let F := DerivedCategory.singleFunctor (Mod[schemeStack W.curve]) (-1)
  let A := (P(E[W.toCurve, hX, DM[W.curve]])).obj D.data.line
  let B := (P(E[tC, hX, DM[W.curve]])).obj D.data.line
  let b : B ≅ W.etaleLine := (D.data.chart V).line
  let a : A ≅ W.etaleLine := (D.data.chart W).line
  let e : A ≅ B := (etaleModuleTwoIso κ hX (DM[W.curve])).app D.data.line
  refine nodalFinalCalc (F := F) (Q1 := A) (Q2 := B) (Q3 := W.etaleLine)
    (a := a.hom) (b := b.hom) (e := e.hom)
    (v := (D.data.chart V).shifted) (w := (D.data.chart W).shifted)
    (t := (dmEtaleDerivedTwoMorphism hX (DM[W.curve]) κ).app
      ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.data.line))
    (rtcA := ringedToposSinglePullbackComparison E[W.toCurve, hX, DM[W.curve]] (-1) D.data.line)
    (rtcB := ringedToposSinglePullbackComparison E[tC, hX, DM[W.curve]] (-1) D.data.line)
    hs hn ?_ hshift ?_
  · exact hv
  · exact hu

end HodgeAtoms
