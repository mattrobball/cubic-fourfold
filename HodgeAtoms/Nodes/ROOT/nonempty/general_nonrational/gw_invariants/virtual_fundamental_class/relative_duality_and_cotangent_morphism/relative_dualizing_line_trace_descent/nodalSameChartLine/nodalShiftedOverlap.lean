module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalLineNormalizedEquation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalSquarePastingAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalChartLineTwoCell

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

set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

theorem nodalChartRatio.{uA, uB, vA, vB} {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] (F : A ⥤ B)
    {X Y M : A} {X' Y' N : B} (a : X ≅ M) (b : Y ≅ M)
    (a' : X' ≅ N) (b' : Y' ≅ N)
    (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') {d : F.obj M ⟶ N}
    (ha : i.inv ≫ F.map a.hom ≫ d = a'.hom)
    (hb : j.inv ≫ F.map b.hom ≫ d = b'.hom) :
    i.inv ≫ F.map (a.hom ≫ b.inv) ≫ j.hom = a'.hom ≫ b'.inv := by
  apply (cancel_mono b'.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← hb, Iso.hom_inv_id_assoc, F.map_comp, Category.assoc (F.map a.hom), ← F.map_comp_assoc b.inv b.hom,
    Iso.inv_hom_id, F.map_id, Category.id_comp, ha]

theorem nodalShiftedOverlap {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {hY : IsDeligneMumford Y} {hT : IsDeligneMumford T}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (D' : NodalTraceDescent p hY hT tr)
    {W V : NodalSchemeChart p} (r : NodalChartRefinement W V)
    (a : StackInGroupoids.Hom (schemeStack W.base) S)
    (x : StackInGroupoids.Hom (schemeStack W.curve) X)
    (a' : StackInGroupoids.Hom (schemeStack V.base) S)
    (x' : StackInGroupoids.Hom (schemeStack V.curve) X)
    (c : Square[(schemeStack W.curve).toSchPseudofunctor; x, schemeStackMap W.family; f, a])
    (c' : Square[(schemeStack V.curve).toSchPseudofunctor; x', schemeStackMap V.family; f, a'])
    (s : NodalChartRefinement (f := f)
      ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, a, x, W.family, W.prestable, c⟩
      ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, a', x', V.family, V.prestable, c'⟩)
    (hb : s.baseMap = r.baseMap) (hk : s.curveMap = r.curveMap)
    (sCC : Cell(schemeStack V.curve,X;(schemeStackMap r.curveMap).vcomp x,x'))
    (hcc : HEq s.curveCell sCC) :
    let U : NodalSchemeChart f :=
      ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, a, x, W.family, W.prestable, c⟩
    let U' : NodalSchemeChart f :=
      ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve, a', x', V.family, V.prestable, c'⟩
    let i := dmEtaleDerivedTriangleComparison x (schemeStackMap r.curveMap) x' sCC
      (DM[W.curve]) hX (DM[V.curve])
    let j := dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap r.curveMap) V.toCurve
      r.curveCell (DM[W.curve]) hY (DM[V.curve])
    i.inv.app ((Shift[X]).obj D.data.line) ≫
      (L(E[schemeStackMap r.curveMap,DM[W.curve],DM[V.curve]])).map
        ((D.data.chart U).shifted.hom ≫ (D'.data.chart W).shifted.inv) ≫
      j.hom.app ((Shift[Y]).obj D'.data.line) =
      (D.data.chart U').shifted.hom ≫ (D'.data.chart V).shifted.inv := by
  have hs := D.lineCompatibility s
  have hr := D'.lineCompatibility r
  rw [NodalChartRefinement.lineCompatibility_def] at hs hr
  obtain ⟨bm, cm, pb, bc, cc, coh⟩ := s
  dsimp only at hb hk
  subst bm cm
  have hcc' : cc = sCC := eq_of_heq hcc
  subst sCC
  intro U U' i j
  exact nodalChartRatio (L(E[schemeStackMap r.curveMap,DM[W.curve],DM[V.curve]]))
    (D.data.chart U).shifted (D'.data.chart W).shifted
    (D.data.chart U').shifted (D'.data.chart V).shifted
    (i.app ((Shift[X]).obj D.data.line)) (j.app ((Shift[Y]).obj D'.data.line)) hs hr
