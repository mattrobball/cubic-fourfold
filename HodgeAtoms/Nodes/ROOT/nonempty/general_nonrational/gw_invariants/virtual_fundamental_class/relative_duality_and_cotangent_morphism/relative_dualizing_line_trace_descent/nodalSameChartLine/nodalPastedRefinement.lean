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

open CategoryTheory.Bicategory in
theorem nodalSquarePastingChangeLeft {B : Type*} [Bicategory B] {C T X S Y U : B}
    {q : C ⟶ T} {x x' : C ⟶ Y} {t t' : T ⟶ U} {f : X ⟶ S}
    {k : Y ⟶ X} {g : U ⟶ S} {p : Y ⟶ U}
    (a : k ≫ f ⟶ p ≫ g) (b : x ≫ p ⟶ q ≫ t) (b' : x' ≫ p ⟶ q ≫ t')
    (κ : x ⟶ x') (γ : t ⟶ t') (h : κ ▷ p ≫ b' = b ≫ q ◁ γ) :
    κ ▷ k ▷ f ≫ rightAdjointSquare.hcomp a b' =
      rightAdjointSquare.hcomp a b ≫ q ◁ (γ ▷ g) := by
  unfold rightAdjointSquare.hcomp
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight, Category.assoc, associator_naturality_middle]
  simp only [Category.assoc]

open CategoryTheory.Bicategory in
theorem nodalSquarePastingRefinement {B : Type*} [Bicategory B] {C T X S Y U Z V : B}
    {q : C ⟶ T} {x : C ⟶ Y} {t : T ⟶ U} {f : X ⟶ S}
    {k : Y ⟶ X} {g : U ⟶ S} {p : Y ⟶ U} {u : Z ⟶ C} {v : V ⟶ T} {r : Z ⟶ V}
    {x' : Z ⟶ Y} {t' : V ⟶ U}
    (a : k ≫ f ⟶ p ≫ g) (b : x ≫ p ⟶ q ≫ t) (c : u ≫ q ⟶ r ≫ v)
    (b' : x' ≫ p ⟶ r ≫ t') (κ : u ≫ x ⟶ x') (γ : v ≫ t ⟶ t')
    (h : κ ▷ p ≫ b' = rightAdjointSquare.hcomp b c ≫ r ◁ γ) :
    ((α_ u x k).inv ≫ κ ▷ k) ▷ f ≫ rightAdjointSquare.hcomp a b' =
      rightAdjointSquare.hcomp (rightAdjointSquare.hcomp a b) c ≫
        r ◁ ((α_ v t g).inv ≫ γ ▷ g) := by
  apply (cancel_epi ((α_ u x k).hom ▷ f)).mp
  rw [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc,
    nodalSquarePastingChangeLeft a _ b' κ γ h, ← Category.assoc,
    nodalSquarePastingAssoc, whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

theorem nodalPastedRefinement {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {p : StackInGroupoids.Hom Y T}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    (sq : Square[Y.toSchPseudofunctor; k, p; f, g])
    {W V : NodalSchemeChart p} (r : NodalChartRefinement W V)
    (U : Square[(schemeStack W.curve).toSchPseudofunctor;
      W.toCurve.vcomp k, schemeStackMap W.family; f, W.toBase.vcomp g])
    (U' : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp g])
    (hu : (cartesianSquareCell U).hom = Bicategory.rightAdjointSquare.hcomp
      (B := SchPseudofunctor.{u}) (cartesianSquareCell sq).hom (cartesianSquareCell W.cartesian).hom)
    (hv : (cartesianSquareCell U').hom = Bicategory.rightAdjointSquare.hcomp
      (B := SchPseudofunctor.{u}) (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom) :
    let cc := (Pseudofunctor.StrongTrans.associator (schemeStackMap r.curveMap) W.toCurve k).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) r.curveCell k
    let bc := (Pseudofunctor.StrongTrans.associator (schemeStackMap r.baseMap) W.toBase g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) r.baseCell g
    ∃ s : NodalChartRefinement (f := f)
        ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
          W.toBase.vcomp g, W.toCurve.vcomp k, W.family, W.prestable, U⟩
        ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
          V.toBase.vcomp g, V.toCurve.vcomp k, V.family, V.prestable, U'⟩,
      s.baseMap = r.baseMap ∧ s.curveMap = r.curveMap ∧
      HEq s.curveCell cc ∧ HEq s.baseCell bc := by
  intro cc bc
  refine ⟨⟨r.baseMap, r.curveMap, r.cartesian, bc, cc, ?_⟩, rfl, rfl, HEq.rfl, HEq.rfl⟩
  apply Iso.ext
  simp only [Iso.trans_hom, asIso_hom, hu, hv]
  exact nodalSquarePastingRefinement (B := SchPseudofunctor.{u})
    (q := schemeStackMap W.family) (r := schemeStackMap V.family)
    (u := schemeStackMap r.curveMap) (v := schemeStackMap r.baseMap)
    (p := p) (f := f) (k := k) (g := g)
    (x := W.toCurve) (x' := V.toCurve) (t := W.toBase) (t' := V.toBase)
    (cartesianSquareCell sq).hom (cartesianSquareCell W.cartesian).hom
    (schemeNodalSquareCell r.cartesian).hom (cartesianSquareCell V.cartesian).hom
    r.curveCell.hom r.baseCell.hom (congrArg Iso.hom r.coheres)

end HodgeAtoms
