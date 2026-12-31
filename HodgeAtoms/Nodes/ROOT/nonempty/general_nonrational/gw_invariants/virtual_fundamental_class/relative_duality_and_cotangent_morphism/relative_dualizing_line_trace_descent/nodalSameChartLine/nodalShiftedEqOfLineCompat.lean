module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalTriangleFactorEq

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
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem nodalShiftedEqOfLineCompat {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (W : NodalSchemeChart f)
    (tB : StackInGroupoids.Hom (schemeStack W.base) S)
    (tC : StackInGroupoids.Hom (schemeStack W.curve) X)
    (cart : Square[(schemeStack W.curve).toSchPseudofunctor;
      tC, schemeStackMap W.family; f, tB])
    (rUU : NodalChartRefinement W W) (hbaseMapUU : rUU.baseMap = 𝟙 W.base)
    (hcurveMapUU : rUU.curveMap = 𝟙 W.curve)
    (α : Cell(schemeStack W.base, S; W.toBase, tB))
    (κ : Cell(schemeStack W.curve, X; W.toCurve, tC))
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ f ≪≫
        cartesianSquareCell cart = cartesianSquareCell W.cartesian ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap W.family) α) :
      (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve, tB, tC,
          W.family, W.prestable, cart⟩).shifted.hom =
        (dmEtaleDerivedTwoMorphism hX (DM[W.curve]) κ).inv.app
            ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.data.line) ≫
          (D.data.chart W).shifted.hom := by
  letI : PrestableFamily W.family := W.prestable
  obtain ⟨bmU, cmU, cartU, bcU, ccU, cohU⟩ := rUU
  dsimp only [] at hbaseMapUU hcurveMapUU
  subst hbaseMapUU
  subst hcurveMapUU
  let rR : NodalChartRefinement W ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
    tB, tC, W.family, W.prestable, cart⟩ :=
    ⟨𝟙 W.base, 𝟙 W.curve, cartU, bcU ≪≫ α, ccU ≪≫ κ, by
      have h₁ := congrArg Iso.hom cohU
      have h₂ := congrArg Iso.hom h
      apply Iso.ext
      simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, asIso_hom] at h₁ h₂ ⊢
      rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
        h₂, ← Category.assoc, h₁, Category.assoc]⟩
  have hLCr := D.lineCompatibility rR
  have hLCself := D.lineCompatibility
    (⟨𝟙 W.base, 𝟙 W.curve, cartU, bcU, ccU, cohU⟩ :
      NodalChartRefinement W W)
  rw [NodalChartRefinement.lineCompatibility_def] at hLCr hLCself
  dsimp only [rR] at hLCr hLCself
  have hEqTapp := nodalTriangleFactorEq (hX := hX) W tC (ccU ≪≫ κ) ccU κ rfl D.data.line
  rw [← hLCr, hEqTapp, Category.assoc, hLCself]

end HodgeAtoms
