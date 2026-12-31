module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.isNormalizedBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.image_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.native_etale_structure_sheaf_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.equationStep

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0


local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- On a refinement with affine new base and either affine old base or open base map, the chart image followed by normalized trace pulls back to the corresponding composite on the refinement under shifted line compatibility. -/
theorem nodalTraceRefinementEquation (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hi : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) line)
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) line)
    (hn : ∀ U, (chart U).normalizedLine ∧ (chart U).normalizedImage)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (chart U) (chart V))
    {U V} (r : NodalChartRefinement U V) (hv : IsAffine V.base)
    (h : IsAffine U.base ∨ IsOpenImmersion r.baseMap) :
    let K := nodalLineImage f hX hS line
    let α := fun U => (chart U).image.hom ≫ U.etaleTrace tr
    (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app K ≫
        (L(E[schemeStackMap r.baseMap,DM[U.base],DM[V.base]])).map (α U) ≫
          etaleStructureSheafPullback (schemeStackMap r.baseMap) (DM[U.base]) (DM[V.base]) = α V := by
  haveI : PrestableFamily U.family := U.prestable
  haveI : PrestableFamily V.family := V.prestable
  haveI : CompactSpace U.base := U.baseCompact
  haveI : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
  haveI : CompactSpace V.base := V.baseCompact
  haveI : QuasiSeparatedSpace V.base := V.baseQuasiSeparated
  haveI : CompactSpace U.curve := (quasiCompact_iff_compactSpace U.family).1 inferInstance
  haveI : QuasiSeparatedSpace U.curve := quasiSeparatedSpace_of_quasiSeparated U.family
  have hsq : SchemeNodalTraceBaseChangeSquare tr r.cartesian :=
    IsNormalizedSchemeTraceFamily_baseChange tr htr U.family r.baseMap r.curveMap V.family
      r.cartesian
  have himg := nodalTraceRefinement_image_eq f hX hS line chart (fun W => (hn W).2) r (hc r)
  have hunit := nativeEtaleStructureSheaf_pullback_universe r.baseMap
  have hnat := (nativeEtaleDerivedPullbackComparison r.baseMap).naturality (tr.trace U.family)
  dsimp only
  rw [NodalSchemeChart.etaleTrace_def U tr, NodalSchemeChart.etaleTrace_def V tr]
  refine nodalTraceRefinementEquation_assembly
    (J_U := nativeZariskiDerivedLift U.base ⋙ L(etaleZariskiRingedToposMorphism U.base))
    (L := L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]]))
    (Ls := @Functor.totalLeftDerived _ _ _ _ _ _
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback r.baseMap) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso (Scheme.Modules U.base) (ComplexShape.up ℤ)) _
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback r.baseMap).choose)
    (J_V := nativeZariskiDerivedLift V.base ⋙ L(etaleZariskiRingedToposMorphism V.base))
    (trU := tr.trace U.family)
    (trV := tr.trace V.family)
    (a := (Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap r.curveMap
        ⟨r.cartesian.w⟩).app ((DerivedCategory.singleFunctor (Scheme.Modules U.curve) (-1)).obj
          (schemeNodalDualizingLine (𝟙 _) U.family U.family (Category.comp_id U.family))))
    (b := (Stacks.Duality.derivedPushforward V.family).map
        (schemeShiftedLinePullback U.family V.family r.baseMap r.curveMap r.cartesian U.prestable))
    (q := (Scheme.Modules.derivedPullbackStructureSheafIso r.baseMap).hom)
    (imageU := (chart U).image.hom)
    (nativeU := nativeEtaleStructureSheaf U.base)
    (triInv := (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
      r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app (nodalLineImage f hX hS line))
    (imageV := (chart V).image.hom)
    (pb := etaleStructureSheafPullback (schemeStackMap r.baseMap) (DM[U.base]) (DM[V.base]))
    (nativeV := nativeEtaleStructureSheaf V.base)
    (compY := (nativeEtaleDerivedPullbackComparison r.baseMap).app
      (Scheme.Modules.derivedStructureSheaf U.base))
    (compX := (nativeEtaleDerivedPullbackComparison r.baseMap).app
      ((Stacks.Duality.derivedPushforward U.family).obj
        ((DerivedCategory.singleFunctor (Scheme.Modules U.curve) (-1)).obj
          (schemeNodalDualizingLine (𝟙 _) U.family U.family (Category.comp_id U.family)))))
    (hunit := hunit)
    (hnat := hnat)
    (hsq := hsq.eq)
    (himg := himg)

end HodgeAtoms

