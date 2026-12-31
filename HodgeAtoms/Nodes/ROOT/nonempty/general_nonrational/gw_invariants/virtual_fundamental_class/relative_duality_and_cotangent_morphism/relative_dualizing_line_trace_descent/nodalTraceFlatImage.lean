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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.imageCompatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_flat_base_change_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.image_equation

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


local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- For nodal trace data on f with shifted line compatibility on all refinements, every refinement flat on the base satisfies the scheme derived flat base change comparison and the direct image compatibility equation. -/
theorem nodalTraceFlatImage (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (D : NodalTraceData f hX hS tr)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D.chart U) (D.chart V))
    {U V} (r : NodalChartRefinement U V) (h : Flat r.baseMap) :
    r.imageCompatibility (D.chart U) (D.chart V) := by
  rw [NodalChartRefinement.imageCompatibility_def]
  constructor
  · as_aux_lemma =>
      have := U.baseCompact
      have := U.baseQuasiSeparated
      have := U.prestable
      have : CompactSpace U.curve :=
      (AlgebraicGeometry.quasiCompact_iff_compactSpace U.family).1 inferInstance
      have : QuasiSeparatedSpace U.curve :=
      AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated U.family
      have := V.baseCompact
      have := V.baseQuasiSeparated
      exact nodalLineFlatBaseChangeAgreement U.family r.baseMap r.curveMap V.family r.cartesian
  · have hn : ∀ W, (D.chart W).normalizedImage :=
      fun W => NodalTraceChartComparison.isNormalized_normalizedImage (D.normalizedChart W)
    refine Eq.trans ?_ (nodalTraceRefinement_image_eq f hX hS D.line D.chart hn r (hc r))
    refine congrArg₂ CategoryStruct.comp ?_ ?_
    · as_aux_lemma => rfl
    refine congrArg₂ CategoryStruct.comp ?_ ?_
    · as_aux_lemma => rfl
    refine congrArg₂ CategoryStruct.comp ?_ ?_
    · as_aux_lemma => rfl
    refine congrArg (J[V.base]).map ?_
    refine congrArg₂ CategoryStruct.comp ?_ ?_
    · as_aux_lemma =>
        let : PrestableFamily U.family := U.prestable
        let m := Scheme.Modules.derivedPushforwardBaseChange U.family V.family r.baseMap
          r.curveMap ⟨r.cartesian.w⟩
        refine congrArg₂ (γ := type_of% (m.app As[U.curve,U.family]))
          (fun (t : type_of% m) (h : U.family ≫ 𝟙 U.base = U.family) =>
          NatTrans.app t ((DerivedCategory.singleFunctor (Scheme.Modules U.curve) (-1)).obj
            (schemeNodalDualizingLine (𝟙 U.base) U.family U.family h))) ?_ ?_
        · rfl
        · rfl
    refine congrArg (Stacks.Duality.derivedPushforward V.family).map ?_
    as_aux_lemma => rfl

end HodgeAtoms
