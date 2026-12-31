module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.trace

public section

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

local notation "Oet[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" =>
  Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "ωs[" p "]" =>
  schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- The derived trace of a descended nodal trace descent is the literal truncation
composite from the sheaf trace. -/
theorem NodalTraceData.trace_eq
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceData f hX hS tr) :
    D.trace =
      ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
          (nodalLineImage f hX hS D.line) ≫ D.truncation.hom ≫
        (Single[S]).map D.sheafTrace := by
  rfl

/-- A normalized nodal trace chart comparison transports the derived trace equation. -/
theorem NodalTraceChartComparison.isNormalized_transportsTrace_eq
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    {tr : SchemeNodalTraceFamily.{u}} {τ : nodalLineImage f hX hS ω ⟶ Unit[S]}
    (h : c.isNormalized tr τ) :
    (L(E[U.toBase, hS, DM[U.base]])).map τ ≫
        etaleStructureSheafPullback U.toBase hS (DM[U.base]) =
      c.image.hom ≫ U.etaleTrace tr := by
  exact h.2.2.2

/-- The image component of a normalized nodal trace chart comparison identifies the
forward map with the chart base-change comparison. -/
theorem NodalTraceChartComparison.normalizedImage_image_comp_eq
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    (h : c.normalizedImage) [PrestableFamily U.family] :
    c.image.hom ≫ (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family] =
      nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
          ((Shift[X]).obj ω) ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap U.family)
          (DM[U.base]) (DM[U.curve]))).map c.shifted.hom := by
  exact h.2.2

end HodgeAtoms
