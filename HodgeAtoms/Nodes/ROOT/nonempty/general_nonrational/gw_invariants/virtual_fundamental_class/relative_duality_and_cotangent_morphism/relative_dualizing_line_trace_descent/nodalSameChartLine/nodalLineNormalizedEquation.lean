module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized.api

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
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)

theorem nodalLineNormalizedEquation {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (W : NodalSchemeChart f) :
    letI := W.prestable
    let c := D.data.chart W
    let s := nativeEtaleSingleComparison W.curve (-1) ωs[W.family]
    IsIso s ∧ c.shifted.hom ≫ s =
      ringedToposSinglePullbackComparison E[W.toCurve, hX, DM[W.curve]] (-1) D.data.line ≫
        (DerivedCategory.singleFunctor (Mod[schemeStack W.curve]) (-1)).map c.line.hom := by
  have h := (NodalTraceChartComparison.normalizedLine_iff (D.data.chart W)).mp
    (NodalTraceChartComparison.isNormalized_normalizedLine (D.data.normalizedChart W))
  exact ⟨h.1, h.2.trans (shiftedLinePullback_def E[W.toCurve, hX, DM[W.curve]] D.data.line W.etaleLine (D.data.chart W).line.hom)⟩

end HodgeAtoms
