module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))

theorem NodalTraceChartComparison.isNormalized_normalizedImage
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    {tr : SchemeNodalTraceFamily.{u}} {τ : nodalLineImage f hX hS ω ⟶ Unit[S]}
    (h : c.isNormalized tr τ) : c.normalizedImage := by
  exact h.2.1


/-- A normalized chart comparison is normalized on the line. -/
theorem NodalTraceChartComparison.isNormalized_normalizedLine
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    {tr : SchemeNodalTraceFamily.{u}} {τ : nodalLineImage f hX hS ω ⟶ Unit[S]}
    (h : c.isNormalized tr τ) : c.normalizedLine := h.1

/-- Combine the line, direct image and trace conditions on a chart. -/
theorem NodalTraceChartComparison.isNormalized_of_parts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    {tr : SchemeNodalTraceFamily.{u}} {τ : nodalLineImage f hX hS ω ⟶ Unit[S]}
    (hl : c.normalizedLine) (hi : c.normalizedImage) (ht : c.transportsTrace tr τ) :
    c.isNormalized tr τ := ⟨hl, hi, ht⟩

end HodgeAtoms
