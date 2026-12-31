module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.unit_all.api

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The pullback map of the structure sheaf in degree zero is the degree-zero pullback comparison
followed by the unit comparison of the module pullback. -/
theorem etaleStructureSheafPullback_def
    {S T : StackInGroupoids.{u}} (a : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) (inducedEtaleRingedToposMorphism a hS hT)
    etaleStructureSheafPullback a hS hT =
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism a hS hT) 0
          (SheafOfModules.unit (ringCatSheaf (Oet[S]))) ≫
        (DerivedCategory.singleFunctor (HodgeAtoms.Stack.DifferentialStackModules T) 0).map
          (Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T])
            (inducedEtaleRingedToposMorphism a hS hT))) := by
  rfl


open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The chart transports the trace if the derived pullback of the trace followed by the structure map equals the image comparison followed by the chart trace. -/
theorem NodalTraceChartComparison.transportsTrace_of_eq
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U)
    (tr : SchemeNodalTraceFamily.{u}) (τ : nodalLineImage f hX hS ω ⟶ Unit[S])
    (h : (L(E[U.toBase,hS,DM[U.base]])).map τ ≫ etaleStructureSheafPullback U.toBase hS (DM[U.base]) =
        c.image.hom ≫ U.etaleTrace tr) : c.transportsTrace tr τ :=
  ⟨nativeEtaleStructureSheaf_isIso_universe U.base, h⟩

end HodgeAtoms
