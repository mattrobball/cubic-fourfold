module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- The canonical map from the derived pullback of a single in degree
zero to the single on a composite is invertible for finite locally free
coefficients on the intermediate stack. -/
theorem etaleSingleComposite_isIso
    {U Y Z : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (k : StackInGroupoids.Hom Z U)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hZ : IsDeligneMumford Z)
    (A : Mod[Y]) :
    let P := modulePullback.{u + 1} (Ring[Y]) (Ring[U]) E[F, hY, hU]
    SheafOfModules.isFiniteLocallyFree (Oet[U]) (P.obj A) →
    IsIso (ringedToposSinglePullbackComparison E[k,hU,hZ] 0 (P.obj A) ≫
      (Single[Z]).map ((etaleModuleCompIso F k hY hU hZ).inv.app A)) := by
  intro P h
  have h₀ : IsIso (ringedToposSinglePullbackComparison E[k,hU,hZ] 0 (P.obj A)) :=
    singlePullbackIsIsoOfFiniteLocallyFree (Ring[U]) (Ring[Z]) E[k,hU,hZ] (P.obj A) h
  infer_instance

end HodgeAtoms
