module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle_public.normedAddCommGroup
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms

/-- In finite dimension, continuous alternating maps form a finite-dimensional vector space.
This follows by embedding them linearly into the finite-dimensional algebraic alternating maps. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf.finite_dimensional_continuous_alternating_map"]
theorem finiteDimensionalContinuousAlternatingMap
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (ι : Type*) [Finite ι] :
    FiniteDimensional 𝕜 (E [⋀^ι]→L[𝕜] F) := by
  let L : (E [⋀^ι]→L[𝕜] F) →ₗ[𝕜] MultilinearMap (RingHom.id 𝕜) (fun _ : ι => E) F :=
    { toFun := fun f => f.toContinuousMultilinearMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective L ?_
  intro a b h
  ext x
  exact congrArg (fun g : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => E) F => g x) h


end HodgeAtoms
