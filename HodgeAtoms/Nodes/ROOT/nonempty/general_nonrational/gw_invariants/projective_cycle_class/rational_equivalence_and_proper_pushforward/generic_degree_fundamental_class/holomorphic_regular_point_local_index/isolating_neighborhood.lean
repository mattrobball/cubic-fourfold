module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Geometry.Manifold.Complex.InverseFunction

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A local biholomorphism has an open neighborhood on which its fiber through the point is
isolated. -/
@[blueprint "holomorphic_regular_point_local_index.isolating_neighborhood"]
theorem holomorphic_regular_point_local_index_isolating_neighborhood
    (k : ℕ) (A B : Type)
    [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B]
    [ChartedSpace (Fin k → ℂ) A] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω A]
    [ChartedSpace (Fin k → ℂ) B] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω B]
    (f : A → B) (x : A)
    (hlocal : IsLocalDiffeomorphAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω f x) :
    ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, f z = f x → z = x := by
  refine ⟨hlocal.localInverse.target, hlocal.localInverse.open_target,
    hlocal.localInverse_mem_target, ?_⟩
  intro z hz hfx
  calc
    z = hlocal.localInverse (f z) := (hlocal.localInverse_left_inv hz).symm
    _ = hlocal.localInverse (f x) := congrArg hlocal.localInverse hfx
    _ = x := hlocal.localInverse_left_inv hlocal.localInverse_mem_target

end HodgeAtoms
