module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.heightLattice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.heightLattice

/-!
# API for polyhedral cobordisms

The unfolding equations of the predicates on cobordisms over a regular cone complex.
-/

public section

namespace HodgeAtoms

open Filter Topology TauCeti.Toric

universe u

/-- Membership in the boundary cones of a fan in the direction `u`. -/
theorem mem_fanBoundaryCones {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ : Fan i} {u : V} {σ : PointedCone ℝ V} :
    σ ∈ fanBoundaryCones Φ u ↔ σ ∈ Φ.cones ∧
      ∃ p ∈ σ, (∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → p ∉ τ) ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • u ∉ Φ.support := by rfl

/-- A cone in `E × ℝ` is dependent when the projection to `E` is not injective on it. -/
theorem isPiDependent_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {σ : PointedCone ℝ (E × ℝ)} :
    IsPiDependent σ ↔ ¬ Set.InjOn Prod.fst (σ : Set (E × ℝ)) := by rfl

/-- A π-nonsingular cone is an independent cone with regular projection. -/
theorem ConeComplex.isPiNonsingularCone_iff {K : ConeComplex.{u}} {c : K.Cell}
    {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} :
    K.IsPiNonsingularCone c σ ↔ ¬ IsPiDependent σ ∧
      IsRegularCone (K.cellLattice c) (σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) := by rfl

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- A circuit is a minimal dependent cone of the cobordism. -/
theorem isCircuit_iff {c : K.Cell} {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} :
    B.IsCircuit c σ ↔ Minimal (fun τ => τ ∈ (B.fan c).cones ∧ IsPiDependent τ) σ := by rfl

/-- A cobordism is π-nonsingular when all its independent cones are π-nonsingular. -/
theorem isPiNonsingular_iff :
    B.IsPiNonsingular ↔
      ∀ c, ∀ σ ∈ (B.fan c).cones, ¬ IsPiDependent σ → K.IsPiNonsingularCone c σ := by rfl

/-- A cobordism is projective when it has a strictly convex integral support function. -/
theorem isProjective_iff :
    B.IsProjective ↔ ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ,
      (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
          ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v)) ∧
      ∀ c, ∀ σ ∈ (B.fan c).cones, ∃ m : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ,
        (∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ, m (K.heightLattice c n) = k) ∧
        ∀ v ∈ (B.fan c).support, m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ) := by rfl

end ConeComplex.Cobordism

end HodgeAtoms
