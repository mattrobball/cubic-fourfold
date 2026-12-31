module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Analysis.Normed.Module.Ball.Action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_wellDefined

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! The canonical projections of the existing finite Borel quotient for a trivial action.
Reference: Hatcher, Algebraic Topology, §4.D (products with projective space). -/


/-- The projective class of the vector is a continuous function on the finite
Borel quotient. Reference: Hatcher, Algebraic Topology, §4.D. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.projective_continuous"]
theorem finiteModelProjectiveProjection_continuous (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (n : ℕ) :
    Continuous (let v (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 p.1.val
      let hv : Continuous v :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
          (continuous_subtype_val.comp continuous_fst)
      let hv₀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : v p ≠ 0 :=
        fun h => p.1.property (congrArg WithLp.ofLp h)
      Quotient.lift (fun p => TauCeti.ComplexProjectiveSpace.mk n
        (TauCeti.normalizeToSphere v hv hv₀ p))
        (finiteModelProjectiveProjection_wellDefined F n)) := by
  apply Continuous.quotient_lift
  let v (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : EuclideanSpace ℂ (Fin (n + 1)) :=
    WithLp.toLp 2 p.1.val
  have hv : Continuous v :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp (continuous_subtype_val.comp continuous_fst)
  have hv₀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) × F) : v p ≠ 0 :=
    fun h => p.1.property (congrArg WithLp.ofLp h)
  refine (TauCeti.ComplexProjectiveSpace.continuous_mk n).comp ?_
  exact (TauCeti.normalizeToSphere v hv hv₀).continuous


end HodgeAtoms
