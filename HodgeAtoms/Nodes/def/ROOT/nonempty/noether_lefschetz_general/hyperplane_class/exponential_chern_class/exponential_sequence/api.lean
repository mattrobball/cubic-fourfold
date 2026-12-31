module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence

public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The second map of the exponential sequence sends a local holomorphic function `f` to the
unit whose value at each point `x` is `exp (2πi f(x))`. -/
theorem exponentialSequence_g_apply (d : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (U : Opens Y) (f : (exponentialSequence d Y).X₂.obj.obj (op U)) (x : U) :
    ((Additive.toMul ((exponentialSequence d Y).g.hom.app (op U) f) :
      ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ).val x) =
      Complex.exp (2 * Real.pi * Complex.I *
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op U) f x) := by
  unfold exponentialSequence
  dsimp only
  exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x

end HodgeAtoms
