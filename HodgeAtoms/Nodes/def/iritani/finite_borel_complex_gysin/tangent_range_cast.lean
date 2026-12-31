module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Analysis.Complex.Basic

public section

open Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If a map between two targets induces a bijection between the quotients of the tangent spaces by
the ranges of two derivatives, it induces a bijection between the normal spaces of the two immersions
after the dimensions of the targets are written in another way and the charts are carried along. -/
theorem exists_bijective_mapQ_tangentRange_cast {M N M' N' : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace M'] [TopologicalSpace N'] {a b m m' n n' : ℕ}
    [ChartedSpace (Fin a → ℂ) M] [ChartedSpace (Fin b → ℂ) N]
    (cM : ChartedSpace (Fin m → ℂ) M') (cN : ChartedSpace (Fin n → ℂ) N')
    (hm : m = m') (hn : n = n') (u : M → M') (v : N → N') (i : M → N) (j : M' → N') (p : M)
    (h0 : ω ≠ 0)
    (h : ∃ hc : (mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin m → ℂ) u p).toLinearMap.range ≤
          (show Submodule ℂ (TangentSpace 𝓘(ℂ, Fin n → ℂ) (j (u p)))
            from (mfderiv 𝓘(ℂ, Fin b → ℂ) 𝓘(ℂ, Fin n → ℂ) v (i p)).toLinearMap.range).comap
          (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) j (u p)).toLinearMap,
      Function.Bijective ((mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin m → ℂ) u p).toLinearMap.range.mapQ
        (show Submodule ℂ (TangentSpace 𝓘(ℂ, Fin n → ℂ) (j (u p)))
          from (mfderiv 𝓘(ℂ, Fin b → ℂ) 𝓘(ℂ, Fin n → ℂ) v (i p)).toLinearMap.range)
        (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) j (u p)).toLinearMap hc)) :
    letI : ChartedSpace (Fin m' → ℂ) M' :=
      cast (congrArg (fun k => ChartedSpace (Fin k → ℂ) M') hm) cM
    letI : ChartedSpace (Fin n' → ℂ) N' :=
      cast (congrArg (fun k => ChartedSpace (Fin k → ℂ) N') hn) cN
    ∀ (hu' : Manifold.IsImmersion 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin m' → ℂ) ω u)
      (hv' : Manifold.IsImmersion 𝓘(ℂ, Fin b → ℂ) 𝓘(ℂ, Fin n' → ℂ) ω v),
      ∃ hc : hu'.tangentRange p h0 ≤
          (show Submodule ℂ (TangentSpace 𝓘(ℂ, Fin n' → ℂ) (j (u p)))
            from hv'.tangentRange (i p) h0).comap
          (mfderiv 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ, Fin n' → ℂ) j (u p)).toLinearMap,
        Function.Bijective ((hu'.tangentRange p h0).mapQ
          (show Submodule ℂ (TangentSpace 𝓘(ℂ, Fin n' → ℂ) (j (u p)))
            from hv'.tangentRange (i p) h0)
          (mfderiv 𝓘(ℂ, Fin m' → ℂ) 𝓘(ℂ, Fin n' → ℂ) j (u p)).toLinearMap hc) := by
  subst hm
  subst hn
  intro hu' hv'
  exact h

end HodgeAtoms
