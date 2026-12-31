module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Constructions
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Other.LinearAlgebra.ComplexOrientation

public section

open Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex-linear normal map induced along two holomorphic embeddings has
positive real determinant after any identification of the normal lines with the
complex line. -/
@[blueprint "complex_normal_line_real_degree_pos"]
theorem complexNormalLineRealDegree_pos
    (cP cD : ℕ)
    (P D X Y : Type)
    [TopologicalSpace P]
    [ChartedSpace (Fin cP → ℂ) P] [IsManifold 𝓘(ℂ, Fin cP → ℂ) ω P]
    [TopologicalSpace D]
    [ChartedSpace (Fin cD → ℂ) D] [IsManifold 𝓘(ℂ, Fin cD → ℂ) ω D]
    [TopologicalSpace X]
    [ChartedSpace (Fin (cP + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (cP + 1) → ℂ) ω X]
    [TopologicalSpace Y]
    [ChartedSpace (Fin (cD + 1) → ℂ) Y] [IsManifold 𝓘(ℂ, Fin (cD + 1) → ℂ) ω Y]
    (a : P → D) (b : P → X) (j : D → Y) (f : X → Y)
    (hb : IsSmoothEmbedding 𝓘(ℂ, Fin cP → ℂ) 𝓘(ℂ, Fin (cP + 1) → ℂ) ω b)
    (hj : IsSmoothEmbedding 𝓘(ℂ, Fin cD → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) ω j)
    (p : P)
    (hcarry :
      hb.isImmersion.tangentRange p (by decide) ≤
        (hj.isImmersion.tangentRange (a p) (by decide)).comap
          (mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap)
    (hbij : Function.Bijective
      ((hb.isImmersion.tangentRange p (by decide)).mapQ
        (hj.isImmersion.tangentRange (a p) (by decide))
        ((mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap)
        hcarry))
    (eP : (TangentSpace 𝓘(ℂ, Fin (cP + 1) → ℂ) (b p) ⧸
        hb.isImmersion.tangentRange p (by decide)) ≃ₗ[ℂ] ℂ)
    (eY : (TangentSpace 𝓘(ℂ, Fin (cD + 1) → ℂ) (j (a p)) ⧸
        hj.isImmersion.tangentRange (a p) (by decide)) ≃ₗ[ℂ] ℂ) :
    0 < LinearMap.det
      ((eY.toLinearMap.comp
        (((hb.isImmersion.tangentRange p (by decide)).mapQ
          (hj.isImmersion.tangentRange (a p) (by decide))
          ((mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap)
          hcarry).comp eP.symm.toLinearMap)).restrictScalars ℝ) := by
  let L := (hb.isImmersion.tangentRange p (by decide)).mapQ
    (hj.isImmersion.tangentRange (a p) (by decide))
    ((mfderiv 𝓘(ℂ, Fin (cP + 1) → ℂ) 𝓘(ℂ, Fin (cD + 1) → ℂ) f (b p)).toLinearMap)
    hcarry
  let eN := LinearEquiv.ofBijective L hbij
  have hcomp : eY.toLinearMap.comp (L.comp eP.symm.toLinearMap) =
      (eP.symm.trans eN |>.trans eY).toLinearMap := by
    ext
    simp [L, eN]
  rw [hcomp]
  exact LinearEquiv.det_restrictScalars_complex_pos (eP.symm.trans eN |>.trans eY)

end HodgeAtoms
