module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.Prod.Graph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E EM HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]

/-- **Connections on a product.** Let `A (e, p) : E → T_p M` be linear maps such that for every
`v` the map `(e, p) ↦ A (e, p) v` from `E × M` to the tangent bundle of `M` is smooth. Then the graphs of the maps
`A (e, p)` are the horizontal spaces of a smooth Ehresmann connection on the projection
`E × M → E`. -/
@[blueprint "nl_graph_connection"]
theorem isEhresmannConnection_graph (A : (q : E × M) → E →ₗ[ℝ] TangentSpace I q.2)
    (hA : ∀ v : E, ContMDiff (𝓘(ℝ, E).prod I) I.tangent ∞
      (fun q : E × M => (⟨q.2, A q v⟩ : TangentBundle I M))) :
    IsEhresmannConnection (𝓘(ℝ, E).prod I) 𝓘(ℝ, E) ∞ (Prod.fst : E × M → E)
      (fun q => (A q).graph) where
  mdifferentiable := mdifferentiable_fst
  isCompl_ker q := by
    rw [mfderiv_fst]
    exact LinearMap.isCompl_graph_ker_fst (A q)
  surjective_mfderiv q := by
    rw [mfderiv_fst]
    exact Prod.fst_surjective
  isContMDiffDistribution := by
    let b := Module.finBasis ℝ E
    refine IsDistributionFrameOn.isContMDiffDistribution
      (X := fun i q => (b i, A q (b i))) ⟨fun i => ?_, fun {q} _ => ?_, fun {q} _ => ?_⟩
    · have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun e : E => (⟨e, b i⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, E)) (M := E) (I' := I)
        (M' := M)).comp ((hc.comp contMDiff_fst).prodMk (hA (b i)))).contMDiffOn
    · refine LinearIndependent.of_comp (LinearMap.fst ℝ E (TangentSpace I q.2)) ?_
      exact b.linearIndependent
    · have h : (A q).graph = Submodule.span ℝ
          (Set.range (fun i => ((b i, A q (b i)) : E × TangentSpace I q.2))) := by
        rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span,
          ← Set.range_comp]
        rfl
      exact h.symm

end HodgeAtoms
