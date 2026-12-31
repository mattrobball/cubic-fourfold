module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child3
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child4
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1

public section

open Bundle Set Topology
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- For every `n ≥ 1`, the tautological smooth complex line subbundle of
`Projectivization ℂ (Fin (n + 1) → ℂ) × ℂ^(n+1)` has fiber `p.submodule` over `p`; the second component is its
complex-linear dual, the bundle denoted `O(1)` (and by `H` on `ℂℙ¹`). -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn"]
noncomputable def smoothTautologicalLineBundleCPn (n : ℕ) (_hn : 1 ≤ n) :
    {V : VectorPrebundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) //
        V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω ∧
        (letI := V.totalSpaceTopology
         letI := V.toFiberBundle
         let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
             TotalSpace (Fin (n + 1) → ℂ) (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
           fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
         (∀ p : Projectivization ℂ (Fin (n + 1) → ℂ), Module.finrank ℂ p.submodule = 1) ∧
           ContMDiff (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ℂ))
             (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω incl ∧
           Manifold.IsImmersion (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ℂ))
             (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω incl ∧
           IsEmbedding incl)} ×
      VectorPrebundle ℂ (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
          ↥p.submodule →L[ℂ] Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ p) := by
  let V := tautologicalPrebundleCPn n
  have hMD := private_decl% (tautologicalPrebundleCPn_isContMDiff n)
  letI : V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := hMD
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
      TotalSpace (Fin (n + 1) → ℂ) (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
  have hi := private_decl% (tautologicalPrebundleCPn_inclusion_smooth_immersion n)
  have he := private_decl% (tautologicalPrebundleCPn_inclusion_isEmbedding n)
  refine ⟨⟨V, hMD, ?_⟩, ?_⟩
  · exact ⟨Projectivization.finrank_submodule, hi.1, hi.2, he⟩
  · letI := V.toVectorBundle
    exact Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) ℂ
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) ℂ
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) ℂ)

end HodgeAtoms.TautologicalLineBundleCPn
