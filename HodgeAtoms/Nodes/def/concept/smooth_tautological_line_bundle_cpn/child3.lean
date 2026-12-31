module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child2
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child3_normalized_rep_smooth
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child3_inclusion_smooth

@[expose] public section

open Bundle Set Topology
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The tautological subbundle's total-space inclusion into the product of projective space and
`ℂ^(n+1)` is smooth and an immersion for the standard affine-chart smooth structures. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child3"]
theorem tautologicalPrebundleCPn_inclusion_smooth_immersion (n : ℕ) :
    let V := tautologicalPrebundleCPn n
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI : V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := tautologicalPrebundleCPn_isContMDiff n
    let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
        TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
      fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
    ContMDiff (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ℂ))
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω incl ∧
      Manifold.IsImmersion (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ℂ))
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω incl := by
  let V := tautologicalPrebundleCPn n
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI : V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := tautologicalPrebundleCPn_isContMDiff n
  letI := V.toVectorBundle
  letI := V.contMDiffVectorBundle (n := ω) (𝓘(ℂ, Fin n → ℂ))
  let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
      TotalSpace (Fin (n + 1) → ℂ)
        (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
  have hnorm : ∀ i : Fin (n + 1),
      ContMDiffOn (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, Fin (n + 1) → ℂ)) ω
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => (p.rep i)⁻¹ • p.rep)
        (Projectivization.affineOpen i) := by
    intro i
    simpa only [Projectivization.normalizedRep_def, LinearMap.proj_apply] using
      (tautologicalPrebundleCPn_normalizedRep_contMDiffOn n i)
  have hsmooth := tautologicalPrebundleCPn_inclusion_contMDiff n hnorm
  refine ⟨hsmooth, ?_⟩
  exact TauCeti.isImmersion_lift_totalSpace_subbundle
    (𝕜 := ℂ) (B := Projectivization ℂ (Fin (n + 1) → ℂ))
    (B' := Projectivization ℂ (Fin (n + 1) → ℂ))
    (F := Fin (n + 1) → ℂ) (F' := ℂ)
    (E := fun _ : Projectivization ℂ (Fin (n + 1) → ℂ) => Fin (n + 1) → ℂ)
    (IB := 𝓘(ℂ, Fin n → ℂ)) (IB' := 𝓘(ℂ, Fin n → ℂ))
    (f := id)
    (V := fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => p.submodule)
    Manifold.IsSmoothEmbedding.id hsmooth

end HodgeAtoms.TautologicalLineBundleCPn
