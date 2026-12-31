module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child2
import Mathlib.Geometry.Manifold.Algebra.SMul
public section

open Bundle Set Topology
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- Regularity of the normalized affine representatives gives smoothness of the total-space
inclusion of the tautological prebundle. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child3.inclusion_smooth"]
theorem tautologicalPrebundleCPn_inclusion_contMDiff (n : ℕ)
    (hnorm : ∀ i : Fin (n + 1),
      ContMDiffOn (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, Fin (n + 1) → ℂ)) ω
        (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => (p.rep i)⁻¹ • p.rep)
        (Projectivization.affineOpen i)) :
    let V := tautologicalPrebundleCPn n
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI : V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := tautologicalPrebundleCPn_isContMDiff n
    let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
        TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
      fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
    ContMDiff (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ℂ))
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω incl := by
  let V := tautologicalPrebundleCPn n
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI : V.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := tautologicalPrebundleCPn_isContMDiff n
  letI := V.toVectorBundle
  letI := V.contMDiffVectorBundle (n := ω) 𝓘(ℂ, Fin n → ℂ)
  show ContMDiff ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ))
    ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω
    (fun x : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) =>
      (⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩ :
        TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ))))
  intro x₀
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x₀.proj
  -- The `i`-th affine pretrivialization of `V`, from its atlas.
  have hex : ∃ e ∈ V.pretrivializationAtlas,
      e.baseSet = Projectivization.affineOpen i ∧
      (∀ x : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule),
        e x = (x.proj, (x.2 : Fin (n + 1) → ℂ) i)) := by
    exact ⟨_, ⟨i, rfl⟩, rfl, fun _ => rfl⟩
  obtain ⟨e, he, hbase, he_apply⟩ := hex
  let E := V.trivializationOfMemPretrivializationAtlas he
  haveI : MemTrivializationAtlas E :=
    FiberPrebundle.instMemTrivializationAtlasTrivializationOfMemPretrivializationAtlas
      V.toFiberPrebundle he
  have hx₀src : x₀ ∈ E.source := e.mem_source.2 (hbase ▸ hi)
  -- In the `i`-th affine chart, a vector is its `i`-coordinate times the normalized
  -- representative.
  have hvec : ∀ x : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule),
      x.proj ∈ Projectivization.affineOpen i →
      (x.2 : Fin (n + 1) → ℂ) = (x.2 : Fin (n + 1) → ℂ) i • ((x.proj.rep i)⁻¹ • x.proj.rep) := by
    intro x hx
    have hne : x.proj.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i x.proj).1 hx
    obtain ⟨c', hc'⟩ :=
      Submodule.mem_span_singleton.1 ((Projectivization.submodule_eq x.proj).le x.2.2)
    have hci : (x.2 : Fin (n + 1) → ℂ) i = c' * x.proj.rep i := by
      have h := congrFun hc' i
      simpa [Pi.smul_apply, smul_eq_mul] using h.symm
    calc (x.2 : Fin (n + 1) → ℂ) = c' • x.proj.rep := hc'.symm
      _ = (c' * x.proj.rep i) • ((x.proj.rep i)⁻¹ • x.proj.rep) := by
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = (x.2 : Fin (n + 1) → ℂ) i • ((x.proj.rep i)⁻¹ • x.proj.rep) := by rw [hci]
  have hg : ContMDiffOn ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun z : Projectivization ℂ (Fin (n + 1) → ℂ) × ℂ =>
        z.2 • ((z.1.rep i)⁻¹ • z.1.rep))
      (Projectivization.affineOpen i ×ˢ Set.univ) := by
    refine ContMDiffOn.smul contMDiffOn_snd ?_
    exact (hnorm i).comp contMDiffOn_fst (fun z hz => hz.1)
  have hEx : ∀ x : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule),
      (E x : Projectivization ℂ (Fin (n + 1) → ℂ) × ℂ) =
        (x.proj, (x.2 : Fin (n + 1) → ℂ) i) := fun x => he_apply x
  have hcomp : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun x => (E x).2 • (((E x).1.rep i)⁻¹ • (E x).1.rep)) x₀ := by
    have h1 : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ))
        ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) ω (fun x => E x) x₀ :=
      E.contMDiffAt hx₀src
    have h2 : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
        (fun z : Projectivization ℂ (Fin (n + 1) → ℂ) × ℂ =>
          z.2 • ((z.1.rep i)⁻¹ • z.1.rep)) (E x₀) := by
      refine hg.contMDiffAt
        (((Projectivization.isOpen_affineOpen i).prod isOpen_univ).mem_nhds ?_)
      rw [hEx]
      exact ⟨hi, Set.mem_univ _⟩
    exact h2.comp x₀ h1
  have hfiber : ContMDiffAt ((𝓘(ℂ, Fin n → ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun x => (x.2 : Fin (n + 1) → ℂ)) x₀ := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [E.open_source.mem_nhds hx₀src] with x hx
    have hxproj : x.proj ∈ Projectivization.affineOpen i := hbase ▸ e.mem_source.1 hx
    show (x.2 : Fin (n + 1) → ℂ) = (E x).2 • (((E x).1.rep i)⁻¹ • (E x).1.rep)
    rw [hvec x hxproj, hEx]
  refine (Bundle.contMDiffAt_totalSpace_iff).2 ⟨?_, ?_⟩
  · exact Bundle.contMDiffAt_proj _
  · exact hfiber

end HodgeAtoms.TautologicalLineBundleCPn
