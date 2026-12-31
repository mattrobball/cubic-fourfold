module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1.api
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child4_inclusion_continuous
public section

open Bundle Topology
open scoped Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- On a pretrivialization target, the tautological inclusion is a topological embedding. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child4.chart_inclusion_embedding"]
theorem tautologicalPrebundleCPn_chart_inclusion_isEmbedding (n : ℕ)
    (b : Projectivization ℂ (Fin (n + 1) → ℂ)) :
    let V := tautologicalPrebundleCPn n
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    let e := V.pretrivializationAt b
    let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
        TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
      fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
    Topology.IsEmbedding (fun z : e.target => incl (e.toPartialEquiv.symm z.1)) := by
  dsimp only
  let V := tautologicalPrebundleCPn n
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  let e := V.pretrivializationAt b
  let i := (Projectivization.exists_mem_affineOpen b).choose
  let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
      TotalSpace (Fin (n + 1) → ℂ)
        (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
  let f : e.target → TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    fun z => incl (e.toPartialEquiv.symm z.1)
  change Topology.IsEmbedding f
  have hcont_incl : Continuous incl := tautologicalPrebundleCPn_inclusion_continuous n
  have hsymm_cont : Continuous (fun z : e.target => e.toPartialEquiv.symm z.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (V.toFiberPrebundle.continuous_symm_of_mem_pretrivializationAtlas
        (V.pretrivialization_mem_atlas b))
  have hf_cont : Continuous f := hcont_incl.comp hsymm_cont
  have hprod : Continuous (Bundle.TotalSpace.toProd
      (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    (Bundle.Trivial.isInducing_toProd _ _).continuous
  have hr_cont : Continuous (fun y : TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) =>
      (y.proj, y.snd i)) :=
    (continuous_fst.comp hprod).prodMk ((continuous_apply i).comp (continuous_snd.comp hprod))
  have hcomp : (fun y : TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) =>
      (y.proj, y.snd i)) ∘ f = Subtype.val := by
    funext z
    exact (tautologicalPrebundleCPn_pretrivializationAt_apply n b
      (e.toPartialEquiv.symm z.1)).symm.trans (e.apply_symm_apply z.2)
  have hgf : Topology.IsInducing ((fun y : TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) =>
      (y.proj, y.snd i)) ∘ f) := by
    rw [hcomp]
    exact Topology.IsInducing.subtypeVal
  have hind : Topology.IsInducing f := Topology.IsInducing.of_comp hf_cont hr_cont hgf
  have hinj_comp : Function.Injective ((fun y : TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) =>
      (y.proj, y.snd i)) ∘ f) := by
    rw [hcomp]
    exact Subtype.coe_injective
  have hinj : Function.Injective f := hinj_comp.of_comp
  exact ⟨hind, hinj⟩

end HodgeAtoms.TautologicalLineBundleCPn
