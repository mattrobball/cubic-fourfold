module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Geometry.Manifold.Immersion
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1

@[expose] public section

open Bundle Set Topology
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The coordinate changes of the affine-chart tautological prebundle are smooth. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child2"]
theorem tautologicalPrebundleCPn_isContMDiff (n : ℕ) :
    (tautologicalPrebundleCPn n).IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω := by
  constructor
  intro e he e' he'
  simp only [tautologicalPrebundleCPn, Set.mem_range] at he he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  refine ⟨fun p => ((p.rep i)⁻¹ • p.rep) j • ContinuousLinearMap.id ℂ ℂ, ?_, ?_⟩
  · have heq : ∀ p ∈ Projectivization.affineOpen i, (p.rep i)⁻¹ • p.rep =
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i p) := by
      intro p hp
      have h := (Projectivization.mem_affineOpen_iff i p).1 hp
      conv_rhs => rw [← p.mk_rep]
      rw [Projectivization.affineChart_mk, Fin.insertNth_one_div_eq_inv_smul i _ h]
    have hg : ContDiff ℂ ω (fun z : Fin n → ℂ =>
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 z j • ContinuousLinearMap.id ℂ ℂ) :=
      ContDiff.smul (f := fun z : Fin n → ℂ => Fin.insertNth (α := fun _ ↦ ℂ) i 1 z j)
        (g := fun _ => ContinuousLinearMap.id ℂ ℂ)
        (contDiff_pi.1 ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i
          contDiff_id) j)
        contDiff_const
    refine ((hg.contMDiff.comp_contMDiffOn
      (Projectivization.contMDiffOn_affineChart i ω)).mono inter_subset_left).congr ?_
    intro p hp
    simp only [Function.comp_apply, heq p hp.1]
  · intro b hb v
    rw [Pretrivialization.mk_symm _ hb.1]
    change _ = ((v • ((b.rep i)⁻¹ • b.rep) : Fin (n + 1) → ℂ)) j
    simp [mul_comm]

end HodgeAtoms.TautologicalLineBundleCPn
