module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Analysis.Complex.Basic
public import SymplecticGeometry.LinearAlgebra.Projectivization.Basic
public section

open Set
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The normalized representative varies smoothly on each standard affine chart. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child3.normalized_rep_smooth"]
theorem tautologicalPrebundleCPn_normalizedRep_contMDiffOn (n : ℕ) (i : Fin (n + 1)) :
    ContMDiffOn (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, Fin (n + 1) → ℂ)) ω
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        Projectivization.normalizedRep (LinearMap.proj i) p)
      (Projectivization.affineOpen i) := by
  have heq : ∀ p ∈ Projectivization.affineOpen i,
      Projectivization.normalizedRep (LinearMap.proj i) p =
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i p) :=
    fun p hp =>
      (Projectivization.insertNth_one_affineChart_eq_normalizedRep i hp).symm
  have hg : ContDiff ℂ ω (fun z : Fin n → ℂ =>
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 z) :=
    (contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i contDiff_id
  refine (hg.contMDiff.comp_contMDiffOn
    (Projectivization.contMDiffOn_affineChart i ω)).congr ?_
  intro p hp
  simp only [Function.comp_apply, heq p hp]

end HodgeAtoms.TautologicalLineBundleCPn
