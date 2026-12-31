module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite.api
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import Mathlib.Tactic.Linarith

/-!
# Projections of midrays and of rays

A nonzero point of the midray at a level `y` projects to a positive multiple of `y`, and a ray of
`E × ℝ` has at most one primitive lattice vector over it.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

/-- A nonzero point of a midray projects to a positive multiple of its level. -/
@[blueprint "midray_projection"]
theorem exists_pos_fst_eq_smul_of_mem_midray {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : PointedCone ℝ (E × ℝ)} {y : E} {v : E × ℝ} (hv : v ∈ midray τ y) (hv0 : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ v.1 = c • y := by
  have key : ∃ c : ℝ, 0 ≤ c ∧ v.1 = c • y ∧ (c = 0 → v = 0) := by
    rw [midray_def] at hv
    refine Submodule.span_induction
      (p := fun z _ => ∃ c : ℝ, 0 ≤ c ∧ z.1 = c • y ∧ (c = 0 → z = 0)) ?_ ?_ ?_ ?_ hv
    · rintro z ⟨p, -, q, -, hp, hq, -, rfl⟩
      refine ⟨1, zero_le_one, ?_, fun h => absurd h one_ne_zero⟩
      rw [one_smul, midpoint_eq_smul_add, Prod.smul_fst, Prod.fst_add, hp, hq, ← two_smul ℝ y,
        smul_smul]
      simp
    · exact ⟨0, le_rfl, by simp, fun _ => rfl⟩
    · rintro z z' - - ⟨c, hc, hz, hz0⟩ ⟨d, hd, hz', hz'0⟩
      refine ⟨c + d, add_nonneg hc hd, by rw [Prod.fst_add, hz, hz', add_smul], fun h => ?_⟩
      have h1 : c = 0 := by linarith
      have h2 : d = 0 := by linarith
      rw [hz0 h1, hz'0 h2, add_zero]
    · rintro a z - ⟨c, hc, hz, hz0⟩
      refine ⟨a * c, mul_nonneg a.2 hc, ?_, fun h => ?_⟩
      · change (a : ℝ) • z.1 = _
        rw [hz, smul_smul]
      · rcases mul_eq_zero.1 h with h | h
        · change (a : ℝ) • z = 0
          rw [h, zero_smul]
        · rw [hz0 h, smul_zero]
  obtain ⟨c, hc, hvc, hc0⟩ := key
  exact ⟨c, lt_of_le_of_ne hc fun h => hv0 (hc0 h.symm), hvc⟩

/-- Two primitive lattice vectors over the same ray of `E × ℝ` are equal. -/
theorem eq_of_isPrimitive_of_mem_hull_singleton {N E : Type*} [AddCommGroup N]
    [AddCommGroup E] [Module ℝ E] {i : N →+ E} (hi : IsIntegralLattice i) {x : E × ℝ} {a b : N}
    {s t : ℝ} (ha : (i a, s) ∈ PointedCone.hull ℝ {x}) (hb : (i b, t) ∈ PointedCone.hull ℝ {x})
    (hpa : TauCeti.IsPrimitive a) (hpb : TauCeti.IsPrimitive b) : a = b := by
  have hia : i a ≠ 0 := fun h => hpa.ne_zero (hi.injective (by rw [h, map_zero]))
  obtain ⟨c, hc, hca⟩ := PointedCone.mem_hull_singleton.1 ha
  obtain ⟨d, hd, hdb⟩ := PointedCone.mem_hull_singleton.1 hb
  have hca1 : c • x.1 = i a := congrArg Prod.fst hca
  have hdb1 : d • x.1 = i b := congrArg Prod.fst hdb
  have hc0 : c ≠ 0 := fun h => hia (by rw [← hca1, h, zero_smul])
  have hab : (d * c⁻¹) • i a = i b := by
    rw [← hca1, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, hdb1]
  refine IsPrimitiveGenerator.unique (ρ := ToricRay.hullSingleton hia) hi ?_
    (isPrimitiveGenerator_iff.2 ⟨(ToricRay.mem_hullSingleton hia).2
      (PointedCone.subset_hull rfl), hpa⟩)
    (isPrimitiveGenerator_iff.2 ⟨(ToricRay.mem_hullSingleton hia).2
      (PointedCone.mem_hull_singleton.2 ⟨d * c⁻¹, mul_nonneg hd (inv_nonneg.2 hc), hab⟩), hpb⟩)
  exact fun y hy hy0 hny => PointedCone.salient_hull_singleton (i a) y
    ((ToricRay.mem_hullSingleton hia).1 hy) hy0 ((ToricRay.mem_hullSingleton hia).1 hny)

end HodgeAtoms
