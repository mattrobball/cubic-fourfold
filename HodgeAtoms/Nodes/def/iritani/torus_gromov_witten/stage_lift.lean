module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_surjective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Singular.Contractible

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- For the action on a point, the classes through degree N of one sufficiently
large rank-two stage lift to a Borel class vanishing above N on every stage. -/
theorem torusBorelCohomology_lift_stage
    (s N : ℕ) (hN : N ≤ 2*s)
    (x : ∀ q, stageCoh (torusBorelApproximation Bool PUnit.{1} s) q) :
    ∃ z : torusBorelCohomology Bool PUnit.{1}, (∀ q, q ≤ N → (z.val s) q = x q) ∧
      ∀ m q, N < q → (z.val m) q = 0 := by
  classical
  have ht : ∀ (t : Bool → ℂˣ) (y : PUnit.{1}), t • y = y := fun _ _ => Subsingleton.elim _ _
  have hfinite : ∀ j : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of PUnit.{1}) j : Type) := by
    intro n
    let _ : ContractibleSpace ↥(TopCat.of PUnit.{1}) :=
      inferInstanceAs (ContractibleSpace PUnit.{1})
    let _ : Module.Finite ℚ ↑(ModuleCat.of ℚ ℚ) := Module.Finite.self ℚ
    have hH : Module.Finite ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type) :=
      ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
        (TopCat.of PUnit.{1}) n
    let _ : Module.Finite ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type) := hH
    have hDual : Module.Finite ℚ (Module.Dual ℚ
        (AlgebraicTopology.Singular.Homology ℚ (TopCat.of PUnit.{1}) n : Type)) :=
      inferInstance
    exact (Module.Finite.equiv_iff
      (AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ (TopCat.of PUnit.{1}) n)).mpr hDual
  let R {i j : ℕ} (h : i ≤ j) (q : ℕ) :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool PUnit.{1} h) q).hom
  have comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (q : ℕ)
      (y : stageCoh (torusBorelApproximation Bool PUnit.{1} k) q) :
      R h q (R h' q y) = R (h.trans h') q y := by
    unfold R
    rw [← TopCat.singularCohomologyMap_comp_apply, torusBorelInclusion_comp]
  have bij {m : ℕ} (h : s ≤ m) (q : ℕ) (hq : q ≤ N) :
      Function.Bijective (R h q) := by
    let e := ((stageKunnethEquiv PUnit.{1} ht m q).symm.trans
      (stageIndexCongrEquiv PUnit.{1} h (hq.trans hN))).trans (stageKunnethEquiv PUnit.{1} ht s q)
    have he : ⇑(R h q) = ⇑e := by
      funext y
      obtain ⟨u, rfl⟩ := (stageKunnethEquiv PUnit.{1} ht m q).surjective y
      change R h q _ = stageKunnethEquiv PUnit.{1} ht s q (stageIndexCongrEquiv PUnit.{1} h _
        ((stageKunnethEquiv PUnit.{1} ht m q).symm (stageKunnethEquiv PUnit.{1} ht m q u)))
      rw [LinearEquiv.symm_apply_apply]
      exact incl_pullback_stageKunnethEquiv PUnit.{1} ht h (hq.trans hN) u
    rw [he]
    exact e.bijective
  let y (m q : ℕ) : stageCoh (torusBorelApproximation Bool PUnit.{1} (s+m)) q :=
    if hq : q ≤ N then ((bij (Nat.le_add_right s m) q hq).2 (x q)).choose else 0
  have hy (m q : ℕ) (hq : q ≤ N) : R (Nat.le_add_right s m) q (y m q) = x q := by
    rw [show y m q = _ from dite_eq_left hq]
    exact ((bij (Nat.le_add_right s m) q hq).2 (x q)).choose_spec
  let γ (m q : ℕ) := R (Nat.le_add_left m s) q (y m q)
  have zero (m q : ℕ) (hq : N < q) : γ m q = 0 := by
    simp [γ, y, Nat.not_le.mpr hq]
  have compat {i j : ℕ} (h : i ≤ j) (q : ℕ) (_ : q ≤ 2*i) :
      R h q (γ j q) = γ i q := by
    by_cases hq : q ≤ N
    · have h' := Nat.add_le_add_left h s
      have he : R h' q (y j q) = y i q := by
        apply (bij (Nat.le_add_right s i) q hq).1
        rw [comp, hy j q hq, hy i q hq]
      unfold γ
      rw [← he, comp, comp]
    · rw [zero j q (by omega), zero i q (by omega), map_zero]
  obtain ⟨z, hz⟩ := torusBorelCohomology_exists_of_le (ι := Bool) (X := PUnit.{1})
    N γ compat (fun m q _ => zero m q)
  refine ⟨z, fun q hq => (hz s q (hq.trans hN)).trans (hy s q hq), ?_⟩
  intro m q hq
  rw [← torusBorelCohomology_component_restrict z (Nat.le_add_right m q) q,
    hz (m+q) q (by omega), zero _ q hq, map_zero]

end HodgeAtoms
