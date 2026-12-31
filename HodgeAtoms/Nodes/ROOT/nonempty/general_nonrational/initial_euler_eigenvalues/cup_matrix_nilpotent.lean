module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import TauCeti.LinearAlgebra.Matrix.Triangular

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Let `e_0, …, e_L` be the complex cohomology basis of `Y` attached to the graded rational basis
`φ` (as in `cup_at_zero`, in the cup-product ring), with cup structure constants
`e_i ∪ e_l = ∑_k c_(i l k) e_k`. For any commutative `ℂ`-algebra `L'` and coefficients `v_i ∈ L'` with
`v_i = 0` whenever `deg φ_i = 0`, the matrix `(k, l) ↦ ∑_i v_i c_(i l k)` of cup product with
`∑_i v_i e_i` is nilpotent. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_nilpotent"]
theorem cupMatrix_isNilpotent
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (L' : Type*) [CommRing L'] [Algebra ℂ L'] (v : Fin (L + 1) → L')
    (hv : ∀ i, deg i = 0 → v i = 0) :
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cupComparison := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let e := ((quantumPoincareBasis Y φ).1).map cupComparison.symm
    IsNilpotent (Matrix.of fun k l : Fin (L + 1) =>
      ∑ i, v i * algebraMap ℂ L' (e.repr (e i * e l) k)) := by
  intro T H cupComparison e
  have hb : ∀ j, ∃ a, ((quantumPoincareBasis Y φ).1) j =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) (deg j) a := by
    intro j
    obtain ⟨a, ha⟩ := hφ j
    rw [quantumPoincareBasis_fst_apply Y φ j, ha]
    dsimp only
    erw [congrLinearEquiv_of]
    letI : ∀ n, Module ℚ
        ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
            (Opposite.op (TopCat.of (ComplexPoint Y.over)))) :=
      fun n => Module.compHom _ (algebraMap ℚ ℂ)
    rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2, one_smul,
      DirectSum.lmap_of]
    exact ⟨_, congrLinearEquiv_of _ _ _⟩
  have hbasis : ∀ j, ∃ a, e j = DirectSum.of _ (deg j) a := by
    intro j
    obtain ⟨a, ha⟩ := hb j
    have h1 : ∀ (F : ∀ n : ℕ,
          (↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) ≃ₗ[ℂ]
            Singular.Cohomology ℂ T n),
        (DirectSum.congrLinearEquiv F).symm
          (DirectSum.of _ (deg j) a) =
          DirectSum.of H (deg j) ((F (deg j)).symm a) := by
      intro F
      rw [LinearEquiv.symm_apply_eq, HodgeAtoms.congrLinearEquiv_of,
        LinearEquiv.apply_symm_apply]
    have hcup : cupComparison.symm (DirectSum.of _ (deg j) a) =
        DirectSum.of H (deg j)
          (((cochainModelComparison ℂ T (deg j)).symm.toLinearEquiv).symm a) := by
      rw [h1]
    have hmap : e j = cupComparison.symm (((quantumPoincareBasis Y φ).1) j) :=
      Module.Basis.map_apply _ _ _
    exact ⟨_, by rw [hmap, ha, hcup]⟩
  refine Matrix.isNilpotent_of_apply_eq_zero_of_le
    (b := fun j : Fin (L + 1) => -((deg j : ℤ))) ?_
  intro k l hkl
  have hdeg : deg k ≤ deg l := by
    have h2 : (deg k : ℤ) ≤ (deg l : ℤ) := by omega
    exact_mod_cast h2
  simp only [Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : deg i = 0
  · rw [hv i hi, zero_mul]
  · obtain ⟨ai, hai⟩ := hbasis i
    obtain ⟨al, hal⟩ := hbasis l
    have hprod : ∃ x, e i * e l = DirectSum.of _ (deg i + deg l) x :=
      ⟨_, by rw [hai, hal, DirectSum.of_mul_of]⟩
    obtain ⟨x, hx⟩ := hprod
    have hrepr : e.repr (e i * e l) k = 0 := by
      rw [hx]
      exact gradedBasis_repr_of_ne e deg hbasis _ x k (by omega)
    rw [hrepr, map_zero, mul_zero]

end HodgeAtoms
