module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_matrix_preserves_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.canonical_degree_hodge_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Order.LowerUpperTopology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.Homology.Monoidal.Braiding

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- The complex points of the Hodge group of `H^*(Y;ℚ)` preserve the cohomological degree: in a
basis `φ` of `H^*(Y;ℚ)` by homogeneous classes (`φ i` of degree `e i`), every matrix `M` of
`smoothProjectiveHodgeGroupMatrices Y φ` has `M β α = 0` unless `e β = e α`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.hodge_matrix_degree"]
theorem smoothProjectiveHodgeGroupMatrices_degree (Y : SmoothProjectiveComplexVariety)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)))
    (e : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    {M : Matrix J J ℂ} (hM : M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts Y.over).1
      (smoothProjectiveBettiHodgeStructure Y.over) J inferInstance inferInstance φ)
    {β α : J} (h : M β α ≠ 0) : e β = e α := by
  classical
  let _ : FiniteDimensional ℚ
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) :=
    (componentwiseBettiHodgeFacts Y.over).1
  rcases hM with ⟨g, hMg⟩
  have hbasis : Algebra.TensorProduct.basis ℂ φ = φ.baseChange ℂ := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp
  have hD : ∀ p q : ℤ,
      (smoothProjectiveBettiHodgeStructure Y.over).piece (p, q) ≠ ⊥ →
      ∃ d : ℕ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, q) ≤
        Submodule.span ℂ (φ.baseChange ℂ '' {i : J | e i = d}) := by
    intro p q hne
    let S : ℕ → Type := fun j =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) j
    have hcanon : (smoothProjectiveBettiHodgeStructure Y.over).piece (p, q) =
        (canonicalRationalHodgeStructure Y.over).piece (p, q) := by
      rw [smoothProjectiveBettiHodgeStructure_piece Y.over (p, q)]
      exact componentwiseBettiIntegral Y.over (p, q)
    by_cases hpq : 0 ≤ p ∧ 0 ≤ q
    · have hpd : ((p.toNat : ℤ) = p) := Int.toNat_of_nonneg hpq.1
      have hqd : ((q.toNat : ℤ) = q) := Int.toNat_of_nonneg hpq.2
      let d := (p + q).toNat
      have hsum : ((d : ℤ) = p + q) :=
        Int.toNat_of_nonneg (add_nonneg hpq.1 hpq.2)
      have hd : p.toNat + q.toNat = d := by omega
      let i0 : ↥(Finset.antidiagonal d) := ⟨(p.toNat, q.toNat), by
        rw [Finset.mem_antidiagonal]
        exact hd⟩
      have hcanon_le : (canonicalRationalHodgeStructure Y.over).piece (p, q) ≤
          (LinearMap.range (DirectSum.lof ℚ ℕ S d)).baseChange ℂ := by
        rw [Offline.canonicalDegreeHodgePieces Y.over d]
        have hle := le_iSup (fun i : ↥(Finset.antidiagonal d) =>
          (canonicalRationalHodgeStructure Y.over).piece
            ((i.1.1 : ℤ), (i.1.2 : ℤ))) i0
        simpa [i0, hpd, hqd] using hle
      have hrange_span : LinearMap.range (DirectSum.lof ℚ ℕ S d) ≤
          Submodule.span ℚ (φ '' {i : J | e i = d}) := by
        rintro x ⟨a, rfl⟩
        rw [DirectSum.lof_eq_of]
        rw [← φ.sum_repr (DirectSum.of _ d a)]
        refine Submodule.sum_mem _ ?_
        intro i _
        by_cases hi : e i = d
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        · have hzero := gradedBasis_repr_of_ne φ e hφ d a i hi
          rw [hzero, zero_smul]
          exact Submodule.zero_mem _
      have hbc_le : (LinearMap.range (DirectSum.lof ℚ ℕ S d)).baseChange ℂ ≤
          Submodule.span ℂ (φ.baseChange ℂ '' {i : J | e i = d}) := by
        refine le_trans (Submodule.baseChange_mono ℂ hrange_span) ?_
        rw [Submodule.baseChange_span]
        apply Submodule.span_mono
        rintro z ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp⟩
      refine ⟨d, ?_⟩
      rw [hcanon]
      exact le_trans hcanon_le hbc_le
    · exfalso
      apply hne
      rw [hcanon]
      simp [canonicalRationalHodgeStructure, hpq]
  have hentry : (φ.baseChange ℂ).repr
      (hodgeGroupComplexPointActionHom
        (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type))
        (smoothProjectiveBettiHodgeStructure Y.over) g ((φ.baseChange ℂ) α)) β = M β α := by
    have hmat := congrFun (congrFun hMg β) α
    rw [← hmat, LinearMap.toMatrix_apply]
    rw [hbasis]
    rfl
  have hnonzero : (φ.baseChange ℂ).repr
      (hodgeGroupComplexPointActionHom
        (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type))
        (smoothProjectiveBettiHodgeStructure Y.over) g ((φ.baseChange ℂ) α)) β ≠ 0 := by
    rw [hentry]
    exact h
  exact hodgeMatrix_preserves_degree φ e
    (smoothProjectiveBettiHodgeStructure Y.over) hD g β α hnonzero

end HodgeAtoms
