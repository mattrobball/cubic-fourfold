module
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.genus_zero_vector_bundle_riemann_roch_euler_characteristic.riemann_roch_determinant
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- Truncated Euler characteristics are additive on arbitrary finite sums
of coherent sheaves on a proper scheme. -/
theorem eulerCharBelowFinBiproduct {J : Type*} [Fintype J] (M : J → X.Modules)
    [HasBiproduct M] [∀ j, (M j).IsQuasicoherent] [∀ j, (M j).IsFiniteType] (n : ℕ) :
    eulerCharBelow k X (⨁ M) n = ∑ j, eulerCharBelow k X (M j) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ∀ j, FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (M j) n) :=
      fun j => finiteDimensional_cohomology_of_isProper k X (M j) n
    simp only [eulerCharBelow_succ, ih, Finset.sum_add_distrib,
      (cohomologyBiproductLinearEquiv k M n).finrank_eq, Module.finrank_pi_fintype,
      Nat.cast_sum, Finset.mul_sum]

/-- On a proper curve the determinant degree of a rank n bundle split
into n line bundles is the sum of their degrees. -/
theorem eulerDegreeDeterminantOfLines (hdim : topologicalKrullDim X ≤ 1)
    {n : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X n) (L : Fin n → InvertibleSheaf X)
    (e : E.obj.obj ≅ ⨁ fun j => (L j).obj) :
    ((FiniteLocallyFreeSheaf.determinant X n).obj E).eulerDegree k =
      ∑ j, (L j).eulerDegree k := by
  have h := eulerCharBelow_eq_rank_mul_add_eulerDegree_determinant (k := k) hdim n E
  rw [eulerCharBelow_congr k e, eulerCharBelowFinBiproduct] at h
  rw [InvertibleSheaf.eulerDegree_eq_sub_unit] at h
  simp only [InvertibleSheaf.eulerDegree_eq_sub_unit, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (sub_eq_iff_eq_add'.mpr h).symm

end HodgeAtoms
