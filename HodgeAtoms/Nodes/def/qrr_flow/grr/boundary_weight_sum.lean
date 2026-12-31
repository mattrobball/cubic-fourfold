module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms

/-- The sum, over all irreducible components of a genus-zero `n`-pointed prestable curve
over an algebraically closed field, of `-2` plus the special-point count at the generic
point plus three times the Euler degree of the pullback of an invertible sheaf to the
component normalization, equals three times the Euler degree of the sheaf plus `n - 2`. -/
theorem qrrWeightSum {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (h : Stack.GenusZero C.toBase)
    (L : InvertibleSheaf C.total) [Fintype (irreducibleComponents C.total)] :
  letI : C.total.Over (Spec (.of K)) := ⟨C.toBase⟩
  (∑ v : irreducibleComponents C.total,
    let x := v.property.1.genericPoint
    let f := C.total.fromSpecResidueField x
    letI : f.normalization.Over (Spec (.of K)) := ⟨f.fromNormalization ≫ C.toBase⟩
    (-2 : ℤ) + HodgeAtoms.specialPointCount C x +
      3 * ((InvertibleSheaf.pullback f.fromNormalization).obj L).eulerDegree K) =
    3 * L.eulerDegree K + n - 2 := by
  have huniv : ∀ {α : Type} (i1 i2 : Fintype α),
      @Finset.univ α i1 = @Finset.univ α i2 := by
    intro α i1 i2
    ext x
    simp
  have hcard : ∀ {α : Type} (i1 i2 : Fintype α),
      @Fintype.card α i1 = @Fintype.card α i2 :=
    fun i1 i2 => congrArg Finset.card (huniv i1 i2)
  have h1 := genus_zero_special_point_sum K n C h
  have h2 := nodal_euler_degree_sum_normalizations K C.total C.toBase L
  dsimp only at h1 h2
  rw [huniv (Fintype.ofFinite _) inferInstance,
    hcard (Fintype.ofFinite _) inferInstance] at h1
  rw [huniv (Fintype.ofFinite _) inferInstance] at h2
  dsimp only at h2 ⊢
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h2, h1,
    Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul]
  ring

end HodgeAtoms
