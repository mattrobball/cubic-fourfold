module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Classical DirectSum TensorProduct

namespace HodgeAtoms

/-- The coefficient comparison of the total Betti spaces on a degree-zero tensor
pulls out the tensor coefficient. -/
private theorem totalBettiComparison_one_apply
    (X : SmoothProjectiveComplexVariety)
    (x : DirectSum ℕ (fun n => ↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over)))))) :
    letI : ∀ n, Module ℚ (↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over))))) :=
      fun n => Module.compHom _ (algebraMap ℚ ℂ)
    (smoothProjectiveTotalBettiCoefficientComparison X.over).1 ((1 : ℂ) ⊗ₜ[ℚ] x) =
      DirectSum.lmap (fun n => (@complexCoefficients.{0} (ComplexPoint X.over) inferInstance n).1.1) x := by
  letI : ∀ n, Module ℚ (↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over))))) :=
    fun n => Module.compHom _ (algebraMap ℚ ℂ)
  dsimp only
  have h := (smoothProjectiveTotalBettiCoefficientComparison X.over).2 (1 : ℂ) x
  simpa using h

/-- Every vector of the first quantum Poincaré basis is homogeneous in the degree of the
corresponding rational Betti basis vector. -/
theorem quantumPoincareBasis_fst_homogeneous
    (X : SmoothProjectiveComplexVariety) {LX : ℕ}
    (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (i : Fin (LX + 1)) :
    ∃ a : ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) (eX i)),
      (HodgeAtoms.quantumPoincareBasis X φX).1 i = DirectSum.of _ (eX i) a := by
  classical
  letI : ∀ n, Module ℚ (↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over))))) :=
    fun n => Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨a₀, ha₀⟩ := hφX i
  rw [quantumPoincareBasis_fst_apply X φX i, ha₀]
  dsimp only
  simp only [DirectSum.coe_congrLinearEquiv]
  erw [DirectSum.lmap_of]
  rw [totalBettiComparison_one_apply]
  erw [DirectSum.lmap_of]
  rw [complexPointULiftToBetti_of]
  exact ⟨_, rfl⟩

/-- In the first quantum Poincaré basis, the coordinate of a vector supported in degree `m`
at an index whose degree is not `m` vanishes. -/
theorem quantumPoincareBasis_repr_eq_zero_of_ne
    (X : SmoothProjectiveComplexVariety) {LX : ℕ}
    (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (m : ℕ) (α : ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) m))
    (i : Fin (LX + 1)) (hne : eX i ≠ m) :
    (HodgeAtoms.quantumPoincareBasis X φX).1.repr (DirectSum.of _ m α) i = 0 := by
  classical
  let e := (HodgeAtoms.quantumPoincareBasis X φX).1
  let u : DirectSum ℕ (fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)) :=
    DirectSum.of _ m α
  let S : Finset (Fin (LX + 1)) := Finset.univ.filter (fun j => eX j = eX i)
  have hhom : ∀ j : Fin (LX + 1),
      ∃ a : ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) (eX j)),
        e j = DirectSum.of _ (eX j) a := fun j =>
    quantumPoincareBasis_fst_homogeneous X φX eX hφX j
  choose c hc using hhom
  have hv : (∑ j ∈ S, e.repr u j • e j) = 0 := by
    apply DFinsupp.ext
    intro k
    by_cases hk : k = eX i
    · subst hk
      have hu0 : u (eX i) = 0 := by
        change (DirectSum.of (fun n : ℕ =>
          ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)) m α) (eX i) = 0
        exact @DirectSum.of_eq_of_ne ℕ
          (fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)) _ _
          m (eX i) α hne
      have hsum : (∑ j ∈ S, e.repr u j • e j) (eX i) = u (eX i) := by
        rw [DirectSum.sum_apply]
        have hfull : (∑ j : Fin (LX + 1), e.repr u j • e j) (eX i) = u (eX i) := by
          rw [Module.Basis.sum_repr e u]
        rw [← hfull]
        rw [DirectSum.sum_apply]
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro j _ hj
        have hje : eX j ≠ eX i := by
          intro heq
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        rw [DirectSum.smul_apply, hc j,
          @DirectSum.of_eq_of_ne ℕ
            (fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)) _ _
            (eX j) (eX i) (c j) (Ne.symm hje), smul_zero]
      change (∑ j ∈ S, e.repr u j • e j) (eX i) = 0
      rw [hsum, hu0]
    · change (∑ j ∈ S, e.repr u j • e j) k = 0
      rw [DirectSum.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hje : eX j = eX i := (Finset.mem_filter.mp hj).2
      have hkj : k ≠ eX j := by
        intro h
        exact hk (h.trans hje)
      rw [DirectSum.smul_apply, hc j,
        @DirectSum.of_eq_of_ne ℕ
          (fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n)) _ _
          (eX j) k (c j) hkj, smul_zero]
  have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hres := (linearIndependent_iff'.mp e.linearIndependent) S
    (fun j => e.repr u j) hv i hmem
  change e.repr u i = 0
  exact hres

end HodgeAtoms
