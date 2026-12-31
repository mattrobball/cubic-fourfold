module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Comparing expansions in the homogeneous quantum and transported Betti bases
preserves the coefficient of the unit. -/
theorem iritaniCenterUnitCoordinate (Z : SmoothProjectiveComplexVariety)
    {Y : Over (Spec (CommRingCat.of ℂ))} (e : Z.over ≅ Y)
    {L : ℕ} (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n))
    (d : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (d i) a)
    (hu : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    {ι : ℕ → Type} [Fintype (Σ n, ι n)]
    (b : ∀ n, Module.Basis (ι n) ℂ ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n))
    (i₀ : ι 0) (hi : b 0 i₀ = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Y)))
    (f : Fin (L + 1) → ℂ) (g : (Σ n, ι n) → ℂ) :
    let betti (n : ℕ) := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
      (ComplexShape.up ℕ) n).mapIso (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y)))).toLinearEquiv
    let v (i : Σ n, ι n) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n :=
      DirectSum.of _ i.1 (Singular.cohomologyMap ℂ i.1 (TopCat.ofHom (Point.continuousMap e.hom))
        (betti i.1 (b i.1 i.2)))
    (∑ l, f l • (quantumPoincareBasis Z φ).1 l) = ∑ i, g i • v i →
      f 0 = g ⟨0, i₀⟩ := by
  classical
  intro betti v h
  let T := TopCat.of (ComplexPoint Z.over)
  let U := TopCat.of (ComplexPoint Y)
  let : PathConnectedSpace T :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace (X := Z.over)).mpr
      (complexPoint_connectedSpace Z.over)
  have hd : d 0 = 0 := degree_zero_of_unit φ d hφ hu
  have unique (i : ι 0) : i = i₀ := by
    apply eq_of_basis_of_span_singleton
      ((b 0).map ((betti 0).trans (overIsoCohomologyEquiv e 0)))
      (Singular.cohomologyUnitZero ℂ T)
    intro x
    obtain ⟨r, hr⟩ := Singular.exists_smul_cohomologyUnitZero ℂ T x
    exact ⟨r, hr.symm⟩
  let B := (quantumPoincareBasis Z φ).1
  have hv : v ⟨0, i₀⟩ = B 0 := by
    have hb : betti 0 = bettiEquiv U 0 := by
      rw [bettiEquiv_eq_cochainModel_symm, cochainModelComparison_eq_homologyMapIso]
      rfl
    dsimp only [v, B]
    rw [quantumPoincareBasis_fst_zero_eq_of_unit Z L φ hu, hi, hb,
      ← overIsoCohomologyEquiv_apply, overIsoCohomologyEquiv_unit]
  have hz (i : Σ n, ι n) (hne : i ≠ ⟨0, i₀⟩) : B.coord 0 (v i) = 0 := by
    rw [Module.Basis.coord_apply]
    refine quantumPoincareBasis_repr_eq_zero_of_ne Z φ d hφ i.1 _ 0 ?_
    rw [hd]
    obtain ⟨n, j⟩ := i
    change 0 ≠ n
    rintro rfl
    exact hne (congrArg (Sigma.mk 0) (unique j))
  have hc := congrArg (B.coord 0) h
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (⟨0, i₀⟩ : Σ n, ι n) (Finset.mem_univ _)] at hc
  · rw [hv] at hc
    simpa [B, Module.Basis.coord_apply] using hc
  · intro i _ hne
    rw [map_smul, hz i hne, smul_zero]
  · intro l _ hne
    simp [B, Module.Basis.coord_apply, hne]

end HodgeAtoms
