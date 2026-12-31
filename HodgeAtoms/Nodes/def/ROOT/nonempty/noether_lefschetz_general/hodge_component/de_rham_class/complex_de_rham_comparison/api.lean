module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public section
open scoped Manifold ContDiff TensorProduct
/-- The complex comparison extends the native real de Rham homomorphism. -/
theorem HodgeAtoms.complexDeRhamComparison_ofReal
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (k : ℕ) (a : TauCeti.deRhamCohomology I M k) :
    HodgeAtoms.complexDeRhamComparison I M k
        (TauCeti.complexDeRhamCohomology.ofReal I k a) =
      HodgeAtoms.singularCohomologyComplexification (TopCat.of M) k
        (1 ⊗ₜ[ℝ] TauCeti.deRhamHom I M k a) := by
  have hsymm : (TauCeti.complexDeRhamCohomology.complexificationEquiv I k).symm
      (TauCeti.complexDeRhamCohomology.ofReal I k a) = 1 ⊗ₜ[ℝ] a := by
    rw [LinearEquiv.symm_apply_eq, TauCeti.complexDeRhamCohomology.complexificationEquiv_tmul,
      one_smul]
  simp only [HodgeAtoms.complexDeRhamComparison, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hsymm, LinearMap.baseChange_tmul]
