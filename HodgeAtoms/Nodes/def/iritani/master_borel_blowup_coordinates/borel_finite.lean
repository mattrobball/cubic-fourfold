module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.compact_singular_homology_finite_dimensional
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.singular_cohomology_complexification_bijective
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Geometry.Manifold.Complex.Orientation

public noncomputable section

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms


/-- Borel cohomology in each degree is finite-dimensional for a space whose finite
Borel approximations are compact complex manifolds at every stage. -/
theorem finiteDimensional_borelCohomology_of_stage {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {d : ℕ} [ChartedSpace (Fin d → ℂ) Y]
    (hY : BorelStageComplexManifolds Y d) (k : ℕ) :
    FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) Y k) := by
  obtain ⟨I1, I2, I3, I4, -⟩ := hY k
  letI := I1
  letI := I2
  letI := I3
  letI := I4
  haveI hmanω : IsManifold (modelWithCornersSelf ℝ (Fin (d + k) → ℂ)) ω
      (borelApproximation Y k) :=
    @TauCeti.ComplexManifold.isManifold_real (Fin (d + k) → ℂ) _ _ ω _ _ I3 I4
  haveI hmanInf : IsManifold (modelWithCornersSelf ℝ (Fin (d + k) → ℂ)) ∞
      (borelApproximation Y k) :=
    IsManifold.of_le (m := ∞) (n := ω) (by simp)
  have hhom : FiniteDimensional ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (borelApproximation Y k)) :=
    @HodgeAtoms.compact_singularHomology_finiteDimensional (Fin (d + k) → ℂ)
      (Fin (d + k) → ℂ) _ _ _ _ (modelWithCornersSelf ℝ (Fin (d + k) → ℂ)) _ _
      I3 hmanInf I1 I2 _ k
  haveI := hhom
  have hcohR : Module.Finite ℝ
      ((borelApproximation Y k).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) k) :=
    (TopCat.finite_singularCohomology_iff _ k).mpr hhom
  haveI := hcohR
  have hbij := HodgeAtoms.singularCohomologyComplexification_bijective
    (borelApproximation Y k) k
  haveI : FiniteDimensional ℂ (ℂ ⊗[ℝ]
      ((borelApproximation Y k).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) k)) := by
    infer_instance
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ hbij)

end HodgeAtoms
