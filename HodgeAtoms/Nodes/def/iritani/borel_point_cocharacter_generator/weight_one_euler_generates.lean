module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_complement_vanishes
public import SymplecticGeometry.Topology.VectorBundle.Thom.CupEulerClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.Sphere.Basic
import SymplecticGeometry.Algebra.Module.IntSMul

public noncomputable section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- The integral Euler class of the weight-one line on complex projective two-space
 generates degree-two integral cohomology. -/
theorem weightOneLineBundle_euler_generates :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    ∀ β : P.integralCohomology 2, ∃ m : ℤ,
      β = m • (P.uliftIntegralCohomologyIso 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle 2).Fiber
          (Module.finrank_self ℂ)) := by
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let eul : P.integralCohomology 2 := (P.uliftIntegralCohomologyIso 2).hom
    (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle 2).Fiber
      (Module.finrank_self ℂ))
  let E0 := TauCeti.zeroSectionCompl ℂ (weightOneLineBundle 2).Fiber
  obtain ⟨esphere⟩ := weightOneLineBundle_zeroSectionCompl_homotopySphere 2
  have hrank : Module.finrank ℝ (Fin 3 → ℂ) = 5 + 1 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have hz (q : ℕ) (hq0 : q ≠ 0) (hq5 : q ≠ 5) :
      CategoryTheory.Limits.IsZero ((TopCat.of E0).integralCohomology q) := by
    have hs := TopCat.isZero_integralCohomology_sphere_of_ne hrank hq0 hq5
    exact hs.of_iso (esphere.singularCohomologyIso (ModuleCat.of ℤ (ULift ℤ)) ℤ
      (ModuleCat.of ℤ ℤ) q).symm
  have hbij := TauCeti.bijective_integralCup_complexEulerClass
    (E := (weightOneLineBundle 2).Fiber) (r := 0) (Module.finrank_self ℂ)
    (p := 0) (l := 1) (m := 2) rfl rfl
    (hz 1 (by omega) (by omega)) (hz 2 (by omega) (by omega))
  have hgen : ∀ β : P.integralCohomology 2, ∃ m : ℤ, β = m • eul := by
    intro β
    obtain ⟨a, ha⟩ := hbij.surjective β
    obtain ⟨m, hm⟩ := (TopCat.bijective_zsmul_integralCohomologyOne P).surjective a
    refine ⟨m, ?_⟩
    rw [← ha, ← hm]
    simp only [map_zsmul, LinearMap.zsmul_apply]
    rw [TopCat.integralCup_integralCohomologyOne]
  exact hgen

end HodgeAtoms
