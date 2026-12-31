module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.DeRhamClass
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric.api
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars

public section

open CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The normalized Fubini-Study form has the native negative hyperplane class under the
library de Rham map, pulled back along the projectivization homeomorphism. -/
@[blueprint "normalized_fubini_study_native_class"]
theorem normalizedFubiniStudyNativeClass (n : ℕ)
    [SecondCountableTopology (TauCeti.ComplexProjectiveSpace n)]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (TauCeti.ComplexProjectiveSpace n)]
    (G : TauCeti.closedForms 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) 2)
    (hFS : IsNormalizedFubiniStudyMetric G.val) :
    TauCeti.deRhamHom 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) 2
      (TauCeti.deRhamCohomology.mk _ 2 G) =
      -TopCat.singularCohomologyMap
        (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n).toContinuousMap) 2
        ((TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))).singularCohomologyRealImageAddMonoidHom 2
          (((TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyIso 2).inv
            (Projectivization.hyperplaneClass (Fin (n + 1) → ℂ)))) := by
  let f := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
  have hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f :=
    (TauCeti.ComplexProjectiveSpace.contMDiff_homeomorphProjectivization (n := n) ∞).restrictScalars' ℝ
  let Ω : TauCeti.closedForms 𝓘(ℝ, Fin n → ℂ)
      (Projectivization ℂ (Fin (n + 1) → ℂ)) 2 :=
    ⟨(Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n,
      ((SymplecticGeometry.isSymplectic_fubiniStudyForm n).isClosed.smul _).mem_closedForms⟩
  have hPull : G = TauCeti.closedForms.mpullback f hf 2 Ω := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback]
    apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback]
    exact normalizedFubiniStudyMetric_real_pullback G.val hFS
  rw [hPull, ← TauCeti.deRhamCohomology.map_mk, TauCeti.deRhamHom_map hf 2,
    SymplecticGeometry.deRhamHom_fubiniStudyForm_eq_neg_hyperplaneClass, map_neg]
  rfl

end HodgeAtoms
