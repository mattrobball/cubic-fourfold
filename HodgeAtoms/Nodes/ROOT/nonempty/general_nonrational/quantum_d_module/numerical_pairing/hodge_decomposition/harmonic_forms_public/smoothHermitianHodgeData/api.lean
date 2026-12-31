module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_properties_public.smoothFormL2Pairing

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms


universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "A" => Subtype.val (smoothKForms (E := E) X)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))





set_option maxHeartbeats 350000 in
/-- Complexification of the harmonic subspace is membership of both real components in the
real harmonic subspace. -/
theorem mem_harmonicForms_iff_components
    (hg : isHermitianMetric (Module.finrank ℂ E) rfl X g) {k : ℕ}
    (hk : k ≤ 2 * Module.finrank ℂ E) (α : A k) :
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let H := TauCeti.harmonicForms (TauCeti.complexManifoldOrientation E X) (Nat.add_sub_of_le hk)
    let a := smoothKFormsToSmoothFormEquiv (E := E) X k α
    α ∈ (smoothHermitianHodgeData g hg).2.2.1 k ↔
      TauCeti.SmoothForm.mapCoeff Complex.reCLM a ∈ H ∧
      TauCeti.SmoothForm.mapCoeff Complex.imCLM a ∈ H := by
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  dsimp only
  delta smoothHermitianHodgeData
  simp only [dite_eq_left hk, Submodule.mem_comap]
  exact SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart _ _ _

/-- The exact component of the Hermitian Hodge data is the comap of the native complex
exact forms, and the Dolbeault harmonic component is contained in the Dolbeault-closed
forms. -/
theorem smoothHermitianHodgeData_exact_eq_hbar_le
    (hg : isHermitianMetric (Module.finrank ℂ E) rfl X g) :
    (∀ k, (smoothHermitianHodgeData g hg).2.1 k =
      (TauCeti.complexExactForms 𝓘(ℝ, E) X k).comap
        (smoothKFormsToSmoothFormEquiv (E := E) X k).toLinearMap) ∧
    ∀ p q, (smoothHermitianHodgeData g hg).2.2.2 p q ≤
      TauCeti.Dolbeault.closedForms E X ℂ p q := by
  delta smoothHermitianHodgeData
  exact ⟨fun k => rfl, fun p q γ hγ => hγ.1⟩

/-- Membership in the Dolbeault harmonic component of the Hermitian Hodge data is
Dolbeault closedness together with vanishing of the L² integral against every Dolbeault
exact form of the same type. -/
theorem mem_dolbeaultHarmonic_iff_closed_orthogonal
    (hg : isHermitianMetric (Module.finrank ℂ E) rfl X g) (p q : ℕ)
    (φ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X).typeForms (F := ℂ) p q) :
    φ ∈ (smoothHermitianHodgeData g hg).2.2.2 p q ↔
      φ ∈ TauCeti.Dolbeault.closedForms E X ℂ p q ∧
        ∀ η : TauCeti.Dolbeault.exactForms E X ℂ p q,
          smoothFormL2Integral g (p + q) η.1.1 φ.1 = 0 := by
  have hpair : ∀ a b : A (p + q), smoothFormL2Pairing g (p + q) a b =
      smoothFormL2Integral g (p + q)
        (smoothKFormsToSmoothFormEquiv (E := E) X (p + q) a)
        (smoothKFormsToSmoothFormEquiv (E := E) X (p + q) b) := by
    intro a b
    delta smoothFormL2Pairing
    rfl
  delta smoothHermitianHodgeData
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun η => ?_⟩
    have h3 := h2 η
    rw [hpair] at h3
    simpa using h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun η => ?_⟩
    rw [hpair]
    simpa using h2 η

end HodgeAtoms
