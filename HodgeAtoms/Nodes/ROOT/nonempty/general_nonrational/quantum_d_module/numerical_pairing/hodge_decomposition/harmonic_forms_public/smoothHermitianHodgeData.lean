module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric_public.isHermitianMetric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_properties_public.smoothFormL2Pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smooth_hermitian_form_pairing_integrable_public.integrable_complexAlternatingFormInner

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms


universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "A" => Subtype.val (smoothKForms (E := E) X)
local notation "J" => (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))

/-- The L² pairing of smooth complex forms, with integrability, conjugate symmetry, and
positive definiteness, together with the exact, de Rham harmonic, and Dolbeault harmonic
subspaces. The de Rham factor extends scalars from the real Hodge-Laplacian kernel in the
canonical complex orientation. Above the real dimension the form space is zero. The L²
pairing and Dolbeault factor use complex coefficients for conjugation and bidegrees. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms"]
noncomputable def smoothHermitianHodgeData
    (_hg : isHermitianMetric (Module.finrank ℂ E) rfl X g) :
    {B : ∀ k, A k →ₗ⋆[ℂ] A k →ₗ[ℂ] ℂ //
      (letI : MeasurableSpace X := borel X
       letI : BorelSpace X := ⟨rfl⟩
       letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
       letI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
       ∀ k (α β : A k), Integrable (fun x => complexAlternatingFormInner k (α.1 x) (β.1 x))
         (TauCeti.riemannianVolume 𝓘(ℝ, E) X)) ∧
      (∀ k (α β : A k), star (B k α β) = B k β α) ∧
      (∀ k (α : A k), (B k α α).im = 0 ∧ 0 ≤ (B k α α).re ∧ (B k α α = 0 ↔ α = 0))} ×
      (∀ k, Submodule ℂ (A k)) ×
      (∀ k, Submodule ℂ (A k)) ×
      (∀ p q, Submodule ℂ ((J).typeForms (F := ℂ) p q)) :=
  let B := smoothFormL2Pairing g
  -- Both carrier presentations use the rough exterior derivative
  -- (see exteriorDerivative_eq_mextDeriv and TauCeti.mextDerivₗ_apply).
  let exactForms (k : ℕ) :=
    (TauCeti.complexExactForms 𝓘(ℝ, E) X k).comap
      (smoothKFormsToSmoothFormEquiv (E := E) X k).toLinearMap
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let m := 2 * Module.finrank ℂ E
  let o := TauCeti.complexManifoldOrientation E X
  ⟨⟨B, by
      refine ⟨?_, ?_, ?_⟩
      · intro k α β
        let e := smoothKFormsToSmoothFormEquiv (E := E) X k
        have hα : (e α).1 = α.1 := congrArg Subtype.val (e.symm_apply_apply α)
        have hβ : (e β).1 = β.1 := congrArg Subtype.val (e.symm_apply_apply β)
        have hfun : (fun x => complexAlternatingFormInner k (α.1 x) (β.1 x)) =
            (fun x => complexAlternatingFormInner k ((e α).1 x) ((e β).1 x)) := by
          funext x
          exact congrArg₂ (complexAlternatingFormInner k) (congrFun hα x) (congrFun hβ x)
        rw [hfun]
        exact integrable_complexAlternatingFormInner g k (e α) (e β)
      · intro k α β
        let e := smoothKFormsToSmoothFormEquiv (E := E) X k
        change star (smoothFormL2Integral g k (e α) (e β)) =
          smoothFormL2Integral g k (e β) (e α)
        exact (smoothFormL2Integral_properties g k).2.2.2.2.1 (e α) (e β)
      · intro k α
        let e := smoothKFormsToSmoothFormEquiv (E := E) X k
        change (smoothFormL2Integral g k (e α) (e α)).im = 0 ∧
          0 ≤ (smoothFormL2Integral g k (e α) (e α)).re ∧
          (smoothFormL2Integral g k (e α) (e α) = 0 ↔ α = 0)
        have hpos := (smoothFormL2Integral_properties g k).2.2.2.2.2 (e α)
        refine ⟨hpos.1, hpos.2.1, ?_⟩
        rw [hpos.2.2]
        constructor
        · intro h
          exact e.injective h
        · intro h
          rw [h]
          exact e.map_zero
      ⟩,
    exactForms,
    fun k =>
      if hk : k ≤ m then
        (SymplecticGeometry.complexHarmonicForms o (Nat.add_sub_of_le hk)).comap
          (smoothKFormsToSmoothFormEquiv (E := E) X k).toLinearMap
      else ⊥,
    fun p q =>
      let inclusion := (smoothKFormsToSmoothFormEquiv (E := E) X (p + q)).symm.toLinearMap.comp
        ((J).typeForms (F := ℂ) p q).subtype
      TauCeti.Dolbeault.closedForms E X ℂ p q ⊓
        ⨅ η : TauCeti.Dolbeault.exactForms E X ℂ p q,
          LinearMap.ker ((B (p + q) (inclusion η.1)).comp inclusion)⟩






end HodgeAtoms
