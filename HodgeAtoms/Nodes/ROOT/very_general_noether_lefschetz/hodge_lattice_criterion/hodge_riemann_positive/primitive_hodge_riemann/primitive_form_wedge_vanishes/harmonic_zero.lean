module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.harmonic_zero_native_class
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public section
open Bundle CategoryTheory TauCeti SymplecticGeometry HodgeAtoms
open scoped BigOperators Manifold ContDiff
/-- On a compact Kähler manifold, a de Rham harmonic closed form whose de Rham class vanishes is zero. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.harmonic_zero"]
theorem primitiveHodgeRiemann_primitive_form_wedge_vanishes_harmonic_zero
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [FiniteDimensional ℝ E]
      [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
      [IsManifold 𝓘(ℝ, E) ∞ X]
      [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    (k : ℕ) (β : (HodgeAtoms.closedForms E X).1 k)
    (hHarm : β.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
      (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm)).2.2.1 k)
    (hCl : (HodgeAtoms.deRhamClass (E := E) X).1 k β = 0) :
    β = 0 := by
  let e := smoothKFormsToSmoothFormEquiv (E := E) X k
  apply Subtype.ext
  apply e.injective
  change e β.val = e 0
  rw [e.map_zero]
  by_cases hk : k ≤ 2 * Module.finrank ℂ E
  · let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E X
    let hkl := Nat.add_sub_of_le hk
    obtain ⟨φ, hφ, hclass⟩ := harmonic_zero_native_class σ hσ k β hHarm hk
    have hc := (integrationComparison_bijective_degrees (E := E) X k).1
      (hclass.trans (hCl.trans (map_zero _).symm))
    have hzero : φ = 0 :=
      (complexHarmonicForms.toComplexDeRhamCohomology_bijective o hkl).1
        (hc.trans (map_zero _).symm)
    rw [← hφ]
    exact congrArg Subtype.val hzero
  · apply SmoothForm.eq_zero_of_finrank_lt
    rw [finrank_real_of_complex]
    exact Nat.lt_of_not_ge hk
end
