module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api
public import SymplecticGeometry.Geometry.Manifold.DeRham.SmoothFamily.GoodCover
@[expose] public section
open Bundle CategoryTheory TauCeti SymplecticGeometry HodgeAtoms
open scoped BigOperators Manifold ContDiff
/-- Integration on the actual closed harmonic form gives its project singular class. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_wedge_vanishes.harmonic_zero.native_class"]
theorem HodgeAtoms.harmonic_zero_native_class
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
    (hk : k ≤ 2 * Module.finrank ℂ E) :
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E X
    let hkl := Nat.add_sub_of_le hk
    ∃ φ : complexHarmonicForms o hkl,
      φ.val = smoothKFormsToSmoothFormEquiv (E := E) X k β.val ∧
      complexDeRhamComparison 𝓘(ℝ, E) X k
          (complexHarmonicForms.toComplexDeRhamCohomology o hkl φ) =
        (deRhamClass (E := E) X).1 k β := by
  have hHerm : HodgeAtoms.isHermitianMetric (Module.finrank ℂ E) rfl X hσ.compatible.metric :=
    fun x v w => by
      convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
        exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let o := complexManifoldOrientation E X
  let hkl := Nat.add_sub_of_le hk
  let a := smoothKFormsToSmoothFormEquiv (E := E) X k β.val
  have ha : a ∈ complexHarmonicForms o hkl :=
    (mem_complexHarmonicForms_iff_realPart_imaginaryPart o hkl a).2
      ((mem_harmonicForms_iff_components hσ.compatible.metric hHerm hk β.val).1 hHarm)
  refine ⟨⟨a, ha⟩, rfl, ?_⟩
  rw [complexHarmonicForms.toComplexDeRhamCohomology_apply]
  have hFst : ((deRhamClass (E := E) X).1 k) = HodgeAtoms.deRhamClassMap (E := E) X k := by
    rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap]
  rw [hFst, HodgeAtoms.deRhamClassMap_eq]
  rfl

end
