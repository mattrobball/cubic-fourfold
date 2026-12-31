module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.relative_rational_pairing_complex_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.EulerClass

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

-- Use the module linearity also used by the integral cochain comparison and the Thom class.
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

open AlgebraicGeometry.ComplexPoint

/-- A simple prime section gives a supported lift of its Chern class of normal degree one. -/
@[blueprint "section_chern_normal_slice"]
theorem section_chern_normal_slice
    (k : ℕ) (X : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hself : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E₀ = 1)
    (hother : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral V.left] (i : V ⟶ X) [IsClosedImmersion i.left]
    (hsupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left))
    (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q)) :
    let orientation := analytic_manifold_orientation_fundamental_class (k + 1) X
    letI : T2Space (ComplexPoint X) := orientation.1.2.2.1
    letI : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
    letI : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) :=
      orientation.1.2.2.2.2
    let P := TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map i))ᶜ
    let W := smoothClosedSupportNeighborhood U Z q k (k + 1) z ⊤ (by trivial)
    let Q := smoothClosedSupportNeighborhoodPair U Z q k (k + 1) z ⊤ (by trivial)
    let f : Q ⟶ P := TopPair.ofSubsetMap
      (TopCat.ofHom ((Point.continuousMap j).comp (ContinuousMap.subtypeVal (W : Set _))))
      (B := {x : W | x.1 ∉ Set.range (Point.map q)})
      (B' := (Set.range (Point.map i))ᶜ)
      (fun x hx hi => hx ((hpreimage x.1).mp hi))
    let A := ModuleCat.of ℚ ℚ
    let ν := (relativeHomologyTauCetiIso ℚ Q 2).hom
      (show RelativeHomology ℚ Q 2 from
        (show 2 * (k + 1 - k) = 2 by omega) ▸
          smoothClosedSupportNormalClass U Z q k (k + 1) z ⊤ (by trivial))
    let normalValue := fun α : P.singularCohomology A ℚ A 2 =>
      (Q.singularKronecker ℚ 2 (TopPair.singularCohomologyMap f 2 α)).hom ν
    let L := generalAnalyticLineBundle X M
    letI : L.IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic X M).1 (k + 1)
    let c₁Q := (integralCoefficientMap P.fst 2).hom
      ((cochainModelComparison ℤ P.fst 2).hom
        (integralFirstChernClass (k + 1) (ComplexPoint X) L.Fiber))
    ∃ α : P.singularCohomology A ℚ A 2,
      P.singularCohomologyπ A ℚ A 2 α = c₁Q ∧ normalValue α = 1 := by
  intro orientation P W Q f A ν normalValue L c₁Q
  let : CompactSpace (ComplexPoint X) := orientation.1.1
  let : T2Space (ComplexPoint X) := orientation.1.2.2.1
  let : SecondCountableTopology (ComplexPoint X) := orientation.1.2.2.2.1
  let : IsManifold 𝓘(ℂ, Fin (k + 1) → ℂ) ω (ComplexPoint X) := orientation.1.2.2.2.2
  let : L.IsContMDiff 𝓘(ℂ, Fin (k + 1) → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X M).1 (k + 1)
  let : VectorBundle ℝ ℂ L.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ L.Fiber
  let B := ModuleCat.of ℤ ℤ
  let E := TauCeti.thomPair ℂ L.Fiber
  obtain ⟨s, hs, hS, himage⟩ :=
    prime_section_normal_image k X M t ht E₀ hself hother V i hsupport U Z j q z hpreimage
  let σ : P ⟶ E := TauCeti.thomPairMapOfNeZero ⟨_, hs⟩ hS
  obtain ⟨u, heuler, hfiber⟩ := exists_lineThomClass_normalizedOnFibers (n := k + 1) L
  obtain ⟨v, hforget, htest⟩ := relative_rational_pairing_complex_line E 1 u
  refine ⟨TopPair.singularCohomologyMap σ 2 v, ?_, ?_⟩
  · have hnat (a : E.fst.singularCohomology B ℤ B 2) :
        TopCat.singularCohomologyMap (R := A) (k := ℚ) (M := A) (TopPair.Hom.fst σ) 2
            ((integralCoefficientMap E.fst 2).hom a) =
          (integralCoefficientMap P.fst 2).hom
            (TopCat.singularCohomologyMap (TopPair.Hom.fst σ) 2 a) := by
      let c := (cochainModelComparison ℤ E.fst 2).inv a
      have hc : (cochainModelComparison ℤ E.fst 2).hom c = a :=
        ConcreteCategory.congr_hom (cochainModelComparison ℤ E.fst 2).inv_hom_id a
      have h := integralCoefficientMap_cochainModelComparison_natural 2 (TopPair.Hom.fst σ) c
      rw [integralCochainModelComparison_naturality, hc] at h
      exact h.symm
    have hπQ := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := A) (k := ℚ) (M := A) σ 2) v
    have hπZ := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := B) (k := ℤ) (M := B) σ 2) u
    have hsEuler := ConcreteCategory.congr_hom
      (TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero
        (R := B) (k := ℤ) (M := B) ℂ L.Fiber hs hS 2) u
    exact hπQ.symm.trans
      ((congrArg (TopCat.singularCohomologyMap (R := A) (k := ℚ) (M := A)
        (TopPair.Hom.fst σ) 2).hom hforget).trans
        ((hnat _).trans (congrArg (integralCoefficientMap P.fst 2).hom
          (hπZ.trans (hsEuler.symm.trans heuler)))))
  · let b := Point.map j (Point.map q z)
    let d : puncturedPair ℂ 1 ⟶ E :=
      puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b
    have hval := (htest d).trans
      ((congrArg (fun x : ℤ => (x : ℚ)) (hfiber b)).trans Int.cast_one)
    rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply] at hval
    change (Q.singularKronecker ℚ 2
      (TopPair.singularCohomologyMap f 2 (TopPair.singularCohomologyMap σ 2 v))).hom ν = 1
    rw [← TopPair.singularCohomologyMap_comp_apply, TopPair.singularKronecker_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (congrArg (E.singularKronecker ℚ 2 v).hom himage).trans hval

end HodgeAtoms
