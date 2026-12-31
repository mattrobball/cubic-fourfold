module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.integration_conjugation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.native_representative
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

set_option cleanup.letToHave false in
/-- The de Rham class map commutes with complex conjugation: if the closed complex `k`-form `ψ`
is the pointwise complex conjugate of the closed complex `k`-form `φ`, then complex conjugation
`c_k` on `H^k(M;ℂ)` sends the class of `φ` to the class of `ψ`. The map
`HodgeAtoms.complexConjugation` conjugates the scalar factor in `ℂ ⊗[ℚ] H^k(M;ℚ)`,
which corresponds under tensor symmetry to `id ⊗ conj` on `H^k(M;ℚ) ⊗[ℚ] ℂ`.
The cohomology map induced by `singularCochainULiftIso` sends both de Rham classes
to the `ULift ℂ`-coefficient model on which `c_k` acts. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj"]
theorem HodgeAtoms.deRhamClassMap_conj
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of M)).homology n))
    (k : ℕ) (φ ψ : (HodgeAtoms.closedForms E M).1 k)
    (hψ : ∀ (x : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) x),
      (ψ.1.1 x) v = starRingEnd ℂ ((φ.1.1 x) v)) :
    let toLiftedCoefficients := ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of M)).1.symm).hom.hom
    (HodgeAtoms.complexConjugation M hfinite k).1
        (toLiftedCoefficients (HodgeAtoms.deRhamClassMap (E := E) M k φ)) =
      toLiftedCoefficients (HodgeAtoms.deRhamClassMap (E := E) M k ψ) := by
  let I := 𝓘(ℝ, E)
  let integrate := HodgeAtoms.complexDeRhamComparison I M k
  obtain ⟨a, ha, hφ⟩ := HodgeAtoms.deRhamClassMap_hasNativeRepresentative M k φ
  obtain ⟨b, hb, hψclass⟩ := HodgeAtoms.deRhamClassMap_hasNativeRepresentative M k ψ
  have hValues (x : M) (v : Fin k → TangentSpace I x) :
      b.val.val x v = starRingEnd ℂ (a.val.val x v) :=
    (hb x v).trans ((hψ x v).trans (congrArg (starRingEnd ℂ) (ha x v).symm))
  have hab : TauCeti.complexClosedForms.conj I a = b := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change (TauCeti.complexClosedForms.conj I a).val.val x v = b.val.val x v
    rw [TauCeti.complexClosedForms.coe_conj]
    change ((TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) a.val :
      TauCeti.RoughForm I M ℂ k) x) v = _
    rw [TauCeti.SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]
    exact (hValues x v).symm
  intro lift
  let c := (HodgeAtoms.complexConjugation M hfinite k).1
  rw [HodgeAtoms.deRhamClassMap_eq]
  have hmk := TauCeti.complexDeRhamCohomology.conj_mk I k a
  have hstep : c (lift (integrate (TauCeti.complexDeRhamCohomology.mk I k a))) =
      lift (integrate (TauCeti.complexDeRhamCohomology.mk I k b)) :=
    (HodgeAtoms.integrationComparisonULift_conj M hfinite k _).trans
      (congrArg (fun z => lift (integrate z))
        (hmk.trans (congrArg (TauCeti.complexDeRhamCohomology.mk I k) hab)))
  exact (congrArg (fun z => c (lift z)) hφ).trans
    (hstep.trans (congrArg lift hψclass.symm))
