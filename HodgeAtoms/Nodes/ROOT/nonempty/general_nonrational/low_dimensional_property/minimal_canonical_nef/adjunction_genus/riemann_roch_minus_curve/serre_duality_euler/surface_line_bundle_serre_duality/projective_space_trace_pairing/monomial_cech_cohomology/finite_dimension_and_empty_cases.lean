module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.finite_dimension_and_empty_cases"]
theorem monomialCohomologyFiniteAndEmptyCases (N : ℕ) (_hN : 1 ≤ N) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let E₀ := {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}
    let Eₙ := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    (∀ q : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
    (k < 0 → IsEmpty E₀ ∧
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0)) ∧
    ((-N : ℤ) - 1 < k → IsEmpty Eₙ ∧
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F N)) := by
  intro A p F E₀ Eₙ
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let bSym := Pi.basisFun ℂ (Fin (N + 1))
  let fSym := (basisProjComparison ℂ (Fin (N + 1) → ℂ) (Fin (N + 1)) bSym).inv
  let Fsym := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (N + 1) → ℂ)) k
  obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ N k
  have transfer (q : ℕ)
      (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fsym q)) :
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) := by
    let := h
    let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ q
    let ep := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso fSym Fsym q
    exact (e.toEquiv.trans ep.addCommGroupIsoToAddEquiv.toEquiv).subsingleton
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have htw := (projective_space_twists_and_cohomological_dimension ℂ N).1 k q
    have hp_eq : (relativeProjOverComplex (R := ℂ) (A := MvPolynomial (Fin (N + 1)) ℂ)
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).hom = p := by
      dsimp only [relativeProjOverComplex, p]
      exact Proj.toSpecCoeff_def _
    have hOverEq :
        (⟨(relativeProjOverComplex (R := ℂ) (A := MvPolynomial (Fin (N + 1)) ℂ)
          (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).hom⟩ :
          (Proj A).Over (Spec (.of ℂ))) = ⟨p⟩ :=
      congrArg OverClass.ofHom hp_eq
    exact hOverEq ▸ htw.1
  · intro hk
    refine ⟨⟨fun a => ?_⟩,
      transfer 0 (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hk bSym)⟩
    have hs : (0 : ℤ) ≤ ∑ j : Fin (N + 1), a.1 j :=
      Finset.sum_nonneg fun j _ => a.2.1 j
    rw [a.2.2] at hs
    omega
  · intro hk
    have hk' : -(Fintype.card (Fin (N + 1)) : ℤ) < k := by
      simp only [Fintype.card_fin]
      omega
    refine ⟨⟨fun a => ?_⟩,
      transfer N (bSym.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hk' (by omega))⟩
    have hs : ∑ j : Fin (N + 1), a.1 j ≤ ∑ _j : Fin (N + 1), (-1 : ℤ) :=
      Finset.sum_le_sum fun j _ => by
        have hlt := a.2.1 j
        omega
    rw [a.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    have hs' : k ≤ -((N + 1 : ℕ) : ℤ) := by
      simpa using hs
    omega

end HodgeAtoms
