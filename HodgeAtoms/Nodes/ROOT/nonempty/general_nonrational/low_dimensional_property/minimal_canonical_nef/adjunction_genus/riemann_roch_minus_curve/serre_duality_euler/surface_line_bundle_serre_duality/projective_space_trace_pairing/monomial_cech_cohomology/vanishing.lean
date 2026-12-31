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

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.vanishing"]
theorem monomialCohomologyVanishing (N : ℕ) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let H : ℤ → Type := fun q =>
      if 0 ≤ q then TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q.toNat else Fin 0 → ℂ
    ∀ q : ℤ, (q < 0 ∨ (N : ℤ) < q ∨ (0 < q ∧ q < N)) →
      Subsingleton (H q) := by
  intro A p F H q hq
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  rcases hq with hneg | hgt | ⟨hpos, hlt⟩
  · have hnot : ¬ (0 ≤ q) := not_le.mpr hneg
    change Subsingleton (if 0 ≤ q then _ else Fin 0 → ℂ)
    simp only [hnot, ↓reduceIte]
    infer_instance
  · have hnn : 0 ≤ q := by omega
    change Subsingleton (if 0 ≤ q then _ else Fin 0 → ℂ)
    simp only [hnn, ↓reduceIte]
    exact projMvPolynomial_subsingleton_cohomology ℂ N F q.toNat (by omega)
  · have hnn : 0 ≤ q := by omega
    change Subsingleton (if 0 ≤ q then _ else Fin 0 → ℂ)
    simp only [hnn, ↓reduceIte]
    let bSym := Pi.basisFun ℂ (Fin (N + 1))
    let fSym := (basisProjComparison ℂ (Fin (N + 1) → ℂ) (Fin (N + 1)) bSym).inv
    let Fsym := Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (N + 1) → ℂ)) k
    obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ N k
    have hsub : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fsym q.toNat) :=
      bSym.subsingleton_cohomology_twistingSheaf_of_lt_card k (by omega) (by
        simp only [Fintype.card_fin]
        omega)
    let := hsub
    let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ q.toNat
    let ep := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso fSym Fsym q.toNat
    exact (e.toEquiv.trans ep.addCommGroupIsoToAddEquiv.toEquiv).subsingleton

end HodgeAtoms
