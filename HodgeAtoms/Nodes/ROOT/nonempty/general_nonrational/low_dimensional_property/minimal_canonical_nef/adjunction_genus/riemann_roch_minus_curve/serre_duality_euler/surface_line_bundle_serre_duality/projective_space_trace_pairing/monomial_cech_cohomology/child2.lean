module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child1
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For `N : ℕ` and `k : ℤ`, let `A = MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ`, let
`F = Proj.twistingSheaf A k` be the twisting sheaf `𝒪(k)` on `ℙ^N_ℂ = Proj A`, and let
`U_i = D₊(X_i)` be the standard affine open cover of `Proj A`. The explicit Čech monomial basis
families in degree `0` and degree `N` assign to each nonnegative exponent vector
`a ∈ E₀ = {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ ∑ j, a j = k}` the image under the Leray
Čech-to-derived cohomology isomorphism `AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology`
in `H⁰(ℙ^N_ℂ, 𝒪(k))` of the homology class of the Čech `0`-cocycle `(cechMonomialCochains N k).1 a`
of `1 · x^a`, and to each all-negative exponent vector
`a ∈ Eₙ = {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ ∑ j, a j = k}` the image in `H^N(ℙ^N_ℂ, 𝒪(k))`
of the homology class of the alternating Čech `N`-cocycle `(cechMonomialCochains N k).2 a`
assigning `sign(σ) · x^a` to each bijective `(N + 1)`-tuple `σ` and `0` to non-bijective tuples. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2"]
def cechMonomialBasisFamily (N : ℕ) (k : ℤ) :
    ({a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k} →
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) k) 0) ×
    ({a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k} →
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) k) N) :=
  (show ∀ (X : Scheme.{0}) (F : X.Modules) (U : Fin (N + 1) → X.Opens) (E₀ Eₙ : Type)
      (φ : (E₀ → (AddCommGrpCat.of ℂ ⟶
            ((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj
              ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).X 0)) ×
           (Eₙ → (AddCommGrpCat.of ℂ ⟶
            ((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj
              ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).X N)))
      (_ : IsLocallyNoetherian X ∧
           (∀ s : Finset (Fin (N + 1)), s.Nonempty → IsAffineOpen (s.inf U)) ∧
           (⨆ i, U i = ⊤) ∧
           F.IsQuasicoherent ∧
           (∀ a, φ.1 a ≫ ((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj
              ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).d 0 1 = 0) ∧
           (∀ a, φ.2 a ≫ ((cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj
              ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).d N (N + 1) = 0)),
      (E₀ → TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) ×
      (Eₙ → TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F N) from
    fun X F U _ _ φ h =>
      haveI : IsLocallyNoetherian X := h.1
      haveI : F.IsQuasicoherent := h.2.2.2.1
      have lift : ∀ {E G : Type} [AddCommGroup G]
          {C : CochainComplex AddCommGrpCat.{0} ℕ}
          (p q : ℕ) (_ : p + 1 = q)
          (_ : C.homology p ⟶ AddCommGrpCat.of G)
          (ψ : E → (AddCommGrpCat.of ℂ ⟶ C.X p))
          (_ : ∀ a : E, ψ a ≫ C.d p q = 0), E → G :=
        fun {_} {G} [AddCommGroup G] {C} p q hpq iso ψ hψ a =>
          (C.liftCycles' (ψ a) q hpq (hψ a) ≫ C.homologyπ p ≫ iso).hom (1 : ℂ)
      (lift 0 1 rfl
        (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U h.2.1 h.2.2.1 F 0).hom
        φ.1 h.2.2.2.2.1,
       lift N (N + 1) rfl
        (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U h.2.1 h.2.2.1 F N).hom
        φ.2 h.2.2.2.2.2))
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) k)
    (fun i => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
    {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}
    {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    (cechMonomialCochains N k)
    (private_decl% (cechMonomialCocycleProps N k))

end HodgeAtoms
