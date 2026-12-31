module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity.star_of_product_star
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Descent of property `P` from a product pair. Suppose that for every choice of data as in
`P` for `Y`, with characteristic polynomials `f, g` over `Ĉ_Y`, there are: a ring `R` with an
injective map into `Ĉ_Y` through which `f, g` factor (lifts `f', g'`), a `ℚ`-algebra domain
`S`, an injective ring map `ψ : R → S`, and monic `h_0, …, h_{n-1}, k` over `S` with every
resultant `Res(ψ(g'), h_j)` nonzero, such that `(ψ(f') ∏ h_j, ψ(g') k)` satisfies condition
(★). Then `Y` has property `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity"]
theorem baseFactorMultiplicity
    (Y : SmoothProjectiveComplexVariety)
    (hY : ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s) (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1) (deg : Fin (s + 1) → ℕ) (hφ : ∀ j, ∃ (p : ℕ) (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)), deg j = 2 * p ∧ (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a)) (hunit : (φ 0).val = DirectSum.of _ 0 (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))) (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2) (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k) (L : ℕ) (e : Module.Basis (Fin (L + 1)) ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)),
      haveI : FiniteDimensional ℂ
          (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
        Module.Finite.of_basis e
      let CY := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)
      let f : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).1 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).1
      let g : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).2 (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2
      ∃ (R : Type) (_ : CommRing R) (ι : R →+* CY) (_ : Function.Injective ι)
        (f' g' : R[X]) (_ : f'.map ι = f) (_ : g'.map ι = g)
        (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra ℚ S)
        (ψ : R →+* S) (_ : Function.Injective ψ)
        (n : ℕ) (h : Fin n → S[X]) (_ : ∀ j, (h j).Monic) (k : S[X]) (_ : k.Monic)
        (_ : ∀ j, Polynomial.resultant (g'.map ψ) (h j) ≠ 0)
        (hF : (f'.map ψ * ∏ j, h j).Monic) (hG : (g'.map ψ * k).Monic),
        StarCondition (f'.map ψ * ∏ j, h j) (g'.map ψ * k) hF hG) :
    TripleRootProperty Y := by
  intro A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis e
  obtain ⟨R, _, ι, hι, f', g', hf', hg', S, _, _, _, ψ, hψ, n, h, hh, k, hk, hres, hF, hG, hst⟩ :=
    hY A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  have hfm : f'.Monic := Polynomial.monic_of_injective (f := ι) hι
    (by rw [hf']; exact baseChangeCharpoly_monic _ _ _)
  have hgm : g'.Monic := Polynomial.monic_of_injective (f := ι) hι
    (by rw [hg']; exact baseChangeCharpoly_monic _ _ _)
  have s' := star_of_product_star ψ hψ hfm hgm h hh k hk hres hst
  have s'' := (StarCondition.coefficient_hom
    (R' := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)) ι hfm hgm).2.2 s'
  unfold StarCondition at s'' ⊢
  rw [hf', hg'] at s''
  exact s''

end HodgeAtoms
