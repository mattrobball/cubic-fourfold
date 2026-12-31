module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom_injective
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The product pair satisfies (★) when the blowup has property `P`. Let `Yt` have the Euler
triple-root property `P`, fix data as in `P` for `Yt` with characteristic polynomials
`f, g` over `Ĉ_Yt`, let `R` be a commutative ring with an injective map into `Ĉ_Yt` through
which `f, g` factor (lifts `f', g'`), and let `ψ : R → S` be any ring map. If monic `F, G`
over `S` equal `ψ(f')`, `ψ(g')` (in the application: the product pair of the base and center
factors, by Euler similarity), then `(F, G)` satisfies condition (★). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_descent.product_pair_multiplicity.v1"]
theorem productPairMultiplicity
    (Yt : SmoothProjectiveComplexVariety) (hYt : TripleRootProperty Yt)
    (AY : TauCeti.AlgebraicGeometry.InvertibleSheaf Yt.scheme)
    (hAY : IsAmple Yt.scheme AY) (sY mY : ℕ) (hmsY : mY ≤ sY)
    (φY : Module.Basis (Fin (sY + 1)) ℂ (hodgeClassSpaces Yt).1.1)
    (degY : Fin (sY + 1) → ℕ)
    (hφY : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Yt p)),
      degY j = 2 * p ∧
        (φY j).val = DirectSum.of _ (2 * p) ((complexCoefficients Yt.analyticPoint (2 * p)).1.1 a))
    (hunitY : (φY 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Yt.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Yt.analyticPoint))))
    (hdeg2Y : ∀ i : Fin (sY + 1), 1 ≤ i.val → i.val ≤ mY → degY i = 2)
    (hdegY : ∀ i : Fin (sY + 1), mY < i.val → ∃ k : ℕ, 2 ≤ k ∧ degY i = 2 * k)
    (LY : ℕ)
    (eY : Module.Basis (Fin (LY + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n))
    (S : Type*) [CommRing S] :
    haveI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n) :=
      Module.Finite.of_basis eY
    let CY := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (sY + 1) // mY < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Yt.structureMap))
        (energyOnEffectiveNumericalClasses Yt.structureMap AY)
    let fY : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n))
        (transportedHodgeSpaces Yt).1 (scalarFirstEulerOperator Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY).1
    let gY : CY[X] := baseChangeCharpoly (K := ℂ) (R := CY)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n))
        (transportedHodgeSpaces Yt).2 (scalarFirstEulerOperator Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY)
        (scalarFirstEulerOperator_invariant Yt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY).2
    ∀ (R : Type) [CommRing R] (ι : R →+* CY), Function.Injective ι →
      ∀ (fY' gY' : R[X]), fY'.map ι = fY → gY'.map ι = gY →
      ∀ (ψ : R →+* S) (F G : S[X]) (hF : F.Monic) (hG : G.Monic),
        fY'.map ψ = F → gY'.map ψ = G → StarCondition F G hF hG := by
  intro CY fY gY R _ ι hι fY' gY' hfY hgY ψ F G hF hG hF' hG'
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Yt.over)) n) :=
    Module.Finite.of_basis eY
  have sT := hYt AY hAY sY mY hmsY φY degY hφY hunitY hdeg2Y hdegY LY eY
  have hfYm : fY'.Monic := Polynomial.monic_of_injective (f := ι) hι
    (by rw [hfY]; exact baseChangeCharpoly_monic _ _ _)
  have hgYm : gY'.Monic := Polynomial.monic_of_injective (f := ι) hι
    (by rw [hgY]; exact baseChangeCharpoly_monic _ _ _)
  have sY' : StarCondition fY' gY' hfYm hgYm := by
    unfold StarCondition
    refine star_dvd_of_map_of_injective (R' := CY) ι hι hfYm hgYm ?_ ?_ ?_
    · rw [hfY, hgY]
      exact sT.1
    · rw [hfY, hgY]
      exact sT.2.1
    · rw [hfY, hgY]
      exact sT.2.2
  have h := (StarCondition.coefficient_hom ψ hfYm hgYm).2.2 sY'
  unfold StarCondition at h ⊢
  rw [← hF', ← hG']
  exact h

end HodgeAtoms
