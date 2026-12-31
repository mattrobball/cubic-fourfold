module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.graded_pairing_tensor_support
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite HodgeAtoms.Stack
open scoped DirectSum CategoryTheory TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- From pairing vanishing to degree raising for the restricted product. Step of
`correlator_degree_shift`. -/
@[blueprint "correlator_degree_shift_span_of_pairing"]
theorem correlatorDegreeShift_span_of_pairing
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 Y.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (_hc1deg : ∀ i : Fin (s + 1), m < i.val → deg i = 4)
    (hstable : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over)) (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
        (_x : ComplexPoint S),
      Nonempty (GenusZeroStableMap Y.over n β S) →
      (tangentFirstChernClass Y.over 2).2.2 β ≤ 0)
    (d : ℕ) (kα : ℕ) (hkα : kα = 1 ∨ kα = 2)
    (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (2 * kα))
    (hpair : ∀ (γd : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d)
        (t : ℕ) (ht : t < d + 2)
        (τ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (4 - t)),
        let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
        let αT : V := DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
          (2 * kα) α
        let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          (↥(effectiveNumericalCurveClasses Y.structureMap))
          (energyOnEffectiveNumericalClasses Y.structureMap A)
        let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        let γT : V := DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γd
        let τT : V := DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (4 - t) τ
        letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
        ((canonicalPoincarePairing Y).1.baseChange R)
          ((TensorProduct.comm ℂ R V).symm (star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
          ((1 : R) ⊗ₜ[ℂ] τT) = 0) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let αT : V := DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
      (2 * kα) α
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    ∀ (z : V ⊗[ℂ] R),
        z ∈ Submodule.span R
          { x : V ⊗[ℂ] R | ∃ (γp : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d)
              (w : R),
            x = (DirectSum.lof ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp)
              ⊗ₜ[ℂ] w } →
        star (αT ⊗ₜ[ℂ] (1 : R)) z ∈
          Submodule.span R
            { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
              (∀ (t : ℕ) (_ : t < d + 2),
                DirectSum.component ℂ ℕ
                  (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) t ξ = 0) ∧
              x = ξ ⊗ₜ[ℂ] w } := by
  classical
  intro V αT R star
  letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
  intro z hz
  let T : Submodule R (V ⊗[ℂ] R) := Submodule.span R
    {x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
      (∀ (t : ℕ), t < d + 2 →
        DirectSum.component ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) t ξ = 0) ∧
      x = ξ ⊗ₜ[ℂ] w}
  let f : (V ⊗[ℂ] R) →ₗ[R] (V ⊗[ℂ] R) := star (αT ⊗ₜ[ℂ] (1 : R))
  have hgen : ∀ (γp : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d),
      f ((DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp) ⊗ₜ[ℂ] (1 : R)) ∈ T := by
    intro γp
    exact gradedPairingTensorSupport Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      d kα hkα α hpair γp
  refine Submodule.span_induction (p := fun y _ => f y ∈ T) ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases hy with ⟨γp, w, rfl⟩
    have hsmul :
        (DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp) ⊗ₜ[ℂ] w =
          w • ((DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp) ⊗ₜ[ℂ] (1 : R)) := by
      apply (TensorProduct.comm ℂ R V).symm.injective
      change w ⊗ₜ[ℂ] DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp =
        w • ((1 : R) ⊗ₜ[ℂ] DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp)
      simp [TensorProduct.smul_tmul']
    rw [hsmul, map_smul]
    exact T.smul_mem w (hgen γp)
  · simpa using T.zero_mem
  · intro y₁ y₂ hy₁ hy₂ h₁ h₂
    simpa using T.add_mem h₁ h₂
  · intro a y hy h
    simpa using T.smul_mem a h

end HodgeAtoms
