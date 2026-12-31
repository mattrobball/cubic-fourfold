module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_novikov
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part_public.cubicEulerConclusion
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Polynomial
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Let `Y` be a smooth projective complex variety whose primitive space `V_Y` is one
dimensional, with the data of `cubicEulerConclusion` for a basis `φ` of `A_Y` in degrees
`deg j = 2 * j`. If `2 a + b ≠ 0`, for `a = (1/3) ⟨φ 1, φ 2, φ 4⟩_{0,3,ℓ}` and
`b = (1/3) ⟨φ 1, φ 3, φ 3⟩_{0,3,ℓ}`, then `Y` does not have the Euler triple-root property. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.star_contradiction"]
theorem not_tripleRootProperty_of_eulerConclusion
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (φ : Module.Basis (Fin 5) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin 5 → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin 5, 1 ≤ i.val → i.val ≤ 1 → deg i = 2)
    (hdeg : ∀ i : Fin 5, 1 < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (hms : (1:ℕ) ≤ 4)
    (L : ℕ)
    (ee : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (z : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y.scheme)
    (hz : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses Y.structureMap)
    (hc : cubicEulerConclusion Y A hA φ deg hφ hunit hdeg2 hdeg hms L ee z hz)
    (hdegpow : ∀ j : Fin 5, deg j = 2 * j.val)
    (hprim : Module.finrank ℂ (hodgeClassSpaces Y).1.2 = 1)
    (hne :
      let T : TopCat := TopCat.of (ComplexPoint Y.over)
      let HC' : ℕ → Type := fun r =>
        ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
      let toPlain : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ]
          ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
        DirectSum.congrLinearEquiv fun r =>
          (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv
      let ℓ : ↥(effectiveNumericalCurveClasses Y.structureMap) := ⟨QuotientAddGroup.mk z, hz⟩
      let input : Fin 5 → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
        fun j => toPlain (φ j : ⨁ r : ℕ, HC' r)
      2 * ((1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 2, input 4]) +
        (1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 3, input 3] ≠ 0) :
    ¬ TripleRootProperty Y := by
  intro hT
  have star := hT A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee
  obtain ⟨q, hq, ⟨N, hNm, hNc⟩, hprimM⟩ := hc hdegpow
  have hfinite : Module.Finite ℂ (hodgeClassSpaces Y).1.2 :=
    Module.finite_of_finrank_pos (by omega)
  let bP : Module.Basis (Fin 1) ℂ (hodgeClassSpaces Y).1.2 :=
    Module.finBasisOfFinrankEq ℂ _ hprim
  obtain ⟨N', hN'm, hN'c⟩ := hprimM (Fin 1) bP
  have hfd : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis ee
  let toX := complexPointULiftToBetti Y.over
  let bT : Module.Basis (Fin 5) ℂ (transportedHodgeSpaces Y).1 :=
    φ.map (toX.submoduleMap (hodgeClassSpaces Y).1.1)
  let bT' : Module.Basis (Fin 1) ℂ (transportedHodgeSpaces Y).2 :=
    bP.map (toX.submoduleMap (hodgeClassSpaces Y).1.2)
  have hκ : ∀ x, scalarFirstEulerOperator Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee
      ((1 : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin 5 // 1 < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A)) ⊗ₜ[ℂ] x) =
      TensorProduct.comm ℂ _ _
        (restrictedQuantumEulerOperator Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee
          (x ⊗ₜ[ℂ] 1)) := fun x => rfl
  have hf := baseChangeCharpoly_eq_matrix_charpoly (transportedHodgeSpaces Y).1
    (scalarFirstEulerOperator Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee)
    (scalarFirstEulerOperator_invariant Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee).1 bT N
    (by
      intro j
      have hb : ∀ l, ((bT l : (transportedHodgeSpaces Y).1) :
          ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) =
          toX (φ l : _) := fun l =>
          congrArg Subtype.val (φ.map_apply (toX.submoduleMap (hodgeClassSpaces Y).1.1) l)
      simp only [hb]
      rw [hκ, hNm j, map_sum]
      simp [toX])
  have hg := baseChangeCharpoly_eq_matrix_charpoly (transportedHodgeSpaces Y).2
    (scalarFirstEulerOperator Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee)
    (scalarFirstEulerOperator_invariant Y A hA 4 1 hms φ deg hφ hunit hdeg2 hdeg L ee).2 bT' N'
    (by
      intro j
      have hb : ∀ l, ((bT' l : (transportedHodgeSpaces Y).2) :
          ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) =
          toX (bP l : _) := fun l =>
          congrArg Subtype.val (bP.map_apply (toX.submoduleMap (hodgeClassSpaces Y).1.2) l)
      simp only [hb]
      rw [hκ, hN'm j, map_sum]
      simp [toX])
  have h3 : N'.charpoly ∣ (derivative (derivative N.charpoly)) ^ N'.charpoly.natDegree := by
    rw [← hf, ← hg]
    exact star.2.2
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HC' : ℕ → Type := fun r =>
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
  let toPlain : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ]
      ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    DirectSum.congrLinearEquiv fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv
  let ℓ : ↥(effectiveNumericalCurveClasses Y.structureMap) := ⟨QuotientAddGroup.mk z, hz⟩
  let input : Fin 5 → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
    fun j => toPlain (φ j : ⨁ r : ℕ, HC' r)
  let a : ℂ := (1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 2, input 4]
  let b : ℂ := (1 / 3 : ℂ) * numericalPrimaryCorrelator Y 3 ℓ ![input 1, input 3, input 3]
  have hne' : 2 * a + b ≠ 0 := hne
  have hq1 : q.coeff ℓ 0 = 1 := (hq ℓ 0).trans (if_pos ⟨rfl, rfl⟩)
  exact hne' (zero_bulk_novikov _ ℓ q hq1 a b N N' hNc hN'c h3)

end HodgeAtoms
