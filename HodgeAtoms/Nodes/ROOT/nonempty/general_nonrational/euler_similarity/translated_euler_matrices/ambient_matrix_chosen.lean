module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-!
Sealed packaging of translatedEulerMatricesAmbientMatrix so callers can name the
matrix without obtain on its let-heavy existential (heartbeat wall in the parent).
-/

/-- Sealed choice of the ambient Betti-basis Euler matrix. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen"]
noncomputable def translatedEulerAmbientMatrixChosen
    (Y : SmoothProjectiveComplexVariety)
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
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a) :=
  Classical.choose
    (translatedEulerMatricesAmbientMatrix Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ)

/-- Scalar-extension property of the sealed ambient matrix. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen_isScalarExtension"]
theorem translatedEulerAmbientMatrixChosen_isScalarExtension
    (Y : SmoothProjectiveComplexVariety)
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
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a) :
    let e := (quantumPoincareBasis Y φQ).1
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    IsScalarExtensionMatrix (k := ℂ) κ (fun j => e j)
      (fun l j => ((translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
        L φQ eQ hQ) l j).val) :=
  (Classical.choose_spec
    (translatedEulerMatricesAmbientMatrix Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ)).1

/-- Flipped expansion property of the sealed ambient matrix. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix_chosen_flip"]
theorem translatedEulerAmbientMatrixChosen_flip
    (Y : SmoothProjectiveComplexVariety)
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
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a) :
    let e := (quantumPoincareBasis Y φQ).1
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let M := translatedEulerAmbientMatrixChosen Y A hA s m hms φ deg hφ hunit hdeg2 hdeg
      L φQ eQ hQ
    ∀ j, TensorProduct.comm ℂ _ _
        (κ (e j ⊗ₜ[ℂ] (1 : TauCeti.NovikovSeries
          (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
          ↥(effectiveNumericalCurveClasses Y.structureMap)
          (energyOnEffectiveNumericalClasses Y.structureMap A)))) =
      ∑ l, (M l j).val ⊗ₜ[ℂ] e l :=
  (Classical.choose_spec
    (translatedEulerMatricesAmbientMatrix Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L φQ eQ hQ)).2

end HodgeAtoms
