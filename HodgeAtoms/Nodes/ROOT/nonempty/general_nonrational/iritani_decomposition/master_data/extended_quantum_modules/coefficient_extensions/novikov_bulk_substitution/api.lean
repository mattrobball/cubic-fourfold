module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings

set_option cleanup.letToHave false

/-- The Novikov coefficient at total degree `w` and signed label `m` (a `z` power
and curve class, even bulk exponents, and selected odd bulk coordinates) of an
element of `actualZBulkSeriesRing`, read through `zBulkSignedNovikovCoefficient`. -/
noncomputable def actualZBulkSignedNovikovCoefficient
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit) : ℂ := by
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n A hA
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom A
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  have hRing : actualZBulkSeriesRing Y A hA L φ deg hφ hunit =
      (zBulkSeriesRing (R := R) pieces τDegree τParity
        series.choose_spec.1 series.choose_spec.2).1.1 := by
    dsimp only [actualZBulkSeriesRing]
  exact zBulkSignedNovikovCoefficient R pieces deg series.choose_spec.1
    series.choose_spec.2 w m (zBulkSignedExponent_admissible deg m) (hRing ▸ x)

/-- The finite set of total degrees in which an element of
`actualZBulkSeriesRing` has a nonzero homogeneous component. -/
noncomputable def actualZBulkSeriesRingWeights
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit) : Finset ℤ := by
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n A hA
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom A
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  have hRing : actualZBulkSeriesRing Y A hA L φ deg hφ hunit =
      (zBulkSeriesRing (R := R) pieces τDegree τParity
        series.choose_spec.1 series.choose_spec.2).1.1 := by
    dsimp only [actualZBulkSeriesRing]
  let y : (zBulkSeriesRing (R := R) pieces τDegree τParity
      series.choose_spec.1 series.choose_spec.2).1.1 := hRing ▸ x
  dsimp only [zBulkSeriesRing, signedSeriesRingData] at y
  exact (fun {β : ℤ → Type} {inst : ∀ i, AddCommMonoid (β i)}
    (y : @DirectSum ℤ β inst) =>
    @DFinsupp.support ℤ β Int.instDecidableEq (fun i => (inst i).toZero)
      (fun _ _ => Classical.propDecidable _) y) y

/-- The integer-graded pieces of the graded Novikov ring used in
`actualZBulkSeriesRing`: the piece in degree `w` consists of the elements whose
Novikov series is supported in actual Novikov degree `w`. -/
noncomputable def actualNovikovPieces
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) :
    ℤ → Submodule ℂ (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA) :=
  fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over
        (TopologicalSpace.dim Y.over.left)) w).comap
      (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA).val.toLinearMap

/-- Unfolding equation for `actualNovikovPieces`. -/
theorem actualNovikovPieces_def
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) :
    actualNovikovPieces Y A hA = fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        (novikov_ring.actualNovikovGrading Y.over
          (TopologicalSpace.dim Y.over.left)) w).comap
        (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA).val.toLinearMap := by
  rfl

/-- The grading on `actualNovikovPieces` used to build `actualZBulkSeriesRing`,
the grading supplied by `finiteSuperPowerSeries`. This is the sole chosen
grading for the actual Novikov pieces; other files use it (with its evenness
and parity laws below) rather than unpacking the existence proof again. -/
@[instance_reducible]
noncomputable def actualNovikovGradedAlgebra
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    GradedAlgebra (actualNovikovPieces Y A hA) := by
  have series : ∃ _ : GradedAlgebra (actualNovikovPieces Y A hA),
      (∀ w : ℤ, Odd w → actualNovikovPieces Y A hA w = ⊥) ∧
        (∀ i, ((2 - (deg i : ℤ) : ℤ) : ZMod 2) = (deg i : ZMod 2)) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  exact series.choose

/-- The evenness law (every odd piece is zero) and the parity law
(`2 - deg i`, modulo 2, is `deg i` modulo 2) for `actualNovikovGradedAlgebra`,
the laws used to build `actualZBulkSeriesRing`. -/
theorem actualNovikovGradedAlgebra_spec
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    (∀ w : ℤ, Odd w → actualNovikovPieces Y A hA w = ⊥) ∧
      (∀ i, ((2 - (deg i : ℤ) : ℤ) : ZMod 2) = (deg i : ZMod 2)) := by
  have series : ∃ _ : GradedAlgebra (actualNovikovPieces Y A hA),
      (∀ w : ℤ, Odd w → actualNovikovPieces Y A hA w = ⊥) ∧
        (∀ i, ((2 - (deg i : ℤ) : ℤ) : ZMod 2) = (deg i : ZMod 2)) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  exact series.choose_spec

/-- `actualZBulkSeriesRing` is the signed z-bulk series ring built from
`actualNovikovPieces` with the grading `actualNovikovGradedAlgebra` and its
evenness and parity laws. -/
theorem actualZBulkSeriesRing_eq_actualNovikovPieces
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    actualZBulkSeriesRing Y A hA L φ deg hφ hunit =
      (letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
       zBulkSeriesRing (R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
         (actualNovikovPieces Y A hA) (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2))
         (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).1
         (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).2).1.1 := by
  rfl

private noncomputable def castScalarRingHom {S T : RingCat} (h : S = T) (f : ℂ →+* T) :
    ℂ →+* S :=
  Eq.rec (motive := fun (U : RingCat) _ => ℂ →+* U) f h.symm

private theorem castScalarRingHom_apply {S T : RingCat} (h : S = T) (f : ℂ →+* T) (q : ℂ) :
    Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) (castScalarRingHom h f q) h = f q := by
  subst h
  rfl

/-- The complex scalar map into `actualZBulkSeriesRing`: a complex number as a
constant Novikov series, included centrally into the signed `z`-bulk series ring. -/
noncomputable def actualZBulkSeriesRingScalar
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    ℂ →+* actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
  letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  let R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
  let zRing := zBulkSeriesRing (R := R)
    (actualNovikovPieces Y A hA) (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2))
    (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).1
    (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).2
  castScalarRingHom (actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit)
    (zRing.1.2.1.1.comp (algebraMap ℂ R))

attribute [local irreducible] actualNovikovGradedAlgebra actualNovikovPieces zBulkSeriesRing
  novikovRing actualZBulkSeriesRing in
/-- Unfolding equation for `actualZBulkSeriesRingScalar` along
`actualZBulkSeriesRing_eq_actualNovikovPieces`. -/
theorem actualZBulkSeriesRingScalar_eq
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
    let R := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
    let zRing := zBulkSeriesRing (R := R)
      (actualNovikovPieces Y A hA) (fun i => 2 - (deg i : ℤ)) (fun i => (deg i : ZMod 2))
      (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).1
      (actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit).2
    ∀ q : ℂ,
      Eq.rec (motive := fun (S : RingCat) _ => (S : Type))
        (actualZBulkSeriesRingScalar Y A hA L φ deg hφ hunit q)
        (actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit) =
        zRing.1.2.1.1 (algebraMap ℂ R q) := by
  intro R zRing q
  exact castScalarRingHom_apply
    (actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit)
    (zRing.1.2.1.1.comp (algebraMap ℂ R)) q

/-- The actual signed Novikov coefficient is the conditional signed series
coefficient of the same element: at a free exponent equal to the signed
exponent of the label, it is the curve coefficient of the signed z-bulk series
coefficient when that exponent is admissible at odd coordinates, and `0`
otherwise. -/
theorem actualZBulkSignedNovikovCoefficient_spec
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit)
    (a : WithBot (Fin (L + 1)) →₀ ℕ) (ha : a = zBulkSignedExponent deg m) :
    let n := TopologicalSpace.dim Y.over.left
    let R := novikovRing ℂ Y.over n A hA
    let g := novikov_ring.actualNovikovGrading Y.over n
    let energy := energyOnEffectiveNumericalClasses Y.over.hom A
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
    let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
    let τParity : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
    have series : ∃ _ : GradedAlgebra pieces,
        (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
        (∀ i, (τDegree i : ZMod 2) = τParity i) := by
      have hp : actualNovikovPieces Y A hA = pieces :=
        actualNovikovPieces_def Y A hA
      rw [← hp]
      exact ⟨actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit,
        actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit⟩
    letI : GradedAlgebra pieces := series.choose
    let hRing : actualZBulkSeriesRing Y A hA L φ deg hφ hunit =
        (zBulkSeriesRing (R := R) pieces τDegree τParity
          series.choose_spec.1 series.choose_spec.2).1.1 := by
      dsimp only [actualZBulkSeriesRing]
    actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w m x =
      if h : ∀ i : WithBot (Fin (L + 1)),
          Option.elim i 0 τParity = 1 → a i ≤ 1 then
        (zBulkSeriesCoefficient (R := R) pieces τDegree τParity
          series.choose_spec.1 series.choose_spec.2 w a h (hRing ▸ x)).1.coeff m.1.2
      else 0 := by
  subst a
  intro n R g energy pieces τDegree τParity series hRing
  rw [actualZBulkSignedNovikovCoefficient.eq_def,
    zBulkSignedNovikovCoefficient_apply,
    dite_eq_left (show ∀ i : WithBot (Fin (L + 1)),
      Option.elim i 0 τParity = 1 → zBulkSignedExponent deg m i ≤ 1 from
      fun i hi => zBulkSignedExponent_admissible deg m i hi)]

end HodgeAtoms
