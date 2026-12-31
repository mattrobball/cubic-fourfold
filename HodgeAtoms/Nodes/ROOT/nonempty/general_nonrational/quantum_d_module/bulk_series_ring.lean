module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series_public.finiteSuperPowerSeries
public import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes (energyOnEffectiveNumericalClasses)

/-- The graded Novikov coefficient super power series ring in the finite bulk coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring"]
noncomputable def bulkSeriesRing
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let R := novikovRing ℂ Y.over N A hA
    Σ S : RingCat, {ι : R →+* S // ∀ r x, ι r * x = x * ι r} × (ℤ → AddSubgroup S) := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let d : Fin (L + 1) → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : Fin (L + 1) → ZMod 2 := fun i => (deg i : ZMod 2)
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over N) w).comap R.val.toLinearMap
  have h : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (d i : ZMod 2) = ε i) := by
    obtain ⟨grading, hEven, hParity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, hEven, hParity⟩
  letI : GradedAlgebra pieces := h.choose
  exact HodgeAtoms.signedSeriesRingData (R := R) pieces d ε h.choose_spec.1 h.choose_spec.2

/-- The carrier of the full signed bulk ring is the direct sum over `w` of its graded
pieces. With `d t = 2 - deg φ t` the degree of the bulk coordinate `τ^t` and `R_w` the
degree-`w` Novikov piece, the piece at `w` is the product over admissible profiles `I`
(`I t ≤ 1` when `deg φ t` is odd) of `R_{w - ∑ t, I t * d t}`; in Lean
`∑ t, I t * d t` is `Finsupp.weight shift I` for `shift t = 2 - (deg t : ℤ) = d t`. -/
theorem bulkSeriesRing_carrier_eq
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over)))) :
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let R := novikovRing ℂ Y.over N A hA
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        (novikov_ring.actualNovikovGrading Y.over N) w).comap R.val.toLinearMap
    let J := Fin (L + 1)
    let shift : J → ℤ := fun t => 2 - (deg t : ℤ)
    let parity : J → ZMod 2 := fun t => (deg t : ZMod 2)
    let Index := {I : J →₀ ℕ // ∀ t, parity t = 1 → I t ≤ 1}
    let fam : ℤ → Type _ := fun w => ∀ I : Index, pieces (w - Finsupp.weight shift I.1)
    ((bulkSeriesRing Y A hA L φ deg hφ hunit).1 : Type) = DirectSum ℤ fam := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
