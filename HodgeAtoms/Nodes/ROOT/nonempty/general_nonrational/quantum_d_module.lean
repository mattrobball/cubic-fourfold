module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.novikov_numerical_character_derivation
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.Topology.Order.WithTop

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (energyOnEffectiveNumericalClasses)

set_option cleanup.letToHave false in
/-- The big quantum product extended in z, Euler vector, grading, three quantum
connection operators, and the Poincaré pairing with z negated in the first input.
A series in the target of a connection operator represents an element of z⁻¹V
by factoring out z⁻¹. In these coordinates the inclusion V → z⁻¹V multiplies by z. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module"]
noncomputable def quantumDModule
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let J := Fin (L + 1)
    let X := TopCat.of (ComplexPoint Y.over)
    let C₂ := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    Σ T : RingCat, let V := J → T
      (V →+ V →+ V) × V × (V → V) × (J → V → V) × (V → V) ×
        (C₂ → V → V) × (V → V → T) :=
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let g := novikov_ring.actualNovikovGrading Y.over N
  let energy := energyOnEffectiveNumericalClasses Y.over.hom A
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let J := Fin (L + 1)
  let d : J → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
  let series := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
  have h : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (d i : ZMod 2) = ε i) := by
    obtain ⟨grading, hEven, hParity, _⟩ := series
    exact ⟨grading, hEven, hParity⟩
  letI : GradedAlgebra pieces := h.choose
  let even := h.choose_spec.1
  let parity := h.choose_spec.2
  let zRing := zBulkSeriesRing (R := R) pieces d ε even parity
  let T := zRing.1.1
  let V := J → T
  let S := (bulkSeriesRing Y A hA L φ deg hφ hunit).1
  let seriesOps := zBulkSeriesOperations (R := R) pieces d ε even parity
  let incl : S → T := by
    dsimp only [S, bulkSeriesRing, signedSeriesRingData]
    exact fun x => seriesOps.1 x
  let z := seriesOps.2.1 ⊥
  let τ (j : J) := seriesOps.2.1 (j : WithBot J)
  let reflect := seriesOps.2.2.1
  let scalar : ℂ →+* T := zRing.1.2.1.1.comp (algebraMap ℂ R)
  let coordinateDerivative := zRing.2.1
  let coefficient := zRing.2.2.1
  let zEuler := zRing.2.2.2
  let base := quantumProduct Y A hA L φ deg hφ hunit
  let b (i : J) : J → S := Pi.single i 1
  let twist (i : J) := seriesOps.2.2.2 (ε i)
  let star : V →+ V →+ V :=
    signedCoordinateContraction twist fun i j k => incl (base.1 (b i) (b j) k)
  let pairing :=
    signedCoordinateContraction twist fun i j (_ : Unit) => incl (base.2 (b i) (b j))
  let X := TopCat.of (ComplexPoint Y.over)
  let C₂ := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
  let e := (quantumPoincareBasis Y φ).1
  let compare₂ : C₂ ≃ₗ[ℂ] Singular.Cohomology ℂ X 2 :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) X))).toLinearEquiv
  let lift₂ (ξ : C₂) : V :=
    fun j => scalar (e.repr (DirectSum.of _ 2 (compare₂ ξ)) j)
  let c₁ := φ.repr (DirectSum.of _ 2 (tangentFirstChernClass Y.over N).2.1)
  let E : V := fun j => scalar (c₁ j : ℂ) + scalar (1 - (deg j : ℂ) / 2) * τ j
  let μ (f : V) : V := fun j => scalar ((deg j : ℂ) / 2 - (N : ℂ) / 2) * f j
  let φz (i : J) : V := Pi.single i 1
  let nablaTau (i : J) (f : V) : V :=
    fun j => z * coordinateDerivative i (f j) + star (φz i) f j
  let nablaZ (f : V) : V :=
    fun j => z * (zEuler 0 (f j) + μ f j) - star E f j
  let nablaQ (ξ : C₂) (f : V) : V := by
    let derivation := novikovNumericalCharacterDerivation Y A hA ξ
    let D := derivation.choose
    have hD (w : ℤ) (a : R) (ha : a ∈ pieces w) : D a ∈ pieces w := by
      change (D a).1 ∈ TauCeti.NovikovSeries.gradeBy ℂ energy g w
      change a.1 ∈ TauCeti.NovikovSeries.gradeBy ℂ energy g w at ha
      apply TauCeti.NovikovSeries.mem_gradeBy_iff.mpr
      intro β hβ
      apply TauCeti.NovikovSeries.mem_gradeBy_iff.mp ha
      apply TauCeti.NovikovSeries.mem_support.mpr
      rw [TauCeti.NovikovSeries.mem_support] at hβ
      intro hzero
      apply hβ
      change (D a).1.coeff β = 0
      rw [derivation.choose_spec a β, hzero, mul_zero]
    exact fun j => z * coefficient D hD (f j) + star (lift₂ ξ) f j
  let P (f g : V) : T := pairing (fun j => reflect (f j)) g ()
  ⟨T, star, E, μ, nablaTau, nablaZ, nablaQ, P⟩

end HodgeAtoms
