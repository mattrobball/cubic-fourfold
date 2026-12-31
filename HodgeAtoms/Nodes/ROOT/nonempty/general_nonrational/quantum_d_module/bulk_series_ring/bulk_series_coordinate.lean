module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- The coordinate `τ^i` of the bulk series ring: the element of degree `2 - deg φ_i` whose
coefficient at the monomial `τ^i` is `1` and whose other coefficients are `0`. -/
@[blueprint "bulk_series_coordinate"]
noncomputable def bulkSeriesCoordinate
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i : Fin (L + 1)) : (bulkSeriesRing Y A hA L φ deg hφ hunit).1 := by
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let R := novikovRing ℂ Y.over N A hA
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (actualNovikovGrading Y.over N) w).comap R.val.toLinearMap
  let shift : Fin (L + 1) → ℤ := fun t => 2 - (deg t : ℤ)
  let parity : Fin (L + 1) → ZMod 2 := fun t => deg t
  let Index := {K : Fin (L + 1) →₀ ℕ // ∀ t, parity t = 1 → K t ≤ 1}
  let family : ℤ → Type := fun w => ∀ K : Index, pieces (w - Finsupp.weight shift K.1)
  have hone : ∀ K : Index, K.1 = Finsupp.single i 1 →
      (1 : R) ∈ pieces (shift i - Finsupp.weight shift K.1) := by
    intro K hK
    have hzero : shift i - Finsupp.weight shift K.1 = 0 := by
      rw [hK, Finsupp.weight_single]
      simp
    rw [hzero]
    exact (SetLike.GradedOne.one_mem :
      (1 : TauCeti.NovikovSeries ℂ (effectiveNumericalCurveClasses Y.over.hom)
        (energyOnEffectiveNumericalClasses Y.over.hom A)) ∈
        TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
          (actualNovikovGrading Y.over N) 0)
  let v : family (shift i) := fun K =>
    if hK : K.1 = Finsupp.single i 1 then ⟨1, hone K hK⟩ else 0
  change DirectSum ℤ family
  exact DirectSum.of family (shift i) v

end HodgeAtoms
