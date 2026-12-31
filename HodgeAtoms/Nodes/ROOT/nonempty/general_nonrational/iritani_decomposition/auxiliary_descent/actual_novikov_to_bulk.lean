module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The scalar homomorphism into the signed bulk series ring, in bulk and z degree zero. -/
@[blueprint "iritani_actual_novikov_to_bulk"]
noncomputable def actualNovikovToBulk
    (Y : SmoothProjectiveComplexVariety)
    (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hE : IsAmple Y.scheme E)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    : let R : RingCat := RingCat.of (novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) E hE)
      let C : RingCat := actualZBulkSeriesRing Y E hE L φ e hφ hunit
      R ⟶ C := by
  let n := TopologicalSpace.dim Y.over.left
  let R := novikovRing ℂ Y.over n E hE
  let g := novikov_ring.actualNovikovGrading Y.over n
  let energy := energyOnEffectiveNumericalClasses Y.over.hom E
  let pieces : ℤ → Submodule ℂ R := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let τDegree : Fin (L + 1) → ℤ := fun i => 2 - (e i : ℤ)
  let τParity : Fin (L + 1) → ZMod 2 := fun i => (e i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (τDegree i : ZMod 2) = τParity i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y E hE L φ e hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  let data := (zBulkSeriesRing (R := R) pieces τDegree τParity
    series.choose_spec.1 series.choose_spec.2).1
  change RingCat.of R ⟶ data.1
  exact @RingCat.ofHom R (↑data.1) inferInstance data.1.ring data.2.1.1

end HodgeAtoms
