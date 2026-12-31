module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The big quantum product and the signed Poincaré pairing in the left-coefficient
coordinates of the chosen rational Betti basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product"]
noncomputable def quantumProduct
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let S := (bulkSeriesRing Y A hA L φ deg hφ hunit).1
    let V := Fin (L + 1) → S
    (V →+ V →+ V) × (V →+ V →+ S) := by
  intro S V
  let bases := quantumPoincareBasis Y φ
  let e := bases.1
  let dual := bases.2.1
  let B := bases.2.2
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit
  let scalar : ℂ →+* S := (bulkSeriesRing Y A hA L φ deg hφ hunit).2.1.1.comp
    (algebraMap ℂ (novikovRing ℂ Y.over N A hA))
  let twist (i : Fin (L + 1)) : S →+ S := by
    -- Expose the direct sum so gradedSign gets its family from signedCoefficientFamily
    -- as packaged by signedSeriesRingData.
    dsimp only [S, bulkSeriesRing, signedSeriesRingData]
    refine @gradedSign ℤ _ ?_ ?_ (fun w => Odd (deg i) ∧ Odd w) _
  let product := signedCoordinateContraction twist fun i j l =>
    ∑ k, c i j k * scalar (e.repr (dual k) l)
  let pairing := signedCoordinateContraction twist fun i j (_ : Unit) =>
    scalar (B (e i) (e j))
  let atUnit : (Unit → S) →+ S :=
    { toFun := fun f => f ()
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (product, (AddMonoidHom.compHom atUnit).comp pairing)

end HodgeAtoms
