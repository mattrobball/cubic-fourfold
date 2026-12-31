module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] Scheme.IdealSheafData.blowUp equivariantCurveLattice
attribute [local irreducible] blowupLaurent degreewiseBulkCoordinateCompletion
attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier

/-- Evaluating `coneBulkCoefficient` at a curve class typed in `(blowupTargetCompletion ...).1`
equals evaluating it at the same curve class typed in the equivariant curve monoid. -/
theorem blowupTargetCompletion_coneBulkCoefficient_eq_of_val_eq
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (d : {a : ℕ // 0 < a} → ℕ)
    (c : (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).1)
    (c' : (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1)
    (hc : c.val = c'.val)
    (ν : ({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) ×
      Finset {n : {n : ℕ // 0 < n} // Odd (d n)})
    (y : coneBulkCompletedAlgebra (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2) :
    coneBulkCoefficient (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 c ν y =
    coneBulkCoefficient (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 c' ν y := by
  exact congrArg (fun x => coneBulkCoefficient
    (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2 x ν y) (Subtype.ext hc)

/-- Equal cone-bulk completion packages have equal completed algebras. -/
theorem coneBulkPackage_algebra_eq {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    let laur := blowupLaurent ℂ r
    letI := laur.2.1
    letI := laur.2.2.1
    ∀ (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
        ConeBulkCompletionData ℂ laur.1 laur.2.2.2.1 QW degQ eQ d),
      tc = tc' →
      coneBulkCompletedAlgebra tc.2.2.2 = coneBulkCompletedAlgebra tc'.2.2.2 := by
  intro laur tc tc' H
  subst H
  rfl

end HodgeAtoms.BlowupCoefficientRings
