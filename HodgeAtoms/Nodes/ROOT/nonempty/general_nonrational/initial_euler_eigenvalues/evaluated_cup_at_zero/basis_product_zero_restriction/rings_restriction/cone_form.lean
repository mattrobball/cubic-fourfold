module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.lattice_restriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- The vanishing of the restriction to `Q = b = 0`, with the base cone, its degree, its weight and
the proofs about the grading of `ℂ[z]` as variables, so that it applies however these are written. -/
theorem restrict_blowupCoefficientRings_embedX_of_eq
    (X : Over S[ℂ]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ)
    (CX : AddSubmonoid ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)))
    (hCX : CX = (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.1)
    (δ : CX →+ ℤ) (hδ : δ = (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).1.2.2.2.comp CX.subtype)
    (wt : CX →+ ℝ) (hwt : wt = φX.comp CX.subtype) (hn : ∀ c : CX, 0 ≤ wt c)
    (hI : DirectSum.IsInternal (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
    (hone : (1 : Polynomial ℂ) ∈ AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2) 0)
    (hmul : ∀ (u v : ℤ) (p : AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2) u)
      (q : AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2) v),
      (p : Polynomial ℂ) * q ∈ AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2) (u + v))
    (src : ConeBulkCompletionData ℂ (Polynomial ℂ) (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
      CX δ wt d)
    (hsrc : src = coneBulkGradedCompletion ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) hI hone hmul CX δ wt hn d)
    (y : (blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω φX hφX φXt hφXt d).2.1)
    (h : (blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω φX hφX φXt hφXt d).2.1 =
      degreewiseBulkCoordinateCompletion src.quotData)
    (hy : ∀ (w : ℤ) (n : ℕ), ∃ z,
      (∀ c : CX, (blowupSubstitutionCoordinates _ (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.2.2.1).1
          c.1 = 0 → coneTensorCoefficient (S := Polynomial ℂ) d c (0, ∅) z = 0) ∧
      (src.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent src.quotData ((eqToIso h).toAlgEquiv y) w) =
        (src.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent src.quotData
            (degreewiseCompletionCanonicalMap src.quotData z) w)) :
    coneBulkZeroRestriction
      (blowupTargetCompletion (K := ℂ) ℂ X I r hr hcodim model g ω d).2.2.2
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X I r hr hcodim model g ω
          φX hφX φXt hφXt d)).toAlgEquiv
        ((blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω
          φX hφX φXt hφXt d).2.2.2.2.2.2.1.1.hom y)) = 0 := by
  subst hsrc hwt hδ hCX
  have h1 := restrict_blowupCoefficientRings_embedX X I r hr hcodim model g ω φX hφX φXt hφXt d hn y
    h hy
  with_reducible exact h1

end HodgeAtoms
