module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.lattice_restriction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.lattice_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.coefficient_value.api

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
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- The restriction to `Q = b = 0` of the image in `A(b)` of an element of the base coefficient
ring vanishes if at every level the element is represented by cone tensors with no coefficient at a
curve class killed by the substitution `S = y a^s`. -/
theorem restrict_blowupCoefficientRings_embedX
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
    (hwt : ∀ c : (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.1,
      0 ≤ (φX.comp (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.1.subtype) c)
    (y : (blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω φX hφX φXt hφXt d).2.1) :
    let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
    let degL := lat.1.2.2.2
    let CX := lat.2.1.2.1
    let GPoly : ℤ → Submodule ℂ (Polynomial ℂ) :=
      AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)
    let src := coneBulkGradedCompletion ℂ (Polynomial ℂ) GPoly
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      CX (degL.comp CX.subtype) (φX.comp CX.subtype) hwt d
    ∀ (h : (blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω φX hφX φXt hφXt d).2.1 =
        degreewiseBulkCoordinateCompletion src.quotData),
      (∀ (w : ℤ) (n : ℕ), ∃ z,
        (∀ c : CX, (blowupSubstitutionCoordinates _ lat.2.2.2.1).1 c.1 = 0 →
          coneTensorCoefficient (S := Polynomial ℂ) d c (0, ∅) z = 0) ∧
        (src.quotData.quotientTower w).limπ n
            (degreewiseCompletionComponent src.quotData ((eqToIso h).toAlgEquiv y) w) =
          (src.quotData.quotientTower w).limπ n
            (degreewiseCompletionComponent src.quotData
              (degreewiseCompletionCanonicalMap src.quotData z) w)) →
      coneBulkZeroRestriction
        (blowupTargetCompletion (K := ℂ) ℂ X I r hr hcodim model g ω d).2.2.2
        ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X I r hr hcodim model g ω
            φX hφX φXt hφXt d)).toAlgEquiv
          ((blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω
            φX hφX φXt hφXt d).2.2.2.2.2.2.1.1.hom y)) = 0 := by
  intro lat degL CX GPoly src h hy
  obtain ⟨QW, hQW, hfib, hs, hdegA, hcompat, hg1, hg2, eQW, hpos, hnn, hfin, hX, hXt, hCX,
    ⟨p, a, b, c₀, hp, hE⟩, hT⟩ := blowupCoefficientRings_package X I r hr hcodim model g ω φX hφX φXt
      hφXt d
  obtain ⟨tgt, L, RXt, f, g', htgt, hv, hk⟩ := blowupLatticePackage_exists _ ℂ QW hQW hfib degL r hr
    lat.2.2.2.1 hs _ hdegA hcompat hg1 hg2 eQW hpos hnn hfin d φX hX φXt hXt CX hCX hwt
    (blowupLaurent ℂ (r : ℤ)) (blowupLaurent_eq_laurentGradedCompletion (r : ℤ) hdegA) src rfl
  rw [← htgt] at hT
  have hp' := hp.trans hv
  clear hp hv
  have h1 := coneBulkZeroRestriction_of_package src QW _ eQW tgt f
    (fun x => ∀ (w : ℤ) (n : ℕ), ∃ z,
        (∀ c : CX, (blowupSubstitutionCoordinates _ lat.2.2.2.1).1 c.1 = 0 →
          coneTensorCoefficient (S := Polynomial ℂ) d c (0, ∅) z = 0) ∧
        (src.quotData.quotientTower w).limπ n (degreewiseCompletionComponent src.quotData x w) =
          (src.quotData.quotientTower w).limπ n
            (degreewiseCompletionComponent src.quotData
              (degreewiseCompletionCanonicalMap src.quotData z) w))
    hk a b c₀ L RXt g' _ p hp' hE _ hT
  have h2 := h1 (blowupTargetCompletion_eq (K := ℂ) ℂ X I r hr hcodim model g ω
    φX hφX φXt hφXt d) y h hy
  with_reducible exact h2

end HodgeAtoms
