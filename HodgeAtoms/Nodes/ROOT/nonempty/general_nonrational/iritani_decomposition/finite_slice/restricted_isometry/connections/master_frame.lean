module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.specialization_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_structure

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

set_option backward.defeqAttrib.useBackward true in
/-- The completed ring of the master carries a homogeneous structure, a topology and derivations for its
standard generators. -/
theorem finiteSlice_master_frame
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (dd : {a : ℕ // 0 < a} → ℕ)
    (D : AddSubmonoid ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)))
    (degD : D →+ ℤ) (wtD : D →+ ℝ)
    (data : @ConeBulkCompletionData ℂ _ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 D _ degD wtD dd)
    (hdata : blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dd =
      ⟨D, degD, wtD, data⟩) :
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let R := coneBulkCompletedAlgebra data
    let G := laurentConeBulkGenerators du laur D degD wtD dd data
    ∃ (gr : ℤ × ZMod 2 → Submodule ℂ R) (_ : GradedRing gr) (_ : SupercommutativeAlgebra R gr)
      (U : ZMod 2 → Submodule ℂ R) (_ : GradedAlgebra U) (F : ℕ → Ideal R)
      (topR : TopologicalSpace R)
      (_ : LaurentConeBulkOperators R D dd G.1 G.2.1 G.2.2.1 G.2.2.2),
      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr U F ∧
      LaurentConeBulkCoordinatesOn du laur D degD wtD dd data R topR G.1 G.2.1 G.2.2.1 G.2.2.2 := by
  intro du laur
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0
    split_ifs <;> decide
  obtain ⟨hnD, -, hDdata⟩ :=
    finiteSlice_specialization_canonicalData X I r hr codimension g ω dd D degD wtD data hdata
  have hl := BlowupCoefficientRings.blowupLaurent_eq_laurentGradedCompletion ℂ (r : ℤ) (by decide) hdu
  exact finiteSlice_master_structure du hdu laur hl D degD wtD hnD dd data hDdata

end HodgeAtoms
