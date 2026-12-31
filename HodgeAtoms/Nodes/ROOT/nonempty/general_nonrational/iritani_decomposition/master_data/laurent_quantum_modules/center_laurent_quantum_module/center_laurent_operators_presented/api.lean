module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

section

variable (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)


attribute [local irreducible] blowupCoefficientRings in
attribute [local irreducible] Scheme.IdealSheafData.blowUp in
include hN hAZ hφ hunit hj hd in
set_option cleanup.letToHave false in
/-- The common coefficient algebra has a presented topology and coordinates with coefficient
operators. -/
theorem centerLaurentOperators_exists :
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ lat.2.1.2.1, x ≠ 0 → 0 < φX x)
      (φXt : (NX × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ lat.2.1.2.2, x ≠ 0 → 0 < φXt x),
    let A : AlgCat.{0} ℂ := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1
    ∃ x : Σ (τ : TopologicalSpace A) (z a : A) (Q : lat.2.1.1 → A)
        (b : {k : ℕ // 0 < k} → A),
        @LaurentConeBulkOperators A _ _ τ lat.2.1.1 _ d z a Q b,
      CenterLaurentOperatorsPresented X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
        d j hj hd φX hφX φXt hφXt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 := by
  intro NX lat φX hφX φXt hφXt A
  have hF := (centerCoefficientExtension X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ
    hunit d j hj hd φX hφX φXt hφXt).choose_spec
  obtain ⟨π, laur, wt, hwt, hl, hweight, hp, hn, hS⟩ := hF
  have hT := hS
  obtain ⟨hT, -⟩ := hT
  let degC := lat.1.2.2.2.comp lat.2.1.1.subtype
  let tgt := @coneBulkGradedCompletion ℂ inferInstance
    laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 laur.2.2.2.2.2.1
    laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1 lat.2.1.1 inferInstance degC wt hwt d
  have hq := tgt.algebra_eq.symm.trans hT
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split_ifs <;> decide
  obtain ⟨τ, z, a, Q, b, hc, ⟨ops⟩⟩ :=
    laurentConeBulkOperators_nonempty _ hdegA laur hl
      lat.2.1.1 degC wt hwt d tgt rfl A hq
  exact ⟨⟨τ, z, a, Q, b, ops⟩, π, laur, wt, hwt, hl, hweight, hp, hn, hS, hc⟩

end

end HodgeAtoms
