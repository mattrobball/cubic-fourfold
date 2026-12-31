module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections


local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- Read the chamber weight at the exponent used in a ramified blowup column. -/
theorem ramifiedChamber_weight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    : let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let s : ℤ := ramification_index.ramificationIndex (r : ℤ) (by exact_mod_cast hr)
      ∀ (d : lat.2.1.1) (k : ℤ), s ∣ k →
        lat.1.2.2.2 (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s]) =
          lat.1.2.2.2 d.val + k * (if Even (r : ℤ) then -2 else -1) := by
  intro lat s d k hk
  let l : N₁[X.over] × (Fin 3 → ℤ) :=
    (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
  have h2 : d.val.2 2 = 0 :=
    equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g d.property
  have he : (l.1, ![l.2 0, l.2 1 + l.2 2, (0 : ℤ)]) = d.val := by
    refine Prod.ext rfl ?_
    funext j
    fin_cases j
    · rfl
    · exact sub_add_cancel _ _
    · exact h2.symm
  have hw := weight_blowupSubstitution X I r hr codimension g l
  change lat.1.2.2.2 (l.1, ![l.2 0, l.2 1 + l.2 2, 0]) +
    s * (k / s) * (if Even (r : ℤ) then -2 else -1) = lat.1.2.2.2 l at hw
  rw [he, Int.mul_ediv_cancel_of_dvd hk] at hw
  exact hw.symm

end HodgeAtoms
