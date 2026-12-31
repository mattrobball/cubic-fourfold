module

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight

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
/-- The base and centre Fourier columns of a finite slice specialize to initial columns
by taking curve class zero and the constant bulk coefficient. -/
theorem IritaniFiniteSliceComparisonColumns.initialColumns
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (A : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (B : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hcols : IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ
      hUnitX hUnitZ frame P A B C) :
    IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P
      (fun i => B i 0 0) (fun j i => C j i 0 0) := by
  obtain ⟨maps, word, hmaps, hword, hc⟩ := (iritaniFiniteSliceComparisonColumns_iff
    X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C).mp hcols
  refine (iritaniInitialSliceColumns_iff X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
    frame P _ _).mpr ⟨maps, word, hmaps, hword, ?_, ?_⟩
  · intro i k
    exact (hc i 0 0 k).2.1.trans (finiteSliceRestrictionCoefficient_zero _ _ _)
  · intro j i k
    exact ((hc i 0 0 k).2.2 j).trans (finiteSliceRestrictionCoefficient_zero _ _ _)

end HodgeAtoms
