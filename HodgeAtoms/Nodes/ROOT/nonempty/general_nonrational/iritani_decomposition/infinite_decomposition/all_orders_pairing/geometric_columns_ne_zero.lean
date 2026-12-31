module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The geometric columns are nonzero: neither the classes of the finite slice on the base block
nor those on the center block vanish, and each is nonzero in its own degree. -/
theorem geometric_columns_ne_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I]))) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    ∀ (columnDegree : (Σ d, ιX d) ⊕ (Fin (r - 1) × Σ d, ιZ d) → ℕ)
      (column : (Σ d, ιX d) ⊕ (Fin (r - 1) × Σ d, ιZ d) → H),
      (∀ i, columnDegree (.inl i) = i.1) →
      (∀ l i, columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
      (∀ i, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ l i, column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
      ∀ j, column j ≠ 0 ∧ (column j) (columnDegree j) ≠ 0 := by
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro F H c columnDegree column hcX hcZ hX hZ
  classical
  obtain ⟨eZ, heZX, heZC, hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
  have hcolumn : ∀ j, DirectSum.of (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) F k))
      (columnDegree j) ((column j) (columnDegree j)) = column j := by
    rintro (i | ⟨l, i⟩)
    · rw [hcX, hX, DirectSum.of_eq_same]
    · rw [hcZ, hZ, DirectSum.of_eq_same]
  have hne : ∀ j, column j ≠ 0 := by
    rintro (i | ⟨l, i⟩)
    · rw [hX]
      intro h0
      have e := (hAmb i).1
      erw [h0] at e
      rw [map_zero] at e
      exact (bX i.1).ne_zero i.2 (DirectSum.of_injective
        (β := fun k => ↥(Hℂ (TopCat.of (ComplexPoint X.over)) k)) i.1 (e.symm.trans (map_zero
          (DirectSum.of (fun k => ↥(Hℂ (TopCat.of (ComplexPoint X.over)) k)) i.1)).symm))
    · rw [hZ]
      intro h0
      have e := (hExc ⟨i.1, l, i.2⟩).2
      have h1 := congrArg eZ.symm e
      rw [RingEquiv.symm_apply_apply] at h1
      erw [h0] at h1
      rw [map_zero] at h1
      have h2 := congrArg (fun p : Polynomial _ => p.coeff (l.val + 1)) h1
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Polynomial.coeff_zero,
        Polynomial.coeff_smul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true,
        mul_one] at h2
      have h3 := (smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      exact (bZ i.1).ne_zero i.2 (DirectSum.of_injective
        (β := fun k => ↥(Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) k)) i.1 (h3.trans (map_zero
          (DirectSum.of (fun k => ↥(Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) k)) i.1)).symm))
  exact fun j => ⟨hne j, fun h0 => hne j (by rw [← hcolumn j, h0, map_zero])⟩

end HodgeAtoms
