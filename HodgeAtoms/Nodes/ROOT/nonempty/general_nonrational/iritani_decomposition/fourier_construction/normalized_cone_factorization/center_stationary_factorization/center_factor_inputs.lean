module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The support of the shifted center pair in the cone of its pole bound. -/
theorem centerFactors_shift_support
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame) (j : Fin (r - 1))
    (bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hb : ∀ l m k, k < -(bound l m : ℤ) →
      ((D.factors j).primary (l, k) m - (if (l, k) = (0, 0) ∧ m = 0 then
      masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
        (D.factors j).regular (l, k) m = 0)
    (l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ)
    (hl : ¬ (l.1 ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
      -(bound l.1 m : ℤ) ≤ l.2)) :
    (D.factors j).primary l m - (if l = 0 ∧ m = 0 then
      masterCenterBranchShift X I r hr codimension j else 0) = 0 ∧ (D.factors j).regular l m = 0 :=
  fourierChartFactors_shift_support (D.factors j) (fun x m => (D.factors j).primary x m -
      (if x = 0 ∧ m = 0 then
      masterCenterBranchShift X I r hr codimension j else 0)) (fun l m h => by rw [ite_eq_right h, sub_zero])
    bound hb0 hb l m hl

open scoped Classical in
/-- The initial values of the shifted center pair. -/
theorem centerFactors_shift_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame) (j : Fin (r - 1))
    :
    (D.factors j).primary 0 0 - (if (0 : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) = 0 ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
      masterCenterBranchShift X I r hr codimension j else 0) = 0 ∧ (D.factors j).regular 0 0 = 1 := by
  rw [ite_eq_left ⟨rfl, rfl⟩]
  refine ⟨sub_eq_zero.mpr ?_, ?_⟩
  · exact (D.primary_initial j 0 le_rfl).trans (ite_eq_left rfl)
  · exact (D.regular_initial j 0 le_rfl).trans (ite_eq_left rfl)

open scoped Classical in
/-- The degrees of the coordinates of the shifted primary factor of the center. -/
theorem centerFactors_primary_repr_degree
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame) (j : Fin (r - 1))
    {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (deg : Fin n → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of
      (OrdinaryPiece (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) (deg i) c)
    (l : ↥(equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) (k : ℤ)
    (m : (Fin N ×ₗ ℕ) →₀ ℕ) (c : Fin n)
    (hc : b.repr ((D.factors j).primary (l.val, k) m - (if (l.val, k) = 0 ∧ m = 0 then
      masterCenterBranchShift X I r hr codimension j else 0)) c ≠ 0) :
    ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2.comp
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1.subtype) l - 2 * k +
      (m.sum fun a e => (e : ℤ) * (2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))) =
      2 - (deg c : ℤ) :=
  fourierChartFactors_primary_repr_degree (D.factors j) (fun x m => (D.factors j).primary x m -
      (if x = 0 ∧ m = 0 then
      masterCenterBranchShift X I r hr codimension j else 0)) (fun l m h => by rw [ite_eq_right h, sub_zero])
    (centerFactors_shift_zero X I r hr codimension g frame D j).1 b deg hb (l.val, k) m c hc

/-- The degrees of the coordinates of the regular factor of the center. -/
theorem centerFactors_regular_repr_degree
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame) (j : Fin (r - 1))
    {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (deg : Fin n → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of
      (OrdinaryPiece (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) (deg i) c)
    (l : ↥(equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) (k : ℤ)
    (m : (Fin N ×ₗ ℕ) →₀ ℕ) (i : ℕ) (c : Fin n)
    (hc : b.repr (((D.factors j).regular (l.val, k) m).coeff i) c ≠ 0) :
    ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2.comp
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1.subtype) l - 2 * k +
      (m.sum fun a e => (e : ℤ) * (2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ))) =
      -(deg c : ℤ) - 2 * (i : ℤ) :=
  fourierChartFactors_regular_repr_degree (D.factors j) b deg hb (l.val, k) m i c hc

end HodgeAtoms
