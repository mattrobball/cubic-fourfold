module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.Order.Sum.Lattice
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Build a Novikov series from a coefficient function `F` that vanishes off
odd-squarefree monomials (for the bulk parity) and is bounded below in its Laurent
exponent for each fixed pair `(d, n)`, assuming the energy has finite sublevel sets. -/
private noncomputable def normalizedSeriesOfCoeffs {D K : Type} [AddCommMonoid D]
    [LinearOrder K] (parity : K → ZMod 2) (energy : D →+ ℝ)
    (F : D → (K →₀ ℕ) → ℤ → ℂ)
    (hvan : ∀ d n, ¬ TauCeti.OddSquarefree parity n → ∀ k, F d n k = 0)
    (hbdd : ∀ d n, BddBelow (Function.support (F d n)))
    (hfin : ∀ C : ℝ, {d | energy d < C}.Finite) :
    TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy where
  coeff d := by
    refine ⟨fun n => HahnSeries.ofSuppBddBelow (F d n) (hbdd d n), ?_⟩
    intro J hJ
    apply HahnSeries.coeff_injective
    funext k
    simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_zero]
    exact hvan d J hJ k
  finite_lt C := (hfin C).subset fun _ hh => hh.2

/-- The coefficients of `normalizedSeriesOfCoeffs` are the prescribed `F`. -/
private theorem normalizedSeriesOfCoeffs_coeff {D K : Type} [AddCommMonoid D]
    [LinearOrder K] (parity : K → ZMod 2) (energy : D →+ ℝ)
    (F : D → (K →₀ ℕ) → ℤ → ℂ)
    (hvan : ∀ d n, ¬ TauCeti.OddSquarefree parity n → ∀ k, F d n k = 0)
    (hbdd : ∀ d n, BddBelow (Function.support (F d n)))
    (hfin : ∀ C : ℝ, {d | energy d < C}.Finite) (d : D) (n : K →₀ ℕ) (k : ℤ) :
    (((normalizedSeriesOfCoeffs parity energy F hvan hbdd hfin).coeff d).coeff n).coeff k
      = F d n k := by
  show (HahnSeries.ofSuppBddBelow (F d n) (hbdd d n)).coeff k = F d n k
  rw [HahnSeries.coeff_ofSuppBddBelow]

/-- A weighted finsupp sum is bounded below by the minimum weight times the total
degree, when every weight on the support is at least `B`. -/
private theorem weightedFinsuppSum_ge_degree_mul {J : Type} (mu : J →₀ ℕ) (w : J → ℤ)
    (B : ℤ) (hB : ∀ a ∈ mu.support, B ≤ w a) :
    B * ((Finsupp.degree mu : ℕ) : ℤ) ≤ mu.sum (fun a e => (e : ℤ) * w a) := by
  have hdeg : ((Finsupp.degree mu : ℕ) : ℤ) = ∑ a ∈ mu.support, (mu a : ℤ) := by
    rw [show Finsupp.degree mu = ∑ a ∈ mu.support, mu a from rfl]
    push_cast
    rfl
  show B * ((Finsupp.degree mu : ℕ) : ℤ) ≤ ∑ a ∈ mu.support, (mu a : ℤ) * w a
  rw [hdeg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [mul_comm B ((mu a : ℤ))]
  exact mul_le_mul_of_nonneg_left (hB a ha) (by exact_mod_cast Nat.zero_le _)

/-- Pointwise form of `finiteSliceBlowupMap_def`: at each lattice exponent `l` and
monomial `n`, the blowup coefficient is the signed restriction coefficient of
`P.blowup.primary l` at `n`. -/
private theorem finiteSliceBlowupMap_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    ∀ b degree P instK orderK l n,
    finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b degree P instK orderK l n
      = @finiteSliceRestrictionCoefficient _ _ _ instK orderK _ _ _
          (Sum.elim (fun i => i.1) (fun i => i.1))
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b)
          (P.blowup.primary l) n := by
  intro b degree P instK orderK l n
  exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (finiteSliceBlowupMap_def X I r hr codimension g h bX bZ hUnitX hUnitZ N)
    b) degree) P) instK) orderK) l) n

/-- The blowup coefficient function is bounded below in its Laurent exponent: a nonzero
coefficient at `(d, n, k)` forces a nonzero primary term whose degree equation bounds
`k` below. -/
private theorem finiteSliceBlowupMap_coeff_bddBelow
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    ∀ b degree P instK orderK (bXt : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) (α : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))) (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ), BddBelow (Function.support
          (fun k => if ((r - 1 : ℕ) : ℤ) ∣ k then
            bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
            else 0)) := by
  intro b degree P instK orderK bXt α d n
  have hgrade : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    show 2 * degreeOnNumericalQuotient X.over.hom _ (0 :
        oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
          (oneCyclePairing X.over.hom L).ker))
      + 4 * (0 : ℤ) + 2 * (r : ℤ) * (-1) + 2 * 1 = 2 - 2 * (r : ℤ)
    simp only [map_zero]
    ring
  have hr1 : ((r - 1 : ℕ) : ℤ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_pos_of_lt (show 1 < r by omega)
    omega
  have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega)]
    simp
  let suppF : Finset (Fin N ×ₗ ℕ) := Finset.univ.biUnion fun α =>
    ((finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b) α).support
  let B : ℤ := -∑ a ∈ suppF, |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)|
  have hB : ∀ a ∈ suppF, B ≤ 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := by
    intro a ha
    have h1 : |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        ∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| :=
      Finset.single_le_sum (f := fun x : Fin N ×ₗ ℕ => |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)|) (fun x _ => abs_nonneg _) ha
    have h2 : -|2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := neg_abs_le _
    show -∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| ≤ _
    linarith

  refine ⟨-(|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
    + |B| * ((Finsupp.degree n : ℕ) : ℤ) + 2), ?_⟩
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
  swap
  · rw [if_neg hd] at hk
    exact absurd rfl hk
  rw [if_pos hd] at hk
  have hmap : finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b degree P instK orderK
      (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n ≠ 0 := by
    intro h0
    apply hk
    rw [h0]
    simp
  rw [finiteSliceBlowupMap_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N] at hmap
  obtain ⟨mu, hmuS, hmuDeg, hmuNe⟩ :=
    finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hmap
  obtain ⟨q', hq'⟩ : ∃ q', ((P.blowup.primary _ mu) q') ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hmuNe (DirectSum.ext hc)
  have hdeg := P.blowup.primary_degree _ mu q' hq'
  have hbulk0 := weightedFinsuppSum_ge_degree_mul mu
    (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) B
    (fun a ha => hB a (hmuS a (Finsupp.mem_support_iff.mp ha)))
  rw [hmuDeg] at hbulk0
  obtain ⟨m, hm⟩ := hd
  have hdiv : k / ((r - 1 : ℕ) : ℤ) = m := Int.ediv_eq_of_eq_mul_left hr1 (hm.trans (mul_comm _ _))
  have hgradeL : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1]))
      = (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val - 2 * k := by
    rw [map_add, map_zsmul, hgrade, hdiv, hm, smul_eq_mul, hr_cast]
    ring
  rw [hgradeL] at hdeg
  dsimp only at hdeg hbulk0
  have hq0 : (0 : ℤ) ≤ (q' : ℤ) := Int.natCast_nonneg q'
  have hdegn0 : (0 : ℤ) ≤ ((Finsupp.degree n : ℕ) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have h2' : -(|B| * ((Finsupp.degree n : ℕ) : ℤ)) ≤
      B * ((Finsupp.degree n : ℕ) : ℤ) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le B) hdegn0
  have hgabs : -|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
      ≤ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val :=
    neg_abs_le _
  have hBn : (0 : ℤ) ≤ |B| * ((Finsupp.degree n : ℕ) : ℤ) :=
    mul_nonneg (abs_nonneg B) hdegn0
  have hgn : (0 : ℤ) ≤
      |(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val| :=
    abs_nonneg _
  linarith


/-- The base coefficient function is bounded below in its Laurent exponent, by the same
degree-equation argument as the blowup coefficients. -/
private theorem finiteSliceBaseMap_coeff_bddBelow
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    ∀ b degree P instK orderK (i : Σ q, ιX q) (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ), BddBelow (Function.support
          (fun k => if ((r - 1 : ℕ) : ℤ) ∣ k then
            (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
            else 0)) := by
  intro b degree P instK orderK i d n
  have hgrade : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    show 2 * degreeOnNumericalQuotient X.over.hom _ (0 :
        oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
          (oneCyclePairing X.over.hom L).ker))
      + 4 * (0 : ℤ) + 2 * (r : ℤ) * (-1) + 2 * 1 = 2 - 2 * (r : ℤ)
    simp only [map_zero]
    ring
  have hr1 : ((r - 1 : ℕ) : ℤ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_pos_of_lt (show 1 < r by omega)
    omega
  have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega)]
    simp
  let suppF : Finset (Fin N ×ₗ ℕ) := Finset.univ.biUnion fun α =>
    ((finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b) α).support
  let B : ℤ := -∑ a ∈ suppF, |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)|
  have hB : ∀ a ∈ suppF, B ≤ 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := by
    intro a ha
    have h1 : |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        ∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| :=
      Finset.single_le_sum (f := fun x : Fin N ×ₗ ℕ => |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)|) (fun x _ => abs_nonneg _) ha
    have h2 : -|2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := neg_abs_le _
    show -∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| ≤ _
    linarith

  refine ⟨-(|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
    + |B| * ((Finsupp.degree n : ℕ) : ℤ) + 2), ?_⟩
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
  swap
  · rw [if_neg hd] at hk
    exact absurd rfl hk
  rw [if_pos hd] at hk
  have hmap : finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b degree P instK orderK
      (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n ≠ 0 := by
    intro h0
    apply hk
    rw [h0]
    simp
  rw [finiteSliceBaseMap_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N] at hmap
  obtain ⟨mu, hmuS, hmuDeg, hmuNe⟩ :=
    finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hmap
  obtain ⟨q', hq'⟩ : ∃ q', ((P.source.primary _ mu) q') ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hmuNe (DirectSum.ext hc)
  have hdeg := P.source.primary_degree _ mu q' hq'
  have hbulk0 := weightedFinsuppSum_ge_degree_mul mu
    (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) B
    (fun a ha => hB a (hmuS a (Finsupp.mem_support_iff.mp ha)))
  rw [hmuDeg] at hbulk0
  obtain ⟨m, hm⟩ := hd
  have hdiv : k / ((r - 1 : ℕ) : ℤ) = m := Int.ediv_eq_of_eq_mul_left hr1 (hm.trans (mul_comm _ _))
  have hgradeL : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1]))
      = (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val - 2 * k := by
    rw [map_add, map_zsmul, hgrade, hdiv, hm, smul_eq_mul, hr_cast]
    ring
  rw [hgradeL] at hdeg
  dsimp only at hdeg hbulk0
  have hq0 : (0 : ℤ) ≤ (q' : ℤ) := Int.natCast_nonneg q'
  have hdegn0 : (0 : ℤ) ≤ ((Finsupp.degree n : ℕ) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have h2' : -(|B| * ((Finsupp.degree n : ℕ) : ℤ)) ≤
      B * ((Finsupp.degree n : ℕ) : ℤ) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le B) hdegn0
  have hgabs : -|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
      ≤ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val :=
    neg_abs_le _
  have hBn : (0 : ℤ) ≤ |B| * ((Finsupp.degree n : ℕ) : ℤ) :=
    mul_nonneg (abs_nonneg B) hdegn0
  have hgn : (0 : ℤ) ≤
      |(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val| :=
    abs_nonneg _
  linarith


open scoped Classical in
/-- Pointwise form of `finiteSliceCenterMap_def`, with the transported
normal-bundle first Chern class term `h_j` existentially quantified: at branch
`j`, lattice exponent `l`, Laurent exponent `k` and monomial `n`, the center
coefficient is the signed restriction coefficient of `(P.center j).primary (l, k)`
at `n`, plus `h_j` when `l = 0`, `k = 0` and `n = 0`, minus the phase-scalar
unit term when `l = 0`, `k = -1` and `n = 0`. -/
private theorem finiteSliceCenterMap_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    ∀ b degree P instK orderK j l k n,
    ∃ hj : OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ,
    finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b degree P instK orderK j l k n
      = @finiteSliceRestrictionCoefficient _ _ _ instK orderK _ _ _
          (Sum.elim (fun i => i.1) (fun i => i.1))
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b)
          ((P.center j).primary (l, k)) n
        + (if l = 0 ∧ k = 0 ∧ n = 0 then hj else 0)
        - (if l = 0 ∧ k = -1 ∧ n = 0 then
            (((r - 1 : ℕ) : ℂ) *
              Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase r j.val) •
              (1 : OrdinaryCohomologyRing
                (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)
           else 0) := by
  intro b degree P instK orderK j l k n
  have hdef := finiteSliceCenterMap_def X I r hr codimension g h bX bZ hUnitX hUnitZ N
  have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hdef b) degree) P) instK) orderK) j) l) k) n
  dsimp only at h
  exact ⟨_, h⟩

/-- The center coefficient function is bounded below in its Laurent exponent: a nonzero
coefficient comes from a primary term (whose degree equation bounds `k` below) or from
the two constant terms at `k = 0` and `k = -1`. -/
private theorem finiteSliceCenterMap_coeff_bddBelow
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    ∀ b degree P instK orderK (j : Fin (r - 1)) (i : Σ q, ιZ q) (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ), BddBelow (Function.support
          (fun k => (bZ i.1).repr
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap
                (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
              (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK j d.val k n i.1)) i.2)) := by
  intro b degree P instK orderK j i d n
  have hgrade : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
      (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    show 2 * degreeOnNumericalQuotient X.over.hom _ (0 :
        oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
          (oneCyclePairing X.over.hom L).ker))
      + 4 * (0 : ℤ) + 2 * (r : ℤ) * (-1) + 2 * 1 = 2 - 2 * (r : ℤ)
    simp only [map_zero]
    ring
  have hr1 : ((r - 1 : ℕ) : ℤ) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_pos_of_lt (show 1 < r by omega)
    omega
  have hr_cast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega)]
    simp
  let suppF : Finset (Fin N ×ₗ ℕ) := Finset.univ.biUnion fun α =>
    ((finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b) α).support
  let B : ℤ := -∑ a ∈ suppF, |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)|
  have hB : ∀ a ∈ suppF, B ≤ 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := by
    intro a ha
    have h1 : |2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        ∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| :=
      Finset.single_le_sum (f := fun x : Fin N ×ₗ ℕ => |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)|) (fun x _ => abs_nonneg _) ha
    have h2 : -|2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)| ≤
        2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ) := neg_abs_le _
    show -∑ x ∈ suppF, |2 - (degree x.1 : ℤ) - 2 * (x.2 : ℤ)| ≤ _
    linarith

  refine ⟨-(|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
    + |B| * ((Finsupp.degree n : ℕ) : ℤ) + 2), ?_⟩
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  have hcm : finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b degree P instK orderK j d.val k n ≠ 0 := by
    intro h0
    apply hk
    rw [h0]
    simp
  obtain ⟨hj, hcmEq⟩ := finiteSliceCenterMap_apply X I r hr codimension g h bX bZ hUnitX
    hUnitZ N b degree P instK orderK j d.val k n
  have hcases : (@finiteSliceRestrictionCoefficient _ _ _ instK orderK _ _ _
        (Sum.elim (fun i => i.1) (fun i => i.1))
        (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b)
        ((P.center j).primary (d.val, k)) n ≠ 0) ∨ k = 0 ∨ k = -1 := by
    by_contra hc
    push Not at hc
    obtain ⟨hr0, hk0, hk1⟩ := hc
    rw [hcmEq, hr0,
      if_neg (show ¬ (d.val = 0 ∧ k = 0 ∧ n = 0) from fun hh => hk0 hh.2.1),
      if_neg (show ¬ (d.val = 0 ∧ k = -1 ∧ n = 0) from fun hh => hk1 hh.2.1)] at hcm
    simp at hcm
  have hdegn0 : (0 : ℤ) ≤ ((Finsupp.degree n : ℕ) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have hBn : (0 : ℤ) ≤ |B| * ((Finsupp.degree n : ℕ) : ℤ) :=
    mul_nonneg (abs_nonneg B) hdegn0
  have hgn : (0 : ℤ) ≤
      |(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val| :=
    abs_nonneg _
  rcases hcases with hrest | rfl | rfl
  · obtain ⟨mu, hmuS, hmuDeg, hmuNe⟩ :=
      finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hrest
    obtain ⟨q', hq'⟩ : ∃ q', (((P.center j).primary _ mu) q') ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hmuNe (DirectSum.ext hc)
    have hdeg := (P.center j).primary_degree _ mu q' hq'
    have hbulk0 := weightedFinsuppSum_ge_degree_mul mu
      (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) B
      (fun a ha => hB a (hmuS a (Finsupp.mem_support_iff.mp ha)))
    rw [hmuDeg] at hbulk0
    dsimp only at hdeg hbulk0
    have hq0 : (0 : ℤ) ≤ (q' : ℤ) := Int.natCast_nonneg q'
    have h2' : -(|B| * ((Finsupp.degree n : ℕ) : ℤ)) ≤
        B * ((Finsupp.degree n : ℕ) : ℤ) := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le B) hdegn0
    have hgabs : -|(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val|
        ≤ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val :=
      neg_abs_le _
    linarith
  · linarith
  · linarith


/-- The actual normalized coefficient families have unique realizations in
native Laurent/Novikov signed series, in the common root w=q^(-1/(r-1)).

The ring is `TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries parity
(AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy`, where `D` is the
native `Q_W` exponent subtype of the equivariant curve lattice (so
`coord d = d.val`), `energy` is `masterEffectiveEnergy ... ω`, and
`parity : K → ZMod 2` sends `(q, _)` on either summand of
`K = (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)` to `q` modulo 2. Membership is
the Novikov finiteness below every energy cutoff, vanishing of bulk
coefficients off `TauCeti.OddSquarefree` monomials for `parity`, and Laurent
coefficients in `LaurentSeries ℂ = HahnSeries ℤ ℂ` (coefficient at `k` is the
coefficient of the Hahn monomial `w^k`, support bounded below). The unique
object is a triple of coordinate-indexed families
`(K → R) × ((Σ q, ιX q) → R) × (Fin (r - 1) → (Σ q, ιZ q) → R)`: blowup
coordinates `α ∈ K` in `bXt`, base coordinates in `bX`, and center coordinates
by branch `j ∈ Fin (r - 1)` in `bZ`. Blowup and base coefficients vanish unless
`(r - 1 : ℤ) ∣ k` and otherwise sit at lattice exponent
`coord d + (k / (r - 1)) • (0, ![0, -1, 1])`; this is the unramified embedding
(`q^(-m)` ↦ `w^((r-1) m)`, the `HahnSeries.embDomainRingHom` for multiplication
by `r - 1` on exponents). Center coefficients, with no divisibility
restriction, are transported to `bZ` along the inverse of the `.2.1` canonical
center isomorphism of `masterCenterNormalData`. -/
@[blueprint "finite_slice_normalized_series_exists"]
theorem finiteSliceNormalizedSeries_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      let property : ((K → R) × ((Σ q, ιX q) → R) × (Fin (r - 1) → (Σ q, ιZ q) → R)) → Prop := fun maps =>
      let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let coord (d : D) := d.val
      let aExponent : (oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
        (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ) := (0, ![0,-1,1])
      (∀ α d n k, (((maps.1 α).coeff d).coeff n).coeff k =
        if ((r - 1 : ℕ) : ℤ) ∣ k then
          bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK (coord d + (k / ((r - 1 : ℕ) : ℤ)) • aExponent) n) α
        else 0) ∧
      (∀ (i : Σ q, ιX q) d n k, (((maps.2.1 i).coeff d).coeff n).coeff k =
        if ((r - 1 : ℕ) : ℤ) ∣ k then
          (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK (coord d + (k / ((r - 1 : ℕ) : ℤ)) • aExponent) n i.1) i.2
        else 0) ∧
      (∀ j (i : Σ q, ιZ q) d n k, (((maps.2.2 j i).coeff d).coeff n).coeff k =
        (bZ i.1).repr
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap
              (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
            (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK j (coord d) k n i.1)) i.2)
      ∃! maps : ((K → R) × ((Σ q, ιX q) → R) × (Fin (r - 1) → (Σ q, ιZ q) → R)), property maps := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  exact fun b one degree hb1 hbdeg P hP bXt ω => by
    classical
    have hfin : ∀ C : ℝ,
        {d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 |
          masterEffectiveEnergy X.over I r hr codimension g
            (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω d < C}.Finite :=
      fun C => (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).2 C
    have hvanB : ∀ (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        ¬ TauCeti.OddSquarefree
          (Sum.elim (fun i => i.1) (fun i => i.1) :
            ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2) n → ∀ k,
        (if ((r - 1 : ℕ) : ℤ) ∣ k then
          bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK
            (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
          else 0) = 0 := by
      intro α d n hn k
      by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
      · rw [if_pos hd,
          finiteSliceBlowupMap_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N,
          finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree _ _ _ _ hn]
        simp
      · rw [if_neg hd]
    have hvanBase : ∀ (i : Σ q, ιX q)
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        ¬ TauCeti.OddSquarefree
          (Sum.elim (fun i => i.1) (fun i => i.1) :
            ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2) n → ∀ k,
        (if ((r - 1 : ℕ) : ℤ) ∣ k then
          (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK
            (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
          else 0) = 0 := by
      intro i d n hn k
      by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
      · rw [if_pos hd,
          finiteSliceBaseMap_apply X I r hr codimension g h bX bZ hUnitX hUnitZ N,
          finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree _ _ _ _ hn]
        simp
      · rw [if_neg hd]
    have hvanC : ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q)
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        ¬ TauCeti.OddSquarefree
          (Sum.elim (fun i => i.1) (fun i => i.1) :
            ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2) n → ∀ k,
        (bZ i.1).repr
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap
              (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
            (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK j d.val k n i.1)) i.2 = 0 := by
      intro j i d n hn k
      have hn0 : n ≠ 0 := fun h0 => hn (by rw [h0]; exact TauCeti.oddSquarefree_zero _)
      obtain ⟨hj, hcm⟩ := finiteSliceCenterMap_apply X I r hr codimension g h bX bZ hUnitX
        hUnitZ N b degree P instK orderK j d.val k n
      rw [hcm,
        if_neg (show ¬ (d.val = 0 ∧ k = 0 ∧ n = 0) from fun hh => hn0 hh.2.2),
        if_neg (show ¬ (d.val = 0 ∧ k = -1 ∧ n = 0) from fun hh => hn0 hh.2.2),
        finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree _ _ _ _ hn]
      simp
    have hbddB : ∀ (α : (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        BddBelow (Function.support
          (fun k => if ((r - 1 : ℕ) : ℤ) ∣ k then
            bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
            else 0)) := fun α d n => finiteSliceBlowupMap_coeff_bddBelow X I r hr codimension g h bX bZ hUnitX hUnitZ N b degree P instK orderK bXt α d n
    have hbddBase : ∀ (i : Σ q, ιX q)
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        BddBelow (Function.support
          (fun k => if ((r - 1 : ℕ) : ℤ) ∣ k then
            (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
            else 0)) := fun i d n => finiteSliceBaseMap_coeff_bddBelow X I r hr codimension g h bX bZ hUnitX hUnitZ N b degree P instK orderK i d n
    have hbddC : ∀ (j : Fin (r - 1)) (i : Σ q, ιZ q)
        (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
        (n : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ),
        BddBelow (Function.support
          (fun k => (bZ i.1).repr
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap
                (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
              (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK j d.val k n i.1)) i.2)) := fun j i d n => finiteSliceCenterMap_coeff_bddBelow X I r hr codimension g h bX bZ hUnitX hUnitZ N b degree P instK orderK j i d n
    refine ⟨⟨(fun α => normalizedSeriesOfCoeffs
        (Sum.elim (fun i => i.1) (fun i => i.1) :
          ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
        (masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
        (fun d n k => if ((r - 1 : ℕ) : ℤ) ∣ k then
          bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK
            (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
          else 0)
        (hvanB α) (hbddB α) hfin),
      fun i => normalizedSeriesOfCoeffs
        (Sum.elim (fun i => i.1) (fun i => i.1) :
          ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
        (masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
        (fun d n k => if ((r - 1 : ℕ) : ℤ) ∣ k then
          (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK
            (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
          else 0)
        (hvanBase i) (hbddBase i) hfin,
      fun j i => normalizedSeriesOfCoeffs
        (Sum.elim (fun i => i.1) (fun i => i.1) :
          ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
        (masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
        (fun d n k => (bZ i.1).repr
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap
              (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
            (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK j d.val k n i.1)) i.2)
        (hvanC j i) (hbddC j i) hfin⟩, ?_, ?_⟩
    · show (∀ α d n k, (((normalizedSeriesOfCoeffs
            (Sum.elim (fun i => i.1) (fun i => i.1) :
              ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
            (masterEffectiveEnergy X.over I r hr codimension g
              (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
            (fun d n k => if ((r - 1 : ℕ) : ℤ) ∣ k then
              bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK
                (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
              else 0)
            (hvanB α) (hbddB α) hfin).coeff d).coeff n).coeff k =
          if ((r - 1 : ℕ) : ℤ) ∣ k then
            bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
          else 0) ∧
        (∀ (i : Σ q, ιX q) d n k, (((normalizedSeriesOfCoeffs
            (Sum.elim (fun i => i.1) (fun i => i.1) :
              ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
            (masterEffectiveEnergy X.over I r hr codimension g
              (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
            (fun d n k => if ((r - 1 : ℕ) : ℤ) ∣ k then
              (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK
                (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
              else 0)
            (hvanBase i) (hbddBase i) hfin).coeff d).coeff n).coeff k =
          if ((r - 1 : ℕ) : ℤ) ∣ k then
            (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
          else 0) ∧
        (∀ j (i : Σ q, ιZ q) d n k, (((normalizedSeriesOfCoeffs
            (Sum.elim (fun i => i.1) (fun i => i.1) :
              ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ZMod 2)
            (masterEffectiveEnergy X.over I r hr codimension g
              (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω)
            (fun d n k => (bZ i.1).repr
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ)
                (TopCat.ofHom (Point.continuousMap
                  (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
                (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                  b degree P instK orderK j d.val k n i.1)) i.2)
            (hvanC j i) (hbddC j i) hfin).coeff d).coeff n).coeff k =
          (bZ i.1).repr
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap
                (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
              (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK j d.val k n i.1)) i.2)
      refine ⟨?_, ?_, ?_⟩
      · intro α d n k
        simp only [normalizedSeriesOfCoeffs_coeff]
      · intro i d n k
        simp only [normalizedSeriesOfCoeffs_coeff]
      · intro j i d n k
        simp only [normalizedSeriesOfCoeffs_coeff]
    · intro y hy
      have hy1 : ∀ α d n k, (((y.1 α).coeff d).coeff n).coeff k =
          if ((r - 1 : ℕ) : ℤ) ∣ k then
            bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n) α
          else 0 := hy.1
      have hy2 : ∀ (i : Σ q, ιX q) d n k, (((y.2.1 i).coeff d).coeff n).coeff k =
          if ((r - 1 : ℕ) : ℤ) ∣ k then
            (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK
              (d.val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1])) n i.1) i.2
          else 0 := hy.2.1
      have hy3 : ∀ j (i : Σ q, ιZ q) d n k, (((y.2.2 j i).coeff d).coeff n).coeff k =
          (bZ i.1).repr
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap
                (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
              (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b degree P instK orderK j d.val k n i.1)) i.2 := hy.2.2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext α
        apply TauCeti.NovikovSeries.ext
        intro d
        apply TauCeti.SuperMvPowerSeries.coeff_injective
        funext n
        apply HahnSeries.coeff_injective
        funext k
        simp only [hy1 α d n k, normalizedSeriesOfCoeffs_coeff]
      · funext i
        apply TauCeti.NovikovSeries.ext
        intro d
        apply TauCeti.SuperMvPowerSeries.coeff_injective
        funext n
        apply HahnSeries.coeff_injective
        funext k
        simp only [hy2 i d n k, normalizedSeriesOfCoeffs_coeff]
      · funext j i
        apply TauCeti.NovikovSeries.ext
        intro d
        apply TauCeti.SuperMvPowerSeries.coeff_injective
        funext n
        apply HahnSeries.coeff_injective
        funext k
        simp only [hy3 j i d n k, normalizedSeriesOfCoeffs_coeff]

/-- Sealed realization of the actual T,t,eta_j coefficients: the
`Classical.choose` of the existence part of
`finiteSliceNormalizedSeries_exists` applied to the same explicit input data
(`X, I, r, hr, codimension, g, h, bX, bZ, hUnitX, hUnitZ, N`, the slice
`Fintype`/`LinearOrder` instances, `b, one, degree, hb1, hbdeg, P, hP, bXt, ω`),
of type `(K → R) × ((Σ q, ιX q) → R) × (Fin (r - 1) → (Σ q, ιZ q) → R)` for the
`R`, `parity`, `D` and `energy` of that theorem. There is one choice,
characterized by the coefficient theorem in this same file. -/
@[blueprint "finite_slice_normalized_series"]
def finiteSliceNormalizedSeries
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      ((K → R) × ((Σ q, ιX q) → R) × (Fin (r - 1) → (Σ q, ιZ q) → R)) := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  exact fun b one degree hb1 hbdeg P hP bXt ω =>
    Classical.choose (finiteSliceNormalizedSeries_exists X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).exists

/-- The sealed triple `finiteSliceNormalizedSeries` (the `Classical.choose` of
`finiteSliceNormalizedSeries_exists`, see its docstring for the input data)
satisfies exactly the coefficient formulas of that existence theorem: blowup
and base coefficients vanish unless `(r - 1 : ℤ) ∣ k` (the unramified
embedding `q^(-m) ↦ w^((r-1) m)` in `w = q^(-1/(r-1))`, reindexing
`m = k / (r - 1)` with lattice shift `m • (0, ![0, -1, 1])`), and center
coefficients by branch `j ∈ Fin (r - 1)` are taken at the genuine exponent `k`
after pullback along the inverse of the `.2.1` canonical center isomorphism of
`masterCenterNormalData`. -/
@[blueprint "finite_slice_normalized_series_coeff"]
theorem finiteSliceNormalizedSeries_coeff
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    (b : Module.Basis (Fin N) A H) → (one : Fin N) → (degree : Fin N → ℕ) →
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)) →
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
      let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) →
      (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp) →
      let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let D := lattice.2.1.1
      let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
      let R := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
      let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω
      let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
      let coord (d : D) := d.val
      let aExponent : (oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
        (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ) := (0, ![0,-1,1])
      (∀ α d n k, (((maps.1 α).coeff d).coeff n).coeff k =
        if ((r - 1 : ℕ) : ℤ) ∣ k then
          bXt.repr (finiteSliceBlowupMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK (coord d + (k / ((r - 1 : ℕ) : ℤ)) • aExponent) n) α
        else 0) ∧
      (∀ (i : Σ q, ιX q) d n k, (((maps.2.1 i).coeff d).coeff n).coeff k =
        if ((r - 1 : ℕ) : ℤ) ∣ k then
          (bX i.1).repr (finiteSliceBaseMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
            b degree P instK orderK (coord d + (k / ((r - 1 : ℕ) : ℤ)) • aExponent) n i.1) i.2
        else 0) ∧
      (∀ j (i : Σ q, ιZ q) d n k, (((maps.2.2 j i).coeff d).coeff n).coeff k =
        (bZ i.1).repr
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap
              (masterCenterNormalData X I r hr codimension).2.1.inv)) i.1).hom
            (finiteSliceCenterMap X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b degree P instK orderK j (coord d) k n i.1)) i.2) := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  exact fun b one degree hb1 hbdeg P hP bXt ω =>
    Classical.choose_spec (finiteSliceNormalizedSeries_exists X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).exists

end HodgeAtoms
