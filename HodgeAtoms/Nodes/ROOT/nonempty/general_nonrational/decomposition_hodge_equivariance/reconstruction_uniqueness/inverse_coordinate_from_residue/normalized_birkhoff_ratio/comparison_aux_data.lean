module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_basis_independent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_reindex
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_aux_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_aux_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_origin
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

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

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The comparison families are supported on the kernel of either auxiliary weight,
provided the specified block has a leading column with scalar unit coefficient. -/
theorem comparisonAux_data
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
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
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    -- the coordinates of the points of the base and of the center branches
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    -- the comparison in families: the bulk monomial is to the left of the class
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    ∀ a : Fin 3, a ≠ 2 →
    (∀ (j : K) (u : ℤ) (c : ℂ), c ≠ 0 →
      (∀ k, k ≤ u → vX j (0, k) 0 = if k = u then Polynomial.C (c • (1 : HX)) else 0) →
      ∀ (l : L) m, l.1.2 a ≠ 0 → τX l m = 0 ∧ ∀ i, vX i l m = 0) ∧
    ∀ (t : Fin (r - 1)) (j : K) (u : ℤ) (c : ℂ), c ≠ 0 →
      (∀ k, k ≤ u → vZ t j (0, k) 0 = if k = u then Polynomial.C (c • (1 : HZ)) else 0) →
      ∀ (l : L) m, l.1.2 a ≠ 0 → τZ t l m = 0 ∧ ∀ i, vZ t i l m = 0 := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro V0 U0 UW0 adm nsub hUW point τY τX τZ entry vX vZ hvX hvZ
  intro a ha
  obtain ⟨nX, nZ, cX, cZ, dX, dZ, BX, BZ, corX, corZ, hcX, hcZ, hX, hZ, hconn⟩ :=
    comparisonAux_connection_zero X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
  obtain ⟨_, htX, htZ, _⟩ :=
    comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
  let wt : L →+ ℂ := { toFun := fun l => (l.1.2 a : ℂ)
                       map_zero' := by simp
                       map_add' := fun x y => Int.cast_add (R := ℂ) (x.1.2 a) (y.1.2 a) }
  have hw (l : L) : wt l = (l.1.2 a : ℂ) := rfl
  specialize hconn wt (by intro l; simp [hw]) (by intro k; simp [hw])
    (by intro k; simp [hw, Pi.single_eq_of_ne ha])
  obtain ⟨E, hEapply, _, hEfin, _⟩ :=
    masterEffectiveEnergy_exists_extension X.over I r hr codimension _ g ampleW
  have hE : ∀ d ∈ Wdeg, d ≠ 0 → 0 < E d := by
    intro d hd hn
    rw [← show E (⟨d,hd⟩ : ↥Wdeg).val = E d from rfl, hEapply]
    exact (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).1 _
      fun h => hn (congrArg Subtype.val h)
  have hpoint : ∀ d m, ∃ k : ℤ, ∀ n < k, ∀ i, point i (d, n) m = 0 := by
    intro d m
    by_cases hd : d ∈ Wdeg
    · let ord (i : K) := (((UW0 i).coeff ⟨d, hd⟩).coeff m).order
      obtain ⟨k, hk⟩ := (Set.finite_range ord).bddBelow
      refine ⟨k, fun n hn i => ?_⟩
      dsimp only [point]
      rw [dite_eq_left hd]
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (hk (Set.mem_range_self i)))
    · exact ⟨0, fun n _ i => by simp [point, hd]⟩
  have hsquare (m : K →₀ ℕ) (hm : ∃ i, Odd (deg i) ∧ 1 < m i) :
      ¬ TauCeti.OddSquarefree p m := by
    obtain ⟨i, hi, hgt⟩ := hm
    have hp : p i = 1 := by
      have h := ZMod.intCast_eq_one_iff_odd.mpr hi
      cases i <;> simpa [deg, p] using h
    exact fun h => (not_le_of_gt hgt) ((TauCeti.oddSquarefree_iff.mp h) i hp)
  have hs (l : L) (m : K →₀ ℕ) (hm : ∃ i, Odd (deg i) ∧ 1 < m i) :
      (∀ i, point i l m = 0) ∧ (∀ i j q n, entry i j q l m n = 0) ∧ m ≠ 0 := by
    have hn := hsquare m hm
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [point]
      split
      · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn]; rfl
      · rfl
    · intro i j q n
      dsimp only [entry, coefW]
      split
      · rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn]
        simp
      · rfl
    · rintro rfl
      obtain ⟨i, _, hi⟩ := hm
      simp at hi
  have hvX_zero : ∀ (j : K) (l : L) (m : K →₀ ℕ), l.1 ∉ Wdeg → vX j l m = 0 := by
    intro j l m hl
    ext n : 2
    rw [hvX j l m n]
    simp only [Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hentry : entry (.inl i) j i.1 l m n = 0 := by
      dsimp only [entry]
      rw [dite_eq_right hl]
    rw [hentry, zero_smul]
  have hvZ_zero : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ),
      l.1 ∉ Wdeg → vZ t j l m = 0 := by
    intro t j l m hl
    ext n : 2
    rw [hvZ t j l m n]
    simp only [Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hentry : entry (.inr ⟨i.1, t, i.2⟩ : K) j i.1 l m n = 0 := by
      dsimp only [entry]
      rw [dite_eq_right hl]
    rw [hentry, zero_smul]
  have hτsuppX : ∀ (l : L) (m : K →₀ ℕ), l.1 ∉ Wdeg → τX l m = 0 := by
    intro l m hl
    dsimp only [τX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp : point (.inl i) l m = 0 := by
      dsimp only [point]
      rw [dite_eq_right hl]
    rw [hp, zero_smul]
  have hτsuppZ : ∀ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ),
      l.1 ∉ Wdeg → τZ t l m = 0 := by
    intro t l m hl
    dsimp only [τZ]
    have hsum : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K) l m • φZ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp : point (.inr ⟨i.1, t, i.2⟩ : K) l m = 0 := by
        dsimp only [point]
        rw [dite_eq_right hl]
      rw [hp, zero_smul]
    have hshift : (if l = (0, -(stride : ℤ)) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) = 0 := by
      rw [ite_eq_right]
      intro hcond
      have hl0 : l.1 = 0 := by
        have := congrArg (fun z : L => z.1) hcond.1
        simpa using this
      exact hl (by rw [hl0]; exact Wdeg.zero_mem)
    have hhj : (if l = 0 ∧ m = 0 then
        ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0) = 0 := by
      rw [ite_eq_right]
      intro hcond
      have hl0 : l.1 = 0 := by
        have := congrArg (fun z : L => z.1) hcond.1
        simpa using this
      exact hl (by rw [hl0]; exact Wdeg.zero_mem)
    rw [hsum, hshift, hhj]
    simp
  let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
  let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
  let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
  have hexpMemX : ∀ d : effectiveNumericalCurveClasses X.structureMap,
      (exX d).1 ∈ Wdeg := by
    intro d
    exact fourierInputMemQW_of_effective X I r hr codimension g d
  have hexZ_fst : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      (exZ d).1 = (ex.2.2 d).1 := by
    intro d
    apply Prod.ext
    · rfl
    · have h := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
      have h2 := congrArg (fun z : N₁[X.over] × (Fin 3 → ℤ) => z.2) h
      simpa using h2.symm
  have hexpMemZ : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      (exZ d).1 ∈ Wdeg := by
    intro d
    have h := fourierInputExponentZ_fst_mem X I r hr codimension g d
    rw [hexZ_fst d]
    exact h
  have hzero := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
  have hz0 : ex.2.2 0 = 0 := hzero.1
  constructor
  · intro j u c hc hlead l m hl
    have hn : wt l ≠ 0 := by rw [hw]; exact_mod_cast hl
    refine comparisonAux_vanish X deg exX (fun _ => 1) cX dX BX corX hX hcX rfl rfl wt τX vX
      j Wdeg E hE hEfin hexpMemX (fun d hd => Subtype.ext (congrArg Prod.fst hd)) u
      (fun l m h => Classical.byContradiction fun hn => h (hτsuppX l m hn))
      (fun l m h => Classical.byContradiction fun hn => h (hvX_zero j l m hn)) ?_
      (fun k hk => lt_of_not_ge fun hn => hk (htX k hn))
      (fun k hk => le_of_not_gt fun h => hk ((hlead k h.le).trans (ite_eq_right h.ne)))
      c hc (by rw [hlead u le_rfl, ite_eq_left rfl, Polynomial.coeff_C_zero]) ?_
      (fun i l m => (hconn i l m).1) l m hn
    · intro d n
      obtain ⟨k, hk⟩ := hpoint d n
      refine ⟨k, fun z hz => le_of_not_gt fun h => hz ?_⟩
      simp [τX, hk z h]
    · intro l m hm
      obtain ⟨hp, he, _⟩ := hs l m hm
      refine ⟨by simp [τX, hp], fun i => ?_⟩
      ext n : 2
      rw [hvX]
      simp [he]
  · intro t j u c hc hlead l m hl
    have hn : wt l ≠ 0 := by rw [hw]; exact_mod_cast hl
    have hex : exZ 0 = 0 := by dsimp only [exZ]; rw [hz0]; simp; rfl
    have hch : chZ t 0 = 1 := by dsimp only [chZ]; rw [hz0]; simp
    refine comparisonAux_vanish cn.1 deg exZ (chZ t) cZ dZ BZ corZ hZ hcZ hch hex wt (τZ t) (vZ t)
      j Wdeg E hE hEfin hexpMemZ (fun d hd => hzero.2 d ((hexZ_fst d).symm.trans hd)) u
      (fun l m h => Classical.byContradiction fun hn => h (hτsuppZ t l m hn))
      (fun l m h => Classical.byContradiction fun hn => h (hvZ_zero t j l m hn)) ?_
      (fun k hk => lt_of_not_ge fun hn => hk (htZ t k hn))
      (fun k hk => le_of_not_gt fun h => hk ((hlead k h.le).trans (ite_eq_right h.ne)))
      c hc (by rw [hlead u le_rfl, ite_eq_left rfl, Polynomial.coeff_C_zero]) ?_
      (fun i l m => (hconn i l m).2 t) l m hn
    · intro d n
      obtain ⟨k, hk⟩ := hpoint d n
      refine ⟨min k (-(stride : ℤ)), fun z hz => le_of_not_gt fun h => hz ?_⟩
      have h₁ := (lt_min_iff.mp h).1
      have h₂ := (lt_min_iff.mp h).2
      have h₃ : z ≠ 0 := by omega
      have h₄ : ((d, z) : L) ≠ (0, -(stride : ℤ)) := fun he => h₂.ne (congrArg Prod.snd he)
      have h₅ : ((d, z) : L) ≠ 0 := fun he => h₃ (congrArg Prod.snd he)
      simp [τZ, hk z h₁, h₄, h₅]
    · intro l m hm
      obtain ⟨hp, he, hm0⟩ := hs l m hm
      refine ⟨by simp [τZ, hp, hm0], fun i => ?_⟩
      ext n : 2
      rw [hvZ]
      simp [he]

end HodgeAtoms
