module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.slice_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.base_root_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.center_root_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.ramified_inverse_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_matrix_ramified_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_comparison_weight
import HodgeAtoms.Nodes.def.iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.def.iritani.translated_slice_coordinates.parity
import HodgeAtoms.Nodes.def.iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.def.iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.def.iritani.admissible_coordinate_inverse.api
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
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

/-- A nonzero comparison coefficient in any row has bulk parity equal to the sum of row and column parities. -/
theorem iritaniActualComparison_row_parity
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ), coef (Ψ i j) d m k z ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = δ i + (δ j : ZMod 2) := by
  intro K DX e p S₀ R ux uz coef actual hbasis coords Ψ M hactual δ i j d m k z hn
  let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let degV : K → ℤ := Sum.elim (fun i => i.1)
    (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
  let t : K → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hV (a : K) : (degV a : ZMod 2) = p a := by
    cases a <;> simp [degV,p,h2]
  have hδ (a : K) : (δ a : ZMod 2) = p a := by cases a <;> rfl
  have hE (a : K) : (degE a : ZMod 2) = p a + (r : ZMod 2) * t a := by
    cases a <;> simp [degE,p,t]
  have hweight := iritaniActualComparison_weight X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual i j d m k z hn
  have hlast (hk : ¬ Even r → (k : ZMod 2) = t i) :
      (TauCeti.oddDegree p m : ZMod 2) = δ i + (δ j : ZMod 2) := by
    let w := m.sum fun a b => (b : ℤ) * (2 - degV a)
    have ho := oddDegree_eq_of_weight p degV hV m 0 0 (2-w) (by simp) (by dsimp [w]; ring)
    have hg := equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g (d.val,0)
    change lattice.1.2.2.2 (d.val,0) + w + (if Even r then -2 else -1) * k + 2 * z =
      degV j - degE i at hweight
    have hw := congrArg (Int.cast : ℤ → ZMod 2) hweight
    have hzero : (lattice.1.2.2.2 (d.val,0) : ZMod 2) = 0 :=
      ZMod.intCast_eq_zero_iff_even.mpr hg
    have hneg : ∀ a : ZMod 2, -a = a := by decide
    rw [ho,Int.cast_sub,Int.cast_ofNat,h2,zero_sub,hneg,hδ,hδ]
    rw [Int.cast_add,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
      hzero,h2,Int.cast_sub,hV,hE] at hw
    by_cases he : Even r
    · rw [ite_eq_left he,Int.cast_neg,Int.cast_ofNat,h2,ZMod.natCast_eq_zero_iff_even.mpr he] at hw
      simpa [sub_eq_add_neg,hneg,add_comm] using hw
    · have hr1 := ZMod.natCast_eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp he)
      rw [ite_eq_right he,Int.cast_neg,Int.cast_one,hk he,hr1] at hw
      exact (show ∀ a b c d : ZMod 2, 0 + a + -1 * d + 0 * (z : ZMod 2) =
        b - (c + 1 * d) → a = c + b by simp only [zero_mul]; decide) _ _ _ _ hw
  apply hlast
  intro hrn
  have hrOdd := Nat.not_even_iff_odd.mp hrn
  obtain ⟨curve, hcurve, hslice, ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, hTθ, hVadm, hAθ, hΦinl, hΦinr,
    hu, hsub, hproj⟩, -⟩ :=
    (iritaniReconstructionInputSeries_def X I r hr codimension g
      ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  -- the unpacked coefficient formulas, in explicit form
  let stride : ℕ := if Even r then 1 else 2
  let cn := masterCenterNormalData X I r hr codimension
  let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
  have hAθ : ∀ i j d0 m k z, ((((Aθ i j).coeff d0).coeff m).coeff k).coeff z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d0 m k).coeff z.toNat) i else 0 := hAθ
  have hΦinl : ∀ (i : Σ q, ιX q) j d0 m k z,
      ((((Φθ (.inl i) j).coeff d0).coeff m).coeff k).coeff z =
        if 0 ≤ z then sgn m i.1 * (bX i.1).repr (((B j d0 m k).coeff z.toNat) i.1) i.2 else 0 := hΦinl
  have hΦinr : ∀ (l : Fin (r - 1)) (i : Σ q, ιZ q) j d0 m k z,
      ((((Φθ (.inr ⟨i.1, l, i.2⟩) j).coeff d0).coeff m).coeff k).coeff z =
        if 0 ≤ z then sgn m i.1 * (bZ i.1).repr
          ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j d0 m k).coeff z.toNat)) i.1) i.2 else 0 := hΦinr
  have hTθ' : ∀ i d0 m k, (((Tθ i).coeff d0).coeff m).coeff k =
      if (stride : ℤ) ∣ k then ((((finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
        frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1 i).coeff d0).coeff m).coeff
          (k / stride) else 0 := hTθ
  have hi := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨V,U,hVadm₀,_⟩ := (isTranslatedSliceCoordinateFamily_iff ..).mp hslice
  let F := (finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1
  have hhom := (finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW).1
  have hpF (a : K) (q : ↥lattice.2.1.1) (n : K →₀ ℕ)
      (hn : ((F a).coeff q).coeff n ≠ 0) :
      (TauCeti.oddDegree p n : ZMod 2) = p a := by
    by_contra hneq
    apply hn
    apply HahnSeries.ext
    funext l
    rw [HahnSeries.coeff_zero]
    apply hhom a q n l
    intro he
    exact hneq ((oddDegree_eq_of_weight p degV hV n _ l (degV a)
      (equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g q.val) he).trans (hV a))
  have hstride : stride = 2 := ite_eq_right hrn
  have hram := admissibleInverse_ramify p eW hen.1 hen.2 stride (by rw [hstride]; decide)
    F V Tθ Vθ hi.1 hi.2 hpF hTθ' hVadm₀ hVadm
  have hev (a q n l) (hl : (((Vθ a).coeff q).coeff n).coeff l ≠ 0) : (l : ZMod 2) = 0 := by
    rw [hram,hstride] at hl
    split at hl
    · rename_i hd
      exact ZMod.intCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr hd)
    contradiction
  obtain ⟨maps,word,hC,_,hcol⟩ := exists_kirwanSourceColumns X I r hr codimension g h ampleW
    bX bZ hUnitX hUnitZ bXt hbasis frame P A B C hc
  have hB := baseRootParity X I r hr codimension g ampleW h N frame.basis one frame.degree
    hOne frame.homogeneous P hP maps hC hrOdd
  have hZ := centerRootParity X I r hr codimension g ampleW h N frame.basis one frame.degree
    hOne frame.homogeneous P hP maps hC hrOdd
  have hA (a b q n l u) (hl : ((((Aθ a b).coeff q).coeff n).coeff l).coeff u ≠ 0) :
      (l : ZMod 2) = 0 := by
    have hne : A b q n l ≠ 0 := by
      intro he
      apply hl
      rw [hAθ,he]
      simp
    rw [(hcol b q n l).1] at hne
    obtain ⟨mu,_,_,hmu⟩ := finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hne
    dsimp only at hmu
    split at hmu
    · rename_i hd
      have hs : (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) = 2 * (r-1 : ℤ) := by
        unfold ramificationIndex
        rw [ite_eq_right (by simpa using hrn : ¬ Even (r : ℤ))]
        exact Int.toNat_of_nonneg (by omega)
      rw [hs] at hd
      exact ZMod.intCast_eq_zero_iff_even.mpr
        (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) hd))
    contradiction
  have hΦ (b q n l u) (hl : ((((Φθ i b).coeff q).coeff n).coeff l).coeff u ≠ 0) :
      (l : ZMod 2) = t i := by
    cases i with
    | inl a =>
      have hne : B b q n l ≠ 0 := by
        intro he
        apply hl
        rw [hΦinl,he]
        simp
      rw [(hcol b q n l).2.1] at hne
      obtain ⟨mu,_,_,hmu⟩ := finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hne
      exact ZMod.intCast_eq_zero_iff_even.mpr (hB _ _ _ _ mu hmu)
    | inr a =>
      obtain ⟨d0,j0,a⟩ := a
      have hne : C j0 b q n l ≠ 0 := by
        intro he
        apply hl
        rw [hΦinr j0 ⟨d0,a⟩,he]
        simp
      rw [(hcol b q n l).2.2 j0] at hne
      obtain ⟨mu,_,_,hmu⟩ := finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hne
      exact ZMod.intCast_eq_one_iff_odd.mpr (hZ j0 _ _ _ _ mu hmu)
  letI : DecidableEq K := LinearOrder.toDecidableEq
  have hdec : (fun (a b : K) => instDecidableEqSum a b) =
      fun (a b : K) => LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  rw [hdec] at hu hsub
  exact loopMatrix_ramified_sign p eW hen.1 hen.2 Vθ
    (fun a => ((isAdmissibleCoordinateInverse_iff ..).mp hVadm a).1) hev Aθ Φθ ΨW hu hsub
    i (t i) hA hΦ j (curve d) m k z (fun he => hn ((hproj i j d m k z).trans he))
end HodgeAtoms
