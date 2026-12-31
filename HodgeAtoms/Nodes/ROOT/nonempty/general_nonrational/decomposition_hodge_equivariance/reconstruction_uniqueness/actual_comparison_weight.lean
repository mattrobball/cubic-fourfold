module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.comparison_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_homogeneous_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_series_homogeneous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_homogeneous_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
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

/-- The Fourier comparison of the reconstruction input is homogeneous: from the degrees of the slice
classes to the degrees of the base classes and of the shifted center classes, with the bulk
variables in the weights of the slice classes. -/
theorem iritaniActualComparison_weight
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
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degV : K → ℤ := Sum.elim (fun i => i.1)
      (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
    let degE : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + r)
    let wt (w : K → ℤ) (d : DX) (m : K →₀ ℕ) (k z : ℤ) :=
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - w i)) +
        (if Even r then -2 else -1) * k + 2 * z
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ coords Ψ M, actual coords Ψ M →
    ∀ i j d m k z, coef (Ψ i j) d m k z ≠ 0 → wt degV d m k z = degV j - degE i := by
  intro K DX e p R ux uz coef lattice degV degE wt actual hbasis coords Ψ M hactual i j d m k z hne
  obtain ⟨curve, hcurve, -, ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, hTθ, hVadm, hAθ, hΦinl, hΦinr,
    hu, hsub, hproj⟩, -⟩ :=
    (iritaniReconstructionInputSeries_def X I r hr codimension g
      ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  -- the unpacked coefficient formulas, in explicit form
  let stride : ℕ := if Even r then 1 else 2
  have hstrideEZ : (stride : ℤ) = if Even r then (1 : ℤ) else 2 := by
    by_cases hrr : Even r <;> simp [stride, hrr]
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
  -- local names for the parity of the Laurent exponent and the slice degree
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hslice : ∀ α : K, sliceDeg α = degV α := fun α => by cases α <;> rfl
  -- the comparison columns are homogeneous in the slice degrees
  have hi := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  have hw := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  have hmaps : ∀ (α : K) (d0 : ↥lattice.2.1.1) (n : K →₀ ℕ) (k' : ℤ),
      lattice.1.2.2.2 d0.val - 2 * k' + n.sum (fun α0 e0 => (e0 : ℤ) * (2 - sliceDeg α0)) ≠
        2 - sliceDeg α →
      ((((finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
          frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1 α).coeff d0).coeff n).coeff
            k' = 0 := hw.1
  letI : DecidableEq K := LinearOrder.toDecidableEq
  -- the matrix hypotheses transported from the reconstruction-input-series API carry the
  -- `Sum` decidability instance baked in at that module; here we use the `LinearOrder`
  -- instance everywhere, so rewrite the transported ones.
  have hdec : (fun (a b : K) => instDecidableEqSum a b) =
      fun (a b : K) => LinearOrder.toDecidableEq a b := by
    funext a b
    exact Subsingleton.elim _ _
  have hT0 : ∀ a : K, ((Tθ a).coeff 0).coeff 0 = 0 := by
    intro a
    refine HahnSeries.ext (funext fun k => ?_)
    have h1 : (((finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
        frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1 a).coeff 0).coeff 0 = 0 := hi.1 a
    rw [hTθ' a 0 0 k]
    by_cases hdvd : (stride : ℤ) ∣ k
    · rw [if_pos hdvd, h1, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
    · rw [if_neg hdvd, HahnSeries.coeff_zero]
  have hT1 : ∀ a b : K, ((Tθ a).coeff 0).coeff (Finsupp.single b 1) =
      @ite _ (a = b) (LinearOrder.toDecidableEq a b) (1 : LaurentSeries ℂ) 0 := by
    intro a b
    have h2 : (((finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
        frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1 a).coeff 0).coeff
          (Finsupp.single b 1) =
          @ite _ (a = b) (LinearOrder.toDecidableEq a b) (1 : LaurentSeries ℂ) 0 := hi.2 a b
    have hstridepos : (0 : ℤ) < (stride : ℤ) := by
      show (0 : ℤ) < ((if Even r then 1 else 2 : ℕ) : ℤ)
      split
      · exact_mod_cast Nat.one_pos
      · exact_mod_cast (by omega)
    have hstridene : (stride : ℤ) ≠ 0 := ne_of_gt hstridepos
    refine HahnSeries.ext (funext fun k => ?_)
    rw [hTθ' a 0 (Finsupp.single b 1) k]
    by_cases hdvd : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdvd, h2]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, HahnSeries.coeff_one]
        by_cases hk : k = 0
        · subst hk
          simp [Int.zero_ediv]
        · obtain ⟨c, hc⟩ := hdvd
          have hc0 : c ≠ 0 := by
            rintro rfl
            exact hk (by rw [hc, mul_zero])
          rw [hc, Int.mul_ediv_cancel_left c hstridene, if_neg hc0, HahnSeries.coeff_one,
            if_neg (mul_ne_zero hstridene hc0)]
      · rw [ite_eq_right hab, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
    · have hk0 : k ≠ 0 := by rintro rfl; exact hdvd (dvd_zero _)
      rw [ite_eq_right hdvd]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, HahnSeries.coeff_one, if_neg hk0]
      · rw [ite_eq_right hab, HahnSeries.coeff_zero]
  -- the loop weight data
  let gr := lattice.1.2.2.2.comp (AddSubmonoid.subtype lattice.2.1.1)
  let du : ℤ := if Even r then -2 else -1
  have hgrD (d0 : ↥lattice.2.1.1) : gr d0 = lattice.1.2.2.2 d0.val := rfl
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum (fun j a => (a : ℤ) * (2 - degV j))
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let degF : ↥lattice.2.1.1 × (K →₀ ℕ) →+ ℤ := gr.coprod bulk
  have hdegf (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) :
      degF (d0, m) = gr d0 + m.sum (fun a b => (b : ℤ) * (2 - degV a)) := rfl
  have hdegf0 (a : K) : degF (0, Finsupp.single a 1) = 2 - degV a := by
    rw [hdegf, map_zero, zero_add, Finsupp.sum_single_index (by simp)]
    simp
  let G : ℤ → AddSubgroup (LaurentSeries ℂ) := fun m =>
    { carrier := {x | ∀ k : ℤ, x.coeff k ≠ 0 → du * k = m}
      zero_mem' := fun k hk => absurd rfl hk
      add_mem' := fun {x y} hx hy k hk => by
        by_cases h : x.coeff k = 0
        · exact hy k fun h1 => hk (by rw [HahnSeries.coeff_add, h, h1, add_zero])
        · exact hx k h
      neg_mem' := fun {x} hx k hk =>
        hx k fun h => hk (by rw [HahnSeries.coeff_neg, h, neg_zero]) }
  have hGmul : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
    intro i j a b ha hb k hk
    rw [HahnSeries.coeff_mul] at hk
    obtain ⟨p0, hp0, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have h1 := ha p0.1 (left_ne_zero_of_mul hne0)
    have h2 := hb p0.2 (right_ne_zero_of_mul hne0)
    have h3 := (Finset.mem_antidiagonal.mp hp0).2.2
    rw [← h3, mul_add, h1, h2]
  have hG1 : (1 : LaurentSeries ℂ) ∈ G 0 := by
    intro k hk
    by_cases h : k = 0
    · rw [h, mul_zero]
    · exact absurd (HahnSeries.coeff_one.trans (ite_eq_right h)) hk
  have hsumS (m : K →₀ ℕ) : m.sum (fun α0 e0 => (e0 : ℤ) * (2 - sliceDeg α0)) =
      m.sum (fun a' b => (b : ℤ) * (2 - degV a')) :=
    Finsupp.sum_congr fun α e0 => by rw [hslice α]
  -- Tθ is homogeneous for the loop weight
  have hcore : ∀ (a : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) (k : ℤ),
      (stride : ℤ) ∣ k →
      ((((finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
          frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW).1 a).coeff d0).coeff m).coeff
            (k / (stride : ℤ)) ≠ 0 →
      gr d0 + du * k + m.sum (fun a' b => (b : ℤ) * (2 - degV a')) = 2 - degV a := by
    intro a d0 m k hdvd hmapsC
    obtain ⟨c, hc0⟩ := hdvd
    have hstride0 : (0 : ℤ) < (stride : ℤ) := by
      show (0 : ℤ) < ((if Even r then 1 else 2 : ℕ) : ℤ)
      split
      · exact_mod_cast Nat.one_pos
      · exact_mod_cast (by omega)
    have hdiv : k / (stride : ℤ) = c := by
      rw [hc0]; exact Int.mul_ediv_cancel_left c (ne_of_gt hstride0)
    have hneq : lattice.1.2.2.2 d0.val - 2 * (k / (stride : ℤ)) +
        m.sum (fun α0 e0 => (e0 : ℤ) * (2 - sliceDeg α0)) = 2 - sliceDeg a := by
      by_contra hnl
      exact hmapsC (hmaps a d0 m (k / (stride : ℤ)) hnl)
    rw [hdiv, hsumS m, hslice a] at hneq
    rw [← hgrD d0] at hneq
    by_cases hrr : Even r
    · have hdu' : du = -2 := by show (if Even r then (-2 : ℤ) else -1) = -2; rw [if_pos hrr]
      have hstride1 : (stride : ℤ) = 1 := by rw [hstrideEZ, if_pos hrr]
      rw [hstride1, one_mul] at hc0
      rw [hdu', hc0]
      linarith
    · have hdu' : du = -1 := by show (if Even r then (-2 : ℤ) else -1) = -1; rw [if_neg hrr]
      have hstride2 : (stride : ℤ) = 2 := by rw [hstrideEZ, if_neg hrr]
      rw [hstride2] at hc0
      rw [hdu', hc0]
      linarith
  have hTG : ∀ (a : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ),
      ((Tθ a).coeff d0).coeff m ∈ G (degF (0, Finsupp.single a 1) - degF (d0, m)) := by
    intro a d0 m k hk
    rw [hTθ' a d0 m k] at hk
    by_cases hdvd : (stride : ℤ) ∣ k
    · rw [if_pos hdvd] at hk
      have hc1 := hcore a d0 m k hdvd hk
      rw [hdegf0 a, hdegf d0 m]
      linarith
    · rw [if_neg hdvd] at hk
      exact absurd hk (by simp)
  have hout : ∀ (a : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ),
      ((TauCeti.NovikovSeries.single (N := eW) (0 : ↥lattice.2.1.1)
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)).coeff d0).coeff m ∈
        G (degF (0, Finsupp.single a 1) - degF (d0, m)) := by
    intro a d0 m k hk
    by_cases hd : d0 = 0
    · subst hd
      by_cases hm : m = Finsupp.single a 1
      · subst hm
        rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X_same] at hk
        have hk0 : k = 0 := by
          by_contra hn
          exact hk (by rw [HahnSeries.coeff_one]; exact if_neg hn)
        rw [hk0, mul_zero, sub_self]
      · rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X_ne hm] at hk
        exact absurd hk (by simp)
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd] at hk
      exact absurd hk (by simp)
  have hViff := (isAdmissibleCoordinateInverse_iff p eW Tθ Vθ).mp hVadm
  have hVmem : ∀ (a : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ),
      ((Vθ a).coeff d0).coeff m ∈ G (degF (0, Finsupp.single a 1) - degF (d0, m)) := by
    intro a d0 m
    exact novikovSuperSubstitution_homogeneous_of_out hen.1 hen.2 hGmul degF hG1 hT0 hT1 hTG (hout a)
      (hViff a).2.2 d0 m
  have hF0 : ∀ i : K, ((Vθ i).coeff 0).coeff 0 = 0 := fun i => (hViff i).1
  have hFd : ∀ (i : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) (k : ℤ),
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) ≠ 2 - degV i →
        (((Vθ i).coeff d0).coeff m).coeff k = 0 := by
    intro i d0 m k hne2
    by_contra hk
    have hmem := hVmem i d0 m k hk
    rw [hdegf0 i, hdegf d0 m] at hmem
    exact absurd (by linarith : gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) =
      2 - degV i) hne2
  -- the comparison columns are homogeneous in the loop weight
  have hcw := IritaniFiniteSliceComparisonColumns.weight X I r hr codimension g ampleW h bX bZ
    hUnitX hUnitZ frame P A B C hc
  let degN : K → ℕ := Sum.elim (fun i : Σ q, ιX q => i.1)
    (fun i : Σ q, Fin (r - 1) × ιZ q => 2 * i.2.1.val + i.1 + 2)
  have hE : ∀ i0 : K, ((degN i0 : ℕ) : ℤ) = degV i0 := by
    rintro (i | i)
    · rfl
    · show ((2 * i.2.1.val + i.1 + 2 : ℕ) : ℤ) = (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2
      push_cast; ring
  have hcastN (a : K) : ((degN a : ℕ) : ℤ) = degV a := hE a
  have hsumN (m : K →₀ ℕ) : m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) =
      m.sum (fun i a => (a : ℤ) * (2 - degV i)) :=
    Finsupp.sum_congr fun i a => by rw [hcastN i]
  have hEven : (if Even (r : ℤ) then (-2 : ℤ) else -1) = if Even r then -2 else -1 := by
    by_cases hrr : Even r
    · rw [if_pos hrr, if_pos (by exact_mod_cast hrr)]
    · rw [if_neg hrr, if_neg (by exact_mod_cast hrr)]
  have hAθW : ∀ (i0 j0 : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) (k z : ℤ),
      ((((Aθ i0 j0).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z = degV j0 - degV i0 := by
    intro i0 j0 d0 m k z hne'
    rw [hAθ i0 j0 d0 m k z] at hne'
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hne'
      have hrepr : bXt.repr ((A j0 d0 m k).coeff z.toNat) i0 ≠ 0 := by
        intro hzero
        refine hne' ?_
        rw [hzero, mul_zero]
      have hv := directSum_component_ne_zero_of_repr_ne_zero bXt
        (Sum.elim (fun i : Σ q, ιX q => i.1)
          (fun i : Σ q, Fin (r - 1) × ιZ q => 2 * i.2.1.val + i.1 + 2))
        (fun β q hq => (congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint
          (smoothCenterBlowupVariety X I r hr codimension).over) ℂ => x q) (hbasis β)).trans
            (finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ ux uz β q hq))
        _ i0 hrepr
      have hAf : lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((degN i0 : ℕ) : ℤ) = (degN j0 : ℤ) := by
        have h0 := ((hcw j0 d0 m k z.toNat (degN i0)).1 hv).2
        change lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((degN i0 : ℕ) : ℤ) = (degN j0 : ℤ) at h0
        exact h0
      rw [hsumN m, hEven, show ((z.toNat : ℤ)) = z from Int.toNat_of_nonneg hz, hE i0, hcastN j0,
        mul_comm k (if Even r then -2 else -1),
        ← show du = if Even r then -2 else -1 from rfl] at hAf
      rw [← hgrD d0] at hAf
      show gr d0 + du * k +
          m.sum (fun i a => (a : ℤ) * (2 - degV i)) + 2 * z = degV j0 - degV i0
      linarith
    · rw [if_neg hz] at hne'
      exact absurd hne' (fun h => h rfl)
  have hΦinlW : ∀ (i0 : Σ q, ιX q) (j0 : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) (k z : ℤ),
      ((((Φθ (.inl i0) j0).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z = degV j0 - (i0.1 : ℤ) := by
    intro i0 j0 d0 m k z hne'
    rw [hΦinl i0 j0 d0 m k z] at hne'
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hne'
      have hrepr : (bX i0.1).repr (((B j0 d0 m k).coeff z.toNat) i0.1) i0.2 ≠ 0 := by
        intro hzero
        refine hne' ?_
        rw [hzero, mul_zero]
      have hw0 : ((B j0 d0 m k).coeff z.toNat) i0.1 ≠ 0 := by
        intro h0
        exact hrepr (by rw [h0, map_zero, Finsupp.zero_apply])
      have hBf : lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((i0.1 : ℕ) : ℤ) = (degN j0 : ℤ) := by
        have h0 := ((hcw j0 d0 m k z.toNat i0.1).2.1 hw0).2
        change lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((i0.1 : ℕ) : ℤ) = (degN j0 : ℤ) at h0
        exact h0
      rw [hsumN m, hEven, show ((z.toNat : ℤ)) = z from Int.toNat_of_nonneg hz, hcastN j0,
        mul_comm k (if Even r then -2 else -1),
        ← show du = if Even r then -2 else -1 from rfl] at hBf
      rw [← hgrD d0] at hBf
      show gr d0 + du * k +
          m.sum (fun i a => (a : ℤ) * (2 - degV i)) + 2 * z = degV j0 - (i0.1 : ℤ)
      linarith
    · rw [if_neg hz] at hne'
      exact absurd hne' (fun h => h rfl)
  have hΦinrW : ∀ (l0 : Fin (r - 1)) (i0 : Σ q, ιZ q) (j0 : K) (d0 : ↥lattice.2.1.1)
      (m : K →₀ ℕ) (k z : ℤ),
      ((((Φθ (.inr ⟨i0.1, l0, i0.2⟩) j0).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z =
        degV j0 - ((i0.1 : ℤ) + r) := by
    intro l0 i0 j0 d0 m k z hne'
    rw [hΦinr l0 i0 j0 d0 m k z] at hne'
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hne'
      let feature := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        ((C l0 j0 d0 m k).coeff z.toNat)
      have hrepr : (bZ i0.1).repr (feature i0.1) i0.2 ≠ 0 := by
        intro hzero
        refine hne' ?_
        rw [hzero, mul_zero]
      have hv0 : feature i0.1 ≠ 0 := by
        intro h0
        exact hrepr (by rw [h0, map_zero, Finsupp.zero_apply])
      have hpull {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
          (u : OrdinaryCohomologyRing B ℂ) (q : ℕ) :
          (ordinaryCohomologyPullback ℂ f u) q =
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom f) q).hom (u q) := by
        have hToLin : (ordinaryCohomologyPullback ℂ f).toLinearMap =
            DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
              (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) n).hom) := by
          apply DirectSum.linearMap_ext
          intro n
          apply LinearMap.ext
          intro a
          let H (T : Type) [TopologicalSpace T] (r : ℕ) : Type :=
            (TopCat.of T).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r
          let pull (r : ℕ) : H B r →ₗ[ℂ] H A r :=
            (TopCat.singularCohomologyMap (TopCat.ofHom f) r).hom
          change (ordinaryCohomologyPullback ℂ f) (DirectSum.lof ℂ ℕ (H B) n a) =
            DirectSum.lmap pull (DirectSum.lof ℂ ℕ (H B) n a)
          rw [DirectSum.lmap_lof]
          unfold ordinaryCohomologyPullback
          rw [DirectSum.toAlgebra_apply]
          exact DirectSum.toSemiring_of
            (fun r => ((DirectSum.lof ℂ ℕ (H A) r).comp (pull r)).toAddMonoidHom) _ _ n a
        change ((ordinaryCohomologyPullback ℂ f).toLinearMap u) q = _
        rw [hToLin]
        rfl
      have hu0 : ((C l0 j0 d0 m k).coeff z.toNat) i0.1 ≠ 0 := by
        intro h0
        apply hv0
        show (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l0 j0 d0 m k).coeff z.toNat)) i0.1 = 0
        rw [hpull (Point.continuousMap cn.2.1.inv) ((C l0 j0 d0 m k).coeff z.toNat) i0.1, h0,
          map_zero]
      have hCf : lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((i0.1 : ℕ) : ℤ) = (degN j0 : ℤ) - r := by
        have h0 := ((hcw j0 d0 m k z.toNat i0.1).2.2 l0 hu0).2
        change lattice.1.2.2.2 d0.val + k * (if Even (r : ℤ) then -2 else -1) +
          m.sum (fun i a => (a : ℤ) * (2 - (degN i : ℤ))) + 2 * (z.toNat : ℤ) +
            ((i0.1 : ℕ) : ℤ) = (degN j0 : ℤ) - (r : ℤ) at h0
        exact h0
      rw [hsumN m, hEven, show ((z.toNat : ℤ)) = z from Int.toNat_of_nonneg hz, hcastN j0,
        mul_comm k (if Even r then -2 else -1),
        ← show du = if Even r then -2 else -1 from rfl] at hCf
      rw [← hgrD d0] at hCf
      show gr d0 + du * k +
          m.sum (fun i a => (a : ℤ) * (2 - degV i)) + 2 * z = degV j0 - ((i0.1 : ℤ) + r)
      linarith
    · rw [if_neg hz] at hne'
      exact absurd hne' (fun h => h rfl)
  have hΦW : ∀ (i0 j0 : K) (d0 : ↥lattice.2.1.1) (m : K →₀ ℕ) (k z : ℤ),
      ((((Φθ i0 j0).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun i a => (a : ℤ) * (2 - degV i)) + 2 * z = degV j0 - degE i0 := by
    rintro (i0 | ⟨q0, l0, iZ⟩) j0 d0 m k z hne'
    · exact hΦinlW i0 j0 d0 m k z hne'
    · exact hΦinrW l0 ⟨q0, iZ⟩ j0 d0 m k z hne'
  rw [hdec] at hu hsub
  have hAinv : ∀ i j d0 m k z,
      ((((Ring.inverse Aθ i j).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z = degV j - degV i :=
    loopSeries_homogeneous_matrix_inverse p eW gr du 2 (fun a => 2 - degV a)
      (s := degV) (t := degV) Aθ hu hAθW
  have hPmat : ∀ i j d0 m k z,
      (((((Φθ * Ring.inverse Aθ) i j).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z = degV j - degE i :=
    loopSeries_homogeneous_matrix_mul p eW gr du 2 (fun a => 2 - degV a) rfl Φθ
      (Ring.inverse Aθ) hΦW hAinv
  have hΨW : ∀ i j d0 m k z,
      ((((ΨW i j).coeff d0).coeff m).coeff k).coeff z ≠ 0 →
      gr d0 + du * k + m.sum (fun a b => (b : ℤ) * (2 - degV a)) + 2 * z = degV j - degE i :=
    loopBulkSubstitution_homogeneous_matrix p eW hen.1 hen.2 gr du 2 (fun a => 2 - degV a)
      Vθ hF0 hFd (Φθ * Ring.inverse Aθ) ΨW hsub hPmat
  have hnw : ((((ΨW i j).coeff (curve d)).coeff m).coeff k).coeff z ≠ 0 := by
    show ((fun a d' m' k' z' => (((a.coeff d').coeff m').coeff k').coeff z') (ΨW i j)
      (curve d) m k z) ≠ 0
    rw [← hproj i j d m k z]
    exact hne
  have hfin := hΨW i j (curve d) m k z hnw
  have hgrE : gr (curve d) = lattice.1.2.2.2 (d.val, 0) := by
    show lattice.1.2.2.2 (curve d).val = lattice.1.2.2.2 (d.val, 0)
    rw [hcurve d]
  rw [hgrE] at hfin
  rw [show du = if Even r then -2 else -1 from rfl] at hfin
  show lattice.1.2.2.2 (d.val, 0) + m.sum (fun i a => (a : ℤ) * (2 - degV i)) +
      (if Even r then -2 else -1) * k + 2 * z = degV j - degE i
  linarith

end HodgeAtoms

