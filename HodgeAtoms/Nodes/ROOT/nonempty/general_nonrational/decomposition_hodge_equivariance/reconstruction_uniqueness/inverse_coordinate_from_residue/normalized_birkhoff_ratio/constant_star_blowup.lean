module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.def.iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.def.iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.def.iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_base_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.kirwan_center_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.def.iritani.effective_curve_energy
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.values_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_first_coefficient

public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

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

/-- Step 4 of the comparison, for the blowup at the generic point: for the constant input
`unit j`, the bulk quantum connection of the descendant solution of the blowup is the left
`a`-derivative of the `z⁻¹` coefficient, and the divisor connection is the cup product with the
divisor plus the weight times the `z⁻¹` coefficient. This is
`connection_constant_eq_firstCoefficient` instantiated at the descendant solution. The hypothesis
`hdesc` is the descendant fundamental solution of the blowup at the bulk point `gen`. -/
theorem blowup_constant_firstCoefficient
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hbXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L₀ := N₁[X.over] × ℤ
    let exponent' (d : effectiveNumericalCurveClasses Xt.structureMap) : L₀ :=
      ((ex.2.1 d).1, s * (ex.2.1 d).2 2)
    let dSlices : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let τ₀ (l : L₀) (m : K →₀ ℕ) : HY :=
      if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let unit (j : K) (l : L₀) (m : K →₀ ℕ) : Polynomial HY :=
      @ite _ (l = 0 ∧ m = 0)
        (@instDecidableAnd _ _ (Classical.propDecidable (l = 0))
          (@Finsupp.instDecidableEq.{0, 0} K ℕ _
            (fun a b => @LinearOrder.toDecidableEq.{0} K _ a b) instDecidableEqNat m 0))
        (Polynomial.C (bXt j)) 0
    ∀ (A : AddSubmonoid (L₀ × (K →₀ ℕ)))
    (hexpMem : ∀ d, (exponent' d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L₀ × (K →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ₀ l m = 0)
    (desc : Matrix K K Rpow),
    IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e exponent' (fun _ => 1) gen desc →
    ∀ {nY : ℕ} (cY : Module.Basis (Fin nY) ℂ HY) (dY : Fin nY → ℕ)
    (hbY : ∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x)
    (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
    (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY)
    (hInY : OrdinaryFundamentalSolutionInputs Xt BY corY),
    let colDesc (j : K) (l : L₀) (m : K →₀ ℕ) (z : ℤ) : HY :=
      if h : l.1 ∈ DX then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * dSlices i) *
        (if z ≤ 0 then
          (PowerSeries.coeff (-z).toNat (((desc i j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
          else 0)) • bXt i
      else 0
    ∀ (j : K),
    (∀ a l m, (bulkVPrime Xt deg exponent' (fun _ => 1) cY dY BY corY τ₀ (unit j) a l m).coeff 0 =
      fourierLeftBulkCoefficient deg a m • colDesc j l (m + Finsupp.single a 1) (-1)) ∧
    ∀ (η : L₀ →+ ℂ) (D : HY),
      (∀ (t : Fin nY) (d : effectiveNumericalCurveClasses Xt.structureMap) (P : Fin nY →₀ ℕ) (n : ℕ),
      ∑ i, cY.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (dY k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution BY cY (fun t' => decide (dY t' % 2 = 1)) corY (cY t)
          (decide (dY t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent' d) • genusZeroFundamentalSolution BY cY (fun t' => decide (dY t' % 2 = 1)) corY
          (cY t) (decide (dY t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution BY cY (fun t' => decide (dY t' % 2 = 1)) corY (cY t)
          (decide (dY t % 2 = 1)) d P n) →
      ∀ l m, (divisorVPrime Xt deg exponent' (fun _ => 1) cY dY BY corY η D τ₀ (unit j) l m).coeff 0 =
        η l • colDesc j l m (-1) + D * colDesc j l m 0 := by
  intro K IX DX e p deg S₀ Rpow Xt HY stride s ex L₀ exponent' dSlices gen τ₀ unit
    A hexpMem hAfinite hτsupp desc hdesc nY cY dY hbY BY corY hInY colDesc j
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff] at hdesc
  obtain ⟨δ_int, hHom_int, hsol⟩ := hdesc
  haveI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  haveI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  set push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom) with hpushdef
  set exceptional : _ →+ ℤ := degreeOnNumericalQuotient (Bl[X.over,I]).hom
    g.ordinaryCartier.toInvertibleSheaf.dual with hexcdef
  have hexp_eq : ∀ d : effectiveNumericalCurveClasses Xt.structureMap,
      exponent' d = (push d.val, s * exceptional d.val) := by
    intro d
    show ((ex.2.1 d).1, s * (ex.2.1 d).2 2) = (push d.val, s * exceptional d.val)
    rw [show ex.2.1 d = (push d.val, ![0, -exceptional d.val, exceptional d.val]) from
      masterFourierNovikovExponents_blowup_apply X I r hr codimension g d]
    rfl
  have hexp2 : ∀ d : effectiveNumericalCurveClasses Xt.structureMap,
      ex.2.1 d = (push d.val, ![0, -exceptional d.val, exceptional d.val]) :=
    fun d => masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
  have bla := blowupExponentFacts X I r hr codimension g
  have hex0 : exponent' 0 = 0 := by
    have hadd0 : ex.2.1 (0 + 0 : effectiveNumericalCurveClasses Xt.structureMap) =
        ex.2.1 0 + ex.2.1 0 := bla.1 0 0
    rw [add_zero] at hadd0
    have hzero : ex.2.1 0 = 0 := by
      have h2 := congrArg (fun v => v - ex.2.1 0) hadd0
      rw [sub_self, add_sub_cancel_right] at h2
      exact h2.symm
    show ((ex.2.1 (0 : effectiveNumericalCurveClasses Xt.structureMap)).1,
      s * (ex.2.1 (0 : effectiveNumericalCurveClasses Xt.structureMap)).2 2) = 0
    rw [hzero]
    refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
    exact mul_zero s
  have hs_pos : (0 : ℤ) < s := by
    show (0 : ℤ) < (if Even r then 1 else 2) * ((r : ℤ) - 1)
    have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr
    split_ifs <;> omega
  have hs : s ≠ 0 := ne_of_gt hs_pos
  have hexpAdd : ∀ d d' : effectiveNumericalCurveClasses Xt.structureMap,
      exponent' (d + d') = exponent' d + exponent' d' := by
    intro d d'
    show ((ex.2.1 (d + d')).1, s * (ex.2.1 (d + d')).2 2) =
      ((ex.2.1 d).1, s * (ex.2.1 d).2 2) + ((ex.2.1 d').1, s * (ex.2.1 d').2 2)
    rw [bla.1]
    refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
    show s * ((ex.2.1 d).2 2 + (ex.2.1 d').2 2) = s * (ex.2.1 d).2 2 + s * (ex.2.1 d').2 2
    exact mul_add s _ _
  have hFib : ∀ y, {d : effectiveNumericalCurveClasses Xt.structureMap | ex.2.1 d = y}.Finite :=
    bla.2.2.1
  have hexpFibFinite : ∀ x : L₀,
      {d : effectiveNumericalCurveClasses Xt.structureMap | exponent' d = x}.Finite := by
    intro ⟨x1, x2⟩
    by_cases hcase : ∃ t : ℤ, s * t = x2
    · rcases hcase with ⟨t, ht⟩
      refine Set.Finite.subset (hFib (x1, ![0, -t, t])) ?_
      intro d hd
      rw [Set.mem_setOf_eq] at hd ⊢
      have hd0 : (push d.val, s * exceptional d.val) = (x1, x2) := hexp_eq d ▸ hd
      obtain ⟨hpush, hExc⟩ := Prod.mk.injEq _ _ _ _ |>.mp hd0
      have hExcVal : exceptional d.val = t := by
        apply mul_left_cancel₀ hs
        rw [hExc, ht]
      rw [hexp2, hpush, hExcVal]
    · have hempty : {d : effectiveNumericalCurveClasses Xt.structureMap |
          exponent' d = (x1, x2)} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro d hd
        rw [Set.mem_setOf_eq] at hd
        have hd0 : (push d.val, s * exceptional d.val) = (x1, x2) := hexp_eq d ▸ hd
        obtain ⟨hpush, hExc⟩ := Prod.mk.injEq _ _ _ _ |>.mp hd0
        exact hcase ⟨exceptional d.val, hExc⟩
      rw [hempty]
      exact Set.finite_empty
  haveI : ConnectedSpace I.subscheme := inferInstance
  have hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1 :=
    (kirwanBasisImagesDimension X.over I r hr codimension g h).2
  have hb' : ∀ i, ∃ x, bXt i = DirectSum.of _ (dSlices i) x := by
    intro i
    rcases i with ⟨q, a⟩ | ⟨q, l, a⟩
    · rw [hbXt]
      exact ⟨_, finiteSliceKirwanClasses_inl_kirwan X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) q a⟩
    · rw [hbXt]
      exact ⟨_, finiteSliceKirwanClasses_inr_kirwan X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) hDim q l a⟩
  have hδ : δ_int = dSlices := by
    funext i
    obtain ⟨x, hx⟩ := hHom_int i
    obtain ⟨y, hy⟩ := hb' i
    by_contra hcontra
    have hcontra' : dSlices i ≠ δ_int i := fun h => hcontra h.symm
    have hbc : (bXt i) (dSlices i) = 0 := by
      rw [hx]
      exact DirectSum.of_eq_of_ne
        (β := fun n => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.of (ComplexPoint Xt.over)) n : Type _))
        (δ_int i) (dSlices i) x hcontra'
    have hbc2 : (bXt i) (dSlices i) = y := by
      rw [hy]
      exact DirectSum.of_eq_same
        (β := fun n => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.of (ComplexPoint Xt.over)) n : Type _))
        (dSlices i) y
    have hy0 : y = 0 := hbc2.symm.trans hbc
    have hb0 : bXt i = 0 := by rw [hy, hy0]; exact map_zero _
    exact Module.Basis.ne_zero bXt i hb0
  have hτ₀ : τ₀ = fun l m => if h : l.1 ∈ DX then
      ∑ a, (((gen a).coeff ⟨l.1, h⟩).coeff m).coeff l.2 • bXt a else 0 := by
    funext l m
    rcases l with ⟨l1, l2⟩
    dsimp only []
    show (if ((l1, l2) : L₀) = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0) =
      (if h : ((l1, l2) : L₀).1 ∈ DX then
        ∑ a, (((gen a).coeff ⟨((l1, l2) : L₀).1, h⟩).coeff m).coeff ((l1, l2) : L₀).2 • bXt a
        else 0)
    by_cases h10 : l1 = 0
    · by_cases h20 : l2 = 0
      · subst h10 h20
        rw [if_pos (show ((0, 0) : L₀) = 0 from rfl)]
        have hmem : ((0, 0) : L₀).1 ∈ DX := by change (0 : N₁[X.over]) ∈ DX; exact zero_mem _
        rw [dif_pos hmem]
        apply Finset.sum_congr rfl
        intro a _
        have h0DX : (⟨((0, 0) : L₀).1, hmem⟩ : DX) = 0 := rfl
        rw [h0DX, TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X]
        by_cases hm : m = Finsupp.single a 1
        · subst hm
          simp
        · simp [hm]
      · subst h10
        have hlne : ((0, l2) : L₀) ≠ 0 := by
          intro h
          have h' : ((0, l2) : L₀) = (0, 0) := h
          exact h20 (Prod.mk.injEq _ _ _ _ |>.mp h').2
        rw [if_neg hlne]
        by_cases hmem : ((0, l2) : L₀).1 ∈ DX
        · rw [dif_pos hmem]
          exact (Finset.sum_eq_zero fun a _ => by
            have h0DX : (⟨((0, l2) : L₀).1, hmem⟩ : DX) = 0 := rfl
            rw [h0DX, TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X]
            by_cases hm : m = Finsupp.single a 1
            · subst hm
              simp [h20]
            · simp [hm]).symm
        · rw [dif_neg hmem]
    · have hlne : ((l1, l2) : L₀) ≠ 0 := by
        intro h
        have h' : ((l1, l2) : L₀) = (0, 0) := h
        exact h10 (Prod.mk.injEq _ _ _ _ |>.mp h').1
      rw [if_neg hlne]
      by_cases hmem : ((l1, l2) : L₀).1 ∈ DX
      · rw [dif_pos hmem]
        exact (Finset.sum_eq_zero fun a _ => by
          have hne : (⟨((l1, l2) : L₀).1, hmem⟩ : DX) ≠ 0 := by
            intro hcontra
            exact h10 (congrArg Subtype.val hcontra)
          rw [TauCeti.NovikovSeries.coeff_single_of_ne hne]
          simp).symm
      · rw [dif_neg hmem]
  have hτ00 : τ₀ (0 : L₀) 0 = 0 := by
    show (if (0 : L₀) = 0 then ∑ a, if (0 : K →₀ ℕ) = Finsupp.single a 1 then bXt a else 0
      else 0) = 0
    rw [if_pos (show (0 : L₀) = 0 from rfl)]
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg (show ¬ ((0 : K →₀ ℕ) = Finsupp.single a 1) from fun h => by
      have h1 := (DFunLike.ext_iff.mp h) a
      simp at h1)]
  have hNatInt : ∀ n : ℕ, Odd n ↔ Odd ((n : ℤ)) := fun n =>
    ⟨fun ⟨k, hk⟩ => ⟨(k : ℤ), by omega⟩, fun ⟨k, hk⟩ => ⟨k.toNat, by omega⟩⟩
  have hEven2 : ∀ n k : ℕ, Odd (n + 2 * k) ↔ Odd n := by
    intro n k
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j - k, by omega⟩
    · rintro ⟨j, hj⟩
      exact ⟨j + k, by omega⟩
  have hparity : ∀ l m n, (τ₀ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    have hτ0 : τ₀ = fun l m => if l = 0 then
        ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0 := rfl
    intro l m n hn
    rw [hτ0] at hn
    dsimp only [] at hn
    by_cases hl : l = 0
    · rw [if_pos hl] at hn
      have hsum : ∀ s : Finset K,
          ((∑ a ∈ s, (if m = Finsupp.single a 1 then bXt a else 0) : HY) n) =
            ∑ a ∈ s, (if m = Finsupp.single a 1 then bXt a else 0) n := by
        intro s
        induction s using Finset.induction with
        | empty => simp [DirectSum.zero_apply]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
            DirectSum.add_apply, ih]
      rw [hsum] at hn
      obtain ⟨a, ha⟩ : ∃ a : K, (if m = Finsupp.single a 1 then bXt a else 0) n ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hn (Finset.sum_eq_zero fun a _ => hcon a)
      by_cases hm : m = Finsupp.single a 1
      · rw [if_pos hm] at ha
        have hncomp : n = dSlices a := by
          by_contra hne
          apply ha
          rw [hbXt a]
          exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
            a n hne
        rw [hncomp, hm]
        have hsum1 : (Finsupp.single a 1).sum (fun j (k : ℕ) => (k : ℤ) * deg j) = deg a := by
          rw [Finsupp.sum_single_index (show (↑(0 : ℕ) : ℤ) * deg a = 0 by simp)]
          simp
        rw [hsum1]
        cases a with
        | inl p =>
          obtain ⟨q, a'⟩ := p
          show Odd (dSlices (Sum.inl ⟨q, a'⟩)) ↔ Odd (deg (Sum.inl ⟨q, a'⟩))
          show Odd q ↔ Odd ((q : ℤ))
          exact hNatInt q
        | inr p =>
          obtain ⟨q, l, i'⟩ := p
          show Odd (dSlices (Sum.inr ⟨q, l, i'⟩)) ↔ Odd (deg (Sum.inr ⟨q, l, i'⟩))
          show Odd (2 * l.val + q + 2) ↔ Odd ((q : ℤ))
          have h2 : 2 * l.val + q + 2 = q + 2 * (l.val + 1) := by omega
          rw [h2, hEven2]
          exact hNatInt q
      · rw [if_neg hm] at ha
        exact absurd ha (not_not_intro (DirectSum.zero_apply n))
    · rw [if_neg hl] at hn
      exact absurd hn (not_not_intro (DirectSum.zero_apply n))
  have hex0 : exponent' 0 = 0 := by
    rw [hexp_eq 0]
    apply Prod.ext
    · exact map_zero push
    · have hc : exceptional ((0 : effectiveNumericalCurveClasses Xt.structureMap).val) = 0 :=
        map_zero exceptional
      rw [hc, mul_zero]
      rfl
  have hch0 : (fun _ => 1 : effectiveNumericalCurveClasses Xt.structureMap → ℂ) 0 = 1 := rfl
  have h1 : ∀ d d' : effectiveNumericalCurveClasses Xt.structureMap, (1 : ℂ) = 1 * 1 :=
    fun _ _ => (mul_one 1).symm
  haveI : Nonempty K := ⟨Sum.inl ⟨0, hUnitX.choose⟩⟩
  haveI : IsProper (Xt.over.left ↘ Spec (.of Complex)) := inferInstanceAs (IsProper Xt.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim ↥Xt.over.left)
      (Xt.over.left ↘ Spec (.of Complex)) := SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  obtain ⟨hbulk, hdiv⟩ :=
    connection_constant_eq_firstCoefficient Xt
      deg exponent' (fun _ => 1) A τ₀
      h1 hexpAdd hexpFibFinite hexpMem hAfinite hτsupp hτ00 hparity
      cY dY hbY BY corY hInY hex0 hch0
      bXt δ_int hHom_int colDesc
      (fun i => by
        have hsi := hsol i
        rw [hδ] at hsi
        convert hsi using 1 <;>
          first
            | rfl
            | exact hτ₀
            | exact hτ₀.symm
            | (funext l m
               by_cases hl : l = 0 ∧ m = 0 <;> simp only [hl, ↓reduceIte]))
      j
  exact ⟨hbulk, hdiv⟩

end HodgeAtoms
