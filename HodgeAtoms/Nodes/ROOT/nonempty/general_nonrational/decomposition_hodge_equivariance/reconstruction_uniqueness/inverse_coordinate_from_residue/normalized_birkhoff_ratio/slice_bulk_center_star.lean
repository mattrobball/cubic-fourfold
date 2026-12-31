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
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.point_order
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.def.iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_translated_block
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

/-- Translating each scalar coordinate by two constant Laurent monomials
adds the corresponding vector terms at the two specified exponents. -/
theorem translated_point_branch_shift
    {Λ K I H : Type} [AddCommGroup Λ] [DecidableEq Λ] [LinearOrder K] [DecidableEq K] [Fintype I]
    [AddCommGroup H] [Module ℂ H]
    (D : AddSubmonoid Λ) (e : D →+ ℝ) (p : K → ZMod 2)
    (b : Module.Basis I ℂ H) (x : I → 𝒮(p,e,LaurentSeries ℂ))
    (v y : H) (s : ℤ) (a : ℂ) :
    let scalar (z : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ z)
    let c (i : I) := ((x i).coeff 0).coeff 0
    let u (i : I) := x i - scalar (c i) + scalar (c i +
      HahnSeries.single s (a * b.repr v i) - HahnSeries.single 0 (b.repr y i))
    ∀ (l : Λ × ℤ) (m : K →₀ ℕ),
      (∑ i, (if hl : l.1 ∈ D then (((x i).coeff ⟨l.1,hl⟩).coeff m).coeff l.2 else 0) • b i) +
        (if l = (0,s) ∧ m = 0 then a • v else 0) -
        (if l = 0 ∧ m = 0 then y else 0) =
      if hl : l.1 ∈ D then ∑ i, ((((u i).coeff ⟨l.1,hl⟩).coeff m).coeff l.2) • b i else 0 := by
  intro scalar c u l m
  obtain ⟨d,k⟩ := l
  by_cases h0 : d = 0 ∧ m = 0
  · obtain ⟨rfl,rfl⟩ := h0
    have hmem : (0 : Λ) ∈ D := D.zero_mem
    apply b.repr.injective
    ext i
    simp only [dite_eq_left hmem, show (⟨0,hmem⟩ : D) = 0 from rfl, map_sub,map_add,
      Finsupp.sub_apply,Finsupp.add_apply,Module.Basis.repr_sum_self]
    have hu : ((u i).coeff 0).coeff 0 = c i +
        HahnSeries.single s (a * b.repr v i) - HahnSeries.single 0 (b.repr y i) := by
      unfold u scalar
      rw [TauCeti.NovikovSeries.coeff_add,TauCeti.NovikovSeries.coeff_sub,
        TauCeti.SuperMvPowerSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_sub,
        TauCeti.NovikovSeries.coeff_single_same,TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_zero_C,TauCeti.SuperMvPowerSeries.coeff_zero_C,
        show ((x i).coeff 0).coeff 0 = c i from rfl,sub_self,zero_add]
    rw [hu,HahnSeries.coeff_sub,HahnSeries.coeff_add,HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    have hpair (t : ℤ) : ((0 : Λ),k) = (0,t) ↔ k = t := by simp
    by_cases hk : k = s <;> by_cases hz : k = 0 <;>
      simp [show (0 : Λ × ℤ) = (0,0) from rfl,hpair,hk,hz,c] <;> split <;> simp
  have h₁ : ¬ ((d,k) = (0,s) ∧ m = 0) := fun h => h0 ⟨congrArg Prod.fst h.1,h.2⟩
  have h₂ : ¬ ((d,k) = (0 : Λ × ℤ) ∧ m = 0) := fun h => h0 ⟨congrArg Prod.fst h.1,h.2⟩
  rw [ite_eq_right h₁,ite_eq_right h₂,add_zero,sub_zero]
  by_cases h : d ∈ D
  · simp only [dite_eq_left h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz (x : LaurentSeries ℂ) : ((scalar x).coeff ⟨d,h⟩).coeff m = 0 := by
      unfold scalar
      by_cases hd : d = 0
      · subst d
        rw [show (⟨0,h⟩ : D) = 0 from rfl,TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero (fun he => h0 ⟨rfl,he⟩)]
      rw [TauCeti.NovikovSeries.coeff_single_of_ne (fun he => hd (congrArg Subtype.val he)),
        TauCeti.SuperMvPowerSeries.coeff_zero]
    unfold u
    rw [TauCeti.NovikovSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_add,hz,add_zero,
      TauCeti.NovikovSeries.coeff_sub,TauCeti.SuperMvPowerSeries.coeff_sub,hz,sub_zero]
  · simp [h]

/-- The center curve exponent has finite fibers over base degrees and
reflects zero. The exponent is additive and the branch character multiplicative. -/
theorem slice_center_exponent_facts
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let cn := masterCenterNormalData X I r hr codimension
    let DX := effectiveNumericalCurveClasses X.structureMap
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let strideN : ℕ := if Even r then 1 else 2
    let exZ (j : Fin (r - 1)) :
      effectiveNumericalCurveClasses (cn.1).structureMap →
        (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)) × ℤ :=
      fun d => ((ex.2.2 d).1.1, ((strideN : ℕ) : ℤ) * (ex.2.2 d).2)
    let charZ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap) : ℂ :=
      Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))
    (∀ j d, (exZ j d).1 ∈ DX) ∧
    (∀ j x, {d | (exZ j d).1 = x}.Finite) ∧
    (∀ j d d', exZ j (d+d') = exZ j d + exZ j d') ∧
    (∀ j, exZ j 0 = 0) ∧ (∀ j d, (exZ j d).1 = 0 → d = 0) ∧
    (∀ j d d', charZ j (d+d') = charZ j d * charZ j d') ∧
    (∀ j, charZ j 0 = 1) := by
  intro cn DX ex strideN exZ charZ
  let incl : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  have hCI : IsClosedImmersion incl := by
    dsimp only [incl]
    infer_instance
  have hcomm : incl ≫ X.structureMap = cn.1.structureMap := by
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  have hexpD_center : ∀ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap),
      (exZ j d).1 ∈ DX := by
    intro j d
    have hf := congrArg Prod.fst
      (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
    dsimp only [exZ]
    rw [hf]
    exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
      incl hcomm d).property
  have hexp_center : ∀ (j : Fin (r - 1)),
      ∀ x : (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)),
        {d : effectiveNumericalCurveClasses (cn.1).structureMap | (exZ j d).1 = x}.Finite := by
    intro j x
    by_cases hx : ∃ d : effectiveNumericalCurveClasses (cn.1).structureMap,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d).val = x
    · obtain ⟨d0, hd0⟩ := hx
      refine (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.finitePushforwardFibers
        incl hcomm
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d0)).subset ?_
      intro d hd
      simp only [Set.mem_ofPred_eq] at hd ⊢
      have hf := congrArg Prod.fst
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
      have hpd : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d).val = x := by
        dsimp only [exZ] at hd
        rw [hf] at hd
        exact hd
      exact Subtype.ext (hpd.trans hd0.symm)
    · have hset : {d : effectiveNumericalCurveClasses (cn.1).structureMap |
          (exZ j d).1 = x} = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hd
        apply hx
        refine ⟨d, ?_⟩
        have hf := congrArg Prod.fst
          (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
        dsimp only [exZ] at hd
        rw [hf] at hd
        exact hd
      rw [hset]
      exact Set.finite_empty
  have hexpAdd_center : ∀ (j : Fin (r - 1))
      (d d' : effectiveNumericalCurveClasses (cn.1).structureMap),
      exZ j (d + d') = exZ j d + exZ j d' := by
    intro j d d'
    have h := masterFourierNovikovExponents_center_add X I r hr codimension g d d'
    dsimp only [exZ]
    apply Prod.ext
    · exact congrArg (fun p => p.1.1) h
    · rw [Prod.snd_add]
      rw [congrArg (fun p => p.2) h]
      exact mul_add _ _ _
  have h00_center : ∀ (j : Fin (r - 1)),
      exZ j 0 = 0 := by
    intro j
    have h := (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
    dsimp only [exZ]
    apply Prod.ext
    · exact congrArg (fun p => p.1.1) h
    · rw [congrArg (fun p => p.2) h]
      simp
  have h0_center : ∀ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap),
      (exZ j d).1 = 0 → d = 0 := by
    intro j d hd
    have hf := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
    dsimp only [exZ] at hd
    have h1 : (ex.2.2 d).1 = 0 := by
      apply Prod.ext
      · exact hd
      · rw [congrArg (fun p => p.2) hf]
        rfl
    exact (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 d h1
  have hcharAdd_center : ∀ (j : Fin (r - 1))
      (d d' : effectiveNumericalCurveClasses (cn.1).structureMap),
      charZ j (d + d') = charZ j d * charZ j d' := by
    intro j d d'
    have h := congrArg (fun p => p.2)
      (masterFourierNovikovExponents_center_add X I r hr codimension g d d')
    dsimp only [charZ]
    rw [Prod.snd_add] at h
    rw [h]
    rw [show hScalar r j.val * (((ex.2.2 d).2 + (ex.2.2 d').2 : ℤ) : ℂ) =
      hScalar r j.val * ((ex.2.2 d).2 : ℂ) + hScalar r j.val * ((ex.2.2 d').2 : ℂ) by
        push_cast; ring]
    rw [Complex.exp_add]
  have hchar0_center : ∀ (j : Fin (r - 1)), charZ j 0 = 1 := by
    intro j
    have h := congrArg (fun p => p.2)
      (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
    dsimp only [charZ]
    rw [h]
    simp
  exact ⟨hexpD_center,hexp_center,hexpAdd_center,h00_center,h0_center,hcharAdd_center,hchar0_center⟩

/-- The star term of the center bulk connection is the differentiated translated first coefficient acting on the twisted comparison column. -/
theorem sliceBulk_center_star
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
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let IZ := Σ q, ιZ q
    let cn := masterCenterNormalData X I r hr codimension
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := N₁[X.over] × ℤ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    ∀ T₁ : Matrix K K R, loopConst T₁ →
      (∀ i j d m k, coef (T₁ i j) d m k 0 = coef (M i j) d m k (-1)) →
    ∀ T : Matrix K K R, (∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) →
    ∀ a : K,
    let bulkD (U V : Matrix K K R) := ∀ i j d,
      (V i j).coeff d = TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a ((U i j).coeff d)
    ∀ T' W : Matrix K K R, bulkD T T' →
    (∀ i j d, (W i j).coeff d = if p a = 1 then
      TauCeti.SuperMvPowerSeries.twist p (AlgHom.id _ _) ((Ψ i j).coeff d) else (Ψ i j).coeff d) →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (((coords i).coeff ⟨l.1,hd⟩).coeff m).coeff l.2 else 0
    let τZ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then
          (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0)
    ∀ (t : Fin (r - 1)),
    let entry (i : IZ) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          (((((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2)
    let chZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    (∀ (i : IZ) (j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (Ψ (.inr ⟨i.1,t,i.2⟩) j) d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = i.1 + (δ j : ZMod 2)) →
    ∀ (base : Module.Basis IZ ℂ HZ), (∀ i, base i = φZ i) →
    ∀ (v : K → L → (K →₀ ℕ) → Polynomial HZ),
      (∀ j l m n, (v j l m).coeff n = ∑ i : IZ, entry i j l m n • φZ i) →
    ∀ (nX : ℕ) (cX : Module.Basis (Fin nX) ℂ HZ) (dX : Fin nX → ℕ)
      (BX : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corX : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) →
      OrdinaryFundamentalSolutionInputs cn.1 BX corX →
    ∀ (i : IZ) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), TauCeti.OddSquarefree p m →
      base.repr ((bulkStarTauV cn.1 deg exZ chZ cX dX BX corX (τZ t) (v j) a (d.val,k) m).coeff w) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) * coef ((T' * W) (.inr ⟨i.1,t,i.2⟩) j) d m k w) := by
  intro K DX e p S₀ R ux uz scalar coef deg loopConst IZ cn strideN ex L HZ φZ δ actual
    hbasis coords Ψ M hActual f T₁ hT₁ hx T hs a bulkD T' W hd hw point τZ t entry ex₀ ch₀ hΨ
    center hb v hv nX cX dX BX corX hcX hIn i j d m k w hm
  have hfpar := reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hActual
  let stride : ℤ := if Even r then 1 else 2
  dsimp only [actual] at hActual
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt] at hActual
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hActual
  obtain ⟨base, center₀, hbase, hcenter₀, MX, MZ, hMX, hMZ, hNormX, hNormZ, hMformula⟩ := hBase
  have he : center₀ = center := Module.Basis.eq_of_apply_eq fun r => (hcenter₀ r).trans (hb r).symm
  subst center₀
  have hpoint := translatedSlice_point_order X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis curve coords hcurve hSlice
  let c (i : K) := ((coords i).coeff 0).coeff 0
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let grading := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨-, V₀, -, huniq, -, -, -, hsub⟩ :=
    finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨V, U, hV, hSub, hcoords, hf⟩ :=
    (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hSlice
  have hcoords_stride : ∀ (α : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      (((coords α).coeff d).coeff m).coeff k =
        if stride ∣ k then (((U α).coeff (curve d)).coeff m).coeff (k / stride) else 0 := by
    intro α d m k
    rw [hcoords α d m k]
    have hs : (((if Even r then 1 else 2 : ℕ) : ℤ)) = stride := by
      dsimp only [stride]
      split_ifs <;> simp
    rw [hs]
  have hinv : ∀ (V' : K → 𝒮(p,eW,LaurentSeries ℂ)),
      IsAdmissibleCoordinateInverse p eW maps.1 V' →
      ∀ (δ : ℤ) (a b : 𝒮(p,eW,LaurentSeries ℂ)),
        (∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((a.coeff d).coeff n).coeff k = 0) →
        NovikovSuperSubstitution p eW V' a b →
        ∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((b.coeff d).coeff n).coeff k = 0 := by
    intro V' hV' δ a b ha hsubst
    have hVV : V' = V₀ := huniq V' fun α =>
      ((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hV' α).2.2
    subst hVV
    exact hsub δ a b ha hsubst
  have hcCenterOdd : ∀ (jj : Fin (r - 1)) (i : IZ),
      (i.1 : ZMod 2) ≠ 0 → c (.inr ⟨i.1, jj, i.2⟩) = 0 := by
    intro jj i hodd
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_zero]
    show (((coords (.inr ⟨i.1, jj, i.2⟩)).coeff 0).coeff 0).coeff k = 0
    rw [hcoords_stride (.inr ⟨i.1, jj, i.2⟩) 0 0 k]
    split_ifs with hdiv
    · have hne : grading (curve 0).val - 2 * (k / stride) +
          (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ 2 - (i.1 : ℤ) := by
        rw [show (curve 0).val = (0 : _ × (Fin 3 → ℤ)) from hcurve 0]
        have hg0 : grading (0 : _ × (Fin 3 → ℤ)) = 0 := map_zero grading
        rw [hg0, Finsupp.sum_zero_index]
        simp only [add_zero, zero_sub]
        intro heq
        have hi : (i.1 : ℤ) = 2 * (k / stride) + 2 := by omega
        apply hodd
        have hcast : ((i.1 : ℤ) : ZMod 2) = (i.1 : ZMod 2) := by norm_num
        rw [hi] at hcast
        have hz : (((2 * (k / stride) + 2 : ℤ)) : ZMod 2) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        exact hcast.symm.trans hz
      exact hinv V hV (2 - (i.1 : ℤ)) (maps.2.2 jj i)
        (U (.inr ⟨i.1, jj, i.2⟩))
        (fun d n k h => hhom.2.2 jj i d n k h) (hSub (.inr ⟨i.1, jj, i.2⟩))
        (curve 0) 0 (k / stride) hne
    · rfl
  have hpull_apply (x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (n : ℕ) :
      (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)) x n =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
          (masterCenterNormalData X I r hr codimension).2.1.hom)) n).hom (x n) := by
    have h := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ
      (TopCat.ofHom (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.hom)) x n
    rwa [TopCat.hom_ofHom] at h
  have hpull_of (q : ℕ) (y : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) :
      ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ q y) =
      DirectSum.of _ q (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ q y) q) := by
    apply DirectSum.ext
    intro n
    by_cases hn : n = q
    · subst hn
      rw [DirectSum.of_eq_same]
    · rw [hpull_apply]
      have h0 : (DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Z[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q y :
          OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) n = 0 :=
        DirectSum.of_eq_of_ne
          (β := fun n : ℕ => ((TopCat.of (ComplexPoint Z[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q n y hn
      have hR : (DirectSum.of
          (fun n : ℕ => ((TopCat.of (ComplexPoint
            (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q
          (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
            (DirectSum.of _ q y) q) :
            OrdinaryCohomologyRing (ComplexPoint
              (masterCenterNormalData X I r hr codimension).1.over) ℂ) n = 0 :=
        DirectSum.of_eq_of_ne
          (β := fun n : ℕ => ((TopCat.of (ComplexPoint
            (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q n _ hn
      rw [h0, hR]
      simp
  have hp_deg : ∀ k : K, (deg k : ZMod 2) = p k := by
    intro k
    cases k with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  have hpos : ∀ x : DX, x ≠ 0 → 0 < e x := fun x hx =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 x hx
  have hfin : ∀ B : ℝ, {x : DX | e x < B}.Finite := fun B =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2 B
  let exZ (j : Fin (r - 1)) :
      effectiveNumericalCurveClasses (cn.1).structureMap →
        (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)) × ℤ :=
    fun d => ((ex.2.2 d).1.1, ((strideN : ℕ) : ℤ) * (ex.2.2 d).2)
  let charZ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap) : ℂ :=
    Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))
  obtain ⟨hexpD_center,hexp_center,hexpAdd_center,h00_center,h0_center,hcharAdd_center,hchar0_center⟩ :=
    slice_center_exponent_facts X I r hr codimension g
  have : Nonempty IZ := ⟨i⟩
  letI : DecidableEq IZ := fun i j => Classical.propDecidable (i = j)
  have : IsProper (cn.1.over.left ↘ Spec (.of Complex)) :=
    AlgebraicGeometry.IsProjective.isProper (f := cn.1.structureMap) (h := cn.1.projective)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral (f := cn.1.structureMap)
  have : Smooth (cn.1.over.left ↘ Spec (.of Complex)) := cn.1.smooth
  have : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
      (cn.1.over.left ↘ Spec (.of Complex)) :=
    SmoothOfRelativeDimension.of_isIntegral (f := cn.1.over.left ↘ Spec (.of Complex))
  have hf0 (r : K) : ((f r).coeff 0).coeff 0 = 0 := by
    unfold f scalar
    rw [TauCeti.NovikovSeries.coeff_sub,TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same,TauCeti.SuperMvPowerSeries.coeff_zero_C,sub_self]
  let pick (q : IZ) : K := .inr ⟨q.1,t,q.2⟩
  have hinj : Function.Injective pick := by
    rintro ⟨q,x⟩ ⟨s,y⟩ he
    have he₁ := Sum.inr.inj he
    cases he₁; rfl
  let phase := (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val)
  let Ht : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    (masterCenterBranchShift X I r hr codimension t)
  let ct (q : IZ) := c (pick q) + HahnSeries.single (-(strideN : ℤ)) (phase * center.repr 1 q) -
    HahnSeries.single 0 (center.repr Ht q)
  let u (q : IZ) := f (pick q) + scalar (ct q)
  have hct (q : IZ) (l : ℤ) (hl : l ≤ 0) : (ct q).coeff l = 0 :=
    hpoint.2 center hb t q l hl
  have hu0 (q : IZ) : ((u q).coeff 0).coeff 0 = ct q := by
    unfold u scalar
    rw [TauCeti.NovikovSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_add,hf0,
      TauCeti.NovikovSeries.coeff_single_same,TauCeti.SuperMvPowerSeries.coeff_zero_C,zero_add]
  have hpar (q : IZ) (d : DX) (n : K →₀ ℕ) (l : ℤ) (hn : (((u q).coeff d).coeff n).coeff l ≠ 0) :
      (q.1 : ZMod 2) = TauCeti.oddDegree p n := by
    by_contra hneq
    have hz : ((f (pick q)).coeff d).coeff n = 0 :=
      Classical.byContradiction fun h => hneq (hfpar (pick q) d n h).symm
    apply hn
    by_cases h0 : d = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := h0
      rw [hu0]
      by_cases hl : l ≤ 0
      · exact hct q l hl
      have ho : (q.1 : ZMod 2) ≠ 0 := by simpa using hneq
      have hn : l ≠ -(strideN : ℤ) := by omega
      have hl0 : l ≠ 0 := by omega
      simp [ct,pick,hcCenterOdd t q ho,hn,hl0]
    unfold u scalar
    rw [TauCeti.NovikovSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_add,hz,zero_add]
    by_cases hd : d = 0
    · subst d
      rw [TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero (fun h => h0 ⟨rfl,h⟩),HahnSeries.coeff_zero]
    rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
  have hτ : τZ t = fun (l : L) (n : K →₀ ℕ) =>
      if h : l.1 ∈ DX then ∑ q : IZ, ((((u q).coeff ⟨l.1,h⟩).coeff n).coeff l.2) •
        center q else 0 := by
    funext l n
    have hbe : φZ = ⇑center := funext fun q => (hb q).symm
    unfold τZ
    rw [hbe]
    exact translated_point_branch_shift DX e p center (fun q => coords (pick q)) 1 Ht
      (-(strideN : ℤ)) phase l n
  have hδ (q : IZ) : ∃ x, center q = DirectSum.of _ q.1 x := by
    rw [hb q]
    exact ⟨_,hpull_of q.1 (bZ q.1 q.2)⟩
  have hrule := sliceBulk_translated_block cn.1 center δ (fun q => q.1) hδ deg p
    (fun r => by rw [← ZMod.intCast_eq_one_iff_odd,hp_deg]) DX (ampleCurveEnergy X.structureMap ampleX)
    e rfl hpos hfin (exZ t) (hexpD_center t) (charZ t) pick hinj (fun _ => rfl) (fun _ => rfl)
    ct f hf0 hfpar (MZ t) (hMZ t) (h00_center t) (hchar0_center t) (hNormZ t).1
  rw [hτ]
  refine hrule ?_ ?_ (fun q k hk => by change (((u q).coeff 0).coeff 0).coeff k = 0; rw [hu0]; exact hct q k hk)
    hpar (hexp_center t) (h0_center t) (hexpAdd_center t) (hcharAdd_center t)
    T₁ T T' Ψ W a hT₁ ?_ ?_ hs hd hw hΨ cX dX hcX BX corX hIn j (v j) ?_ i d m k w hm
  · intro i j k z hz
    have h := (hNormZ t).2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz),ite_eq_right (not_le.mpr hz)] at h
    exact h
  · intro i j k
    have h := (hNormZ t).2 i j k 0
    dsimp only [coef] at h ⊢
    rw [h]
    by_cases hij : i = j <;> simp [hij,HahnSeries.coeff_one]
  · rintro ⟨q,i⟩ ⟨s,j⟩ d m k
    apply (hx (.inr ⟨q,t,i⟩) (.inr ⟨s,t,j⟩) d m k).trans
    rw [hMformula]
    simp only [↓reduceIte,coef]
    congr! 12
  · intro i r hr d m k
    apply (hx (pick i) r d m k).trans
    obtain ⟨q,i⟩ := i
    rcases r with b | ⟨s,t',j⟩
    · simp [pick,hMformula,coef]
    have hne : t ≠ t' := fun he => hr ⟨⟨s,j⟩,by simp [pick,he]⟩
    simp [pick,hMformula,hne,coef]
  · intro l m n
    simp only [hv,entry,hb,pick]
end HodgeAtoms
