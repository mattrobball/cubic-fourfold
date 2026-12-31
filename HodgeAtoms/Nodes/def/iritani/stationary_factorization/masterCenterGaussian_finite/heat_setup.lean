module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ample_degree_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Interval

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

namespace HodgeAtoms

/-- Changing the bulk degree map to one with the same parity on every variable does not change
`OrdinaryFourierSolutionValue`. -/
theorem ordinaryFourierSolutionValue_congr_odd
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (θ₁ θ₂ : J → ℤ) (hθ : ∀ j, Odd (θ₁ j) ↔ Odd (θ₂ j))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    OrdinaryFourierSolutionValue Y θ₁ exponent character τ v out ↔
      OrdinaryFourierSolutionValue Y θ₂ exponent character τ v out := by
  have hraw : ∀ {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (deg : Fin N → ℕ)
      (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (l : L) (m : J →₀ ℕ) (z : ℤ),
      ordinaryFourierSolutionRawTerm θ₁ exponent character b deg B cor τ v l m z =
        ordinaryFourierSolutionRawTerm θ₂ exponent character b deg B cor τ v l m z := by
    intro N b deg B cor l m z
    funext t
    rw [ordinaryFourierSolutionRawTerm_def, ordinaryFourierSolutionRawTerm_def]
    simp only [hθ]
    congr 2
    rw [bulkKoszulSign_congr_odd hθ]
  rw [ordinaryFourierSolutionValue_def_rawTerm, ordinaryFourierSolutionValue_def_rawTerm]
  refine exists_congr fun B => exists_congr fun cor => and_congr_right fun _ =>
    forall_congr' fun N => forall_congr' fun b => forall_congr' fun deg =>
    forall_congr' fun _ => forall_congr' fun l => forall_congr' fun m => forall_congr' fun z => ?_
  rw [hraw b deg B cor l m z]

/-- The value of `M(τ)v` in the ring of families is an `OrdinaryFourierSolutionValue`, without
requiring the variable index type `J` to be nonempty. -/
theorem ordinaryFourierSolutionValue_familyValue_of_cone
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0) (hτ00 : τ 0 0 = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c) :
    OrdinaryFourierSolutionValue Y theta exponent character τ v fun l m z =>
      familyValue (familyTwist theta A hA) (novikovSeries theta A hA exponent character)
        (basisSolution Y B cor b deg) b (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z := by
  refine ordinaryFourierSolutionValue_of_grouped Y theta exponent character A τ v _ hexpFibFinite
    hexpMem hA hτsupp hτ00 hparity (0 : J →₀ ℕ) (fun l m h => hvsupp l m (by simpa using h))
    B cor hIn b deg hb (fun l m z hm => ?_) (fun l m z hm => ?_)
  · have h := finsum_prodList_eq_twistValue theta A hA exponent character hexpMem
      (basisSolution Y B cor b deg) (fun i s => b.repr (τ s.1 s.2) i)
      (fun k t s => b.repr ((v s.1 s.2).coeff k) t)
      (fun i s hs => by rw [hτsupp s.1 s.2 hs, map_zero, Finsupp.zero_apply])
      (fun k t s hs => by rw [hvsupp s.1 s.2 hs, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
      l m hm z
    have hof : ∀ F : L × (J →₀ ℕ) → ℂ,
        TwistSeries.ofFun (familyTwist theta A hA) F = familySeries theta A hA F := fun F =>
      TwistSeries.ext_of_mem fun s _ _ => by rw [TwistSeries.ofFun_coeff, familySeries_coeff]
    rw [familyValue_def]
    simp only [hof]
    simpa only [basisSolution_def] using h.symm
  · refine familyValue_eq_zero _ _ _ _ _ _ (fun h => ?_) z
    obtain ⟨j, hj, hlt⟩ := hm
    have := (familyTwist_good theta A hA _).mp h.2 j hj
    exact absurd this (not_le.mpr hlt)

/-- A twist series supported on even-weight exponents commutes with every series in the family
twist ring, provided the base exponent weight `wtL` is everywhere even. -/
theorem familyTwist_comm_of_even_weight
    {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (wtL : L →+ ℤ) (hwtLeven : ∀ l, Even (wtL l))
    (wt : L × (J →₀ ℕ) →+ ℤ)
    (hwt : ∀ l m, wt (l, m) = wtL l + m.sum fun j e => (e : ℤ) * θ j)
    (f : TwistSeries (familyTwist θ A hA))
    (hf : ∀ g, f.coeff g ≠ 0 → Even (wt g))
    (s : TwistSeries (familyTwist θ A hA)) :
    s * f = f * s := by
  refine TwistSeries.ext_of_mem fun g hgK hgg => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hgK, hgg⟩, TwistSeries.coeff_mul _ _ ⟨hgK, hgg⟩]
  have hswap : ∀ p ∈ (familyTwist θ A hA).anti g, p.swap ∈ (familyTwist θ A hA).anti g := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := ((familyTwist θ A hA).mem_anti g p).mp hp
    exact ((familyTwist θ A hA).mem_anti g p.swap).mpr ⟨h2, h1, by rw [add_comm]; exact h3⟩
  refine Finset.sum_bij (fun p _ => p.swap) hswap (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ⟨p.swap, hswap p hp, Prod.swap_swap p⟩) fun p hp => ?_
  by_cases hfb : f.coeff p.2 = 0
  · simp [hfb]
  obtain ⟨-, -, hsum⟩ := ((familyTwist θ A hA).mem_anti g p).mp hp
  have hodd_b : ((bulkOddExp θ p.2.2 : ℕ) : ZMod 2) = 0 := by
    have hev := hf p.2 hfb
    rw [hwt p.2.1 p.2.2] at hev
    have hsum_ev : Even (p.2.2.sum fun j e => (e : ℤ) * θ j) := by
      obtain ⟨k1, hk1⟩ := hwtLeven p.2.1
      obtain ⟨k2, hk2⟩ := hev
      exact ⟨k2 - k1, by omega⟩
    rw [← bulkOddExp_cast_zmod2 θ p.2.2]
    obtain ⟨k, hk⟩ := hsum_ev
    rw [hk]
    push_cast
    exact CharTwo.add_self_eq_zero _
  have hdiag : ((p.1.2.sum fun j n => if Odd (θ j) then n * p.2.2 j else 0 : ℕ) : ZMod 2) = 0 := by
    have h0 : (p.1.2.sum fun j n => if Odd (θ j) then n * p.2.2 j else 0) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : Odd (θ j)
      · rw [ite_eq_left hj]
        have hle : (p.1 + p.2).2 j ≤ 1 := ((familyTwist_good θ A hA g).mp hgg) j hj |> fun h => by
          rwa [← hsum] at h
        have hadd : p.1.2 j + p.2.2 j ≤ 1 := hle
        by_cases h1 : p.1.2 j = 0
        · rw [h1, zero_mul]
        · have h2 : p.2.2 j = 0 := by omega
          rw [h2, mul_zero]
      · exact ite_eq_right hj
    rw [h0, Nat.cast_zero]
  have hcross := bulkCrossExp_cast_add θ p.1.2 p.2.2
  rw [hodd_b, mul_zero, hdiag, add_zero] at hcross
  have hcast_eq : ((bulkCrossExp θ p.1.2 p.2.2 : ℕ) : ZMod 2) =
      ((bulkCrossExp θ p.2.2 p.1.2 : ℕ) : ZMod 2) :=
    CharTwo.add_eq_zero.mp hcross
  have hsgn : (familyTwist θ A hA).sgn p.1 p.2 = (familyTwist θ A hA).sgn p.2 p.1 := by
    rw [familyTwist_sgn, familyTwist_sgn]
    exact bulkNegOnePow_eq_of_cast_eq hcast_eq
  dsimp only [Prod.swap]
  rw [hsgn]
  ring

/-- Every smooth projective complex variety admits an ample numerical degree homomorphism on its
ambient curve group that is strictly positive on nonzero effective classes and has finite
sublevel sets on the effective monoid. -/
theorem exists_ample_heat_rank_data (Z : SmoothProjectiveComplexVariety) :
    let D := effectiveNumericalCurveClasses Z.structureMap
    ∃ am : glueCurveGroup Z →+ ℤ,
      (∀ d ∈ D, d ≠ 0 → 0 < am d) ∧
      (∀ n : ℤ, {d | d ∈ D ∧ am d ≤ n}.Finite) := by
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Z.over.hom
  obtain ⟨𝒜, h𝒜⟩ := HodgeAtoms.Stack.exists_ample_invertibleSheaf_of_smooth_projective
    Z.over (TopologicalSpace.dim Z.over.left)
  obtain ⟨hnn, hfin⟩ := ampleEnergy_nonneg_and_finite Z.structureMap 𝒜 h𝒜
  refine ⟨degreeOnNumericalQuotient Z.over.hom 𝒜, fun d hd hne => ?_, fun n => ?_⟩
  · have hge : (0 : ℝ) ≤ (degreeOnNumericalQuotient Z.over.hom 𝒜 d : ℝ) := by
      have h1 := hnn ⟨d, hd⟩
      rwa [energyOnEffectiveNumericalClasses_apply] at h1
    have hgeZ : (0 : ℤ) ≤ degreeOnNumericalQuotient Z.over.hom 𝒜 d := by exact_mod_cast hge
    have hnz : degreeOnNumericalQuotient Z.over.hom 𝒜 d ≠ 0 :=
      degreeOnNumericalQuotient_ne_zero Z 𝒜 h𝒜 ⟨d, hd⟩ (fun h => hne (congrArg Subtype.val h))
    omega
  · have hsub : {d | d ∈ effectiveNumericalCurveClasses Z.structureMap ∧
        degreeOnNumericalQuotient Z.over.hom 𝒜 d ≤ n} ⊆
        Subtype.val '' {a : effectiveNumericalCurveClasses Z.structureMap |
          energyOnEffectiveNumericalClasses Z.structureMap 𝒜 a < (n : ℝ) + 1} := by
      rintro d ⟨hd, hle⟩
      refine ⟨⟨d, hd⟩, ?_, rfl⟩
      show energyOnEffectiveNumericalClasses Z.structureMap 𝒜 ⟨d, hd⟩ < (n : ℝ) + 1
      rw [energyOnEffectiveNumericalClasses_apply]
      have hleR : (degreeOnNumericalQuotient Z.structureMap 𝒜 d : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle
      dsimp only
      linarith
    exact ((hfin ((n : ℝ) + 1)).image Subtype.val).subset hsub

/-- Finite decompositions for the nonnegative-exponent cone `glueCone D U` from an ample
numerical rank. -/
theorem glueCone_finite {N B : Type*} [AddCommGroup N]
    (D : AddSubmonoid N) (am : N →+ ℤ)
    (ham : ∀ d ∈ D, d ≠ 0 → 0 < am d)
    (hDfin : ∀ n : ℤ, {d | d ∈ D ∧ am d ≤ n}.Finite)
    (U : Finset B) :
    ∀ x ∈ glueCone D U, {fs : List ((N × ℤ) × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ glueCone D U ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let rk : ((N × ℤ) × (↥U →₀ ℕ)) →+ ℤ :=
    { toFun := fun g => am g.1.1 + g.1.2 + (g.2.degree : ℕ)
      map_zero' := by simp
      map_add' := fun a b => by
        show am (a.1.1 + b.1.1) + (a.1.2 + b.1.2) + (((a.2 + b.2).degree : ℕ) : ℤ) = _
        rw [map_add, map_add]
        push_cast
        ring }
  refine finite_decompositions (glueCone D U) rk (fun y hy hy0 => ?_) (fun x _ => ?_)
  · obtain ⟨h1, h2⟩ := (glueCone_mem D U y).mp hy
    have h3 : 0 ≤ am y.1.1 := by
      by_cases h : y.1.1 = 0
      · rw [h, map_zero]
      · exact (ham _ h1 h).le
    show 0 < am y.1.1 + y.1.2 + (y.2.degree : ℕ)
    by_contra hle
    have hdeg : y.2.degree = 0 := by omega
    have hy2 : y.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp hdeg
    have hy1 : y.1.1 = 0 := by
      by_contra h
      have := ham _ h1 h
      omega
    exact hy0 (Prod.ext (Prod.ext hy1 (show y.1.2 = 0 by omega)) hy2)
  · have hfinSet : (({d | d ∈ D ∧ am d ≤ am x.1.1} ×ˢ Set.Icc (0 : ℤ) x.1.2) ×ˢ
        Set.Iic x.2 : Set ((N × ℤ) × (↥U →₀ ℕ))).Finite :=
      (Set.Finite.prod (Set.Finite.prod (hDfin _) (Set.finite_Icc _ _)) (finsupp_le_finite_heat x.2))
    refine hfinSet.subset ?_
    rintro y ⟨hy, y', hy', rfl⟩
    obtain ⟨hy1, hy2⟩ := (glueCone_mem D U y).mp hy
    obtain ⟨hy1', hy2'⟩ := (glueCone_mem D U y').mp hy'
    have h3 : 0 ≤ am y'.1.1 := by
      by_cases h : y'.1.1 = 0
      · rw [h, map_zero]
      · exact (ham _ hy1' h).le
    refine ⟨⟨⟨hy1, ?_⟩, hy2, ?_⟩, fun j => Nat.le_add_right (y.2 j) (y'.2 j)⟩
    · show am y.1.1 ≤ am (y.1.1 + y'.1.1)
      rw [map_add]
      omega
    · show y.1.2 ≤ y.1.2 + y'.1.2
      omega

/-- Homogeneous basis and divisor/string relation data on the master center, handling both
`c₁(N) ≠ 0` (divisor relation at `c₁(N)`) and `c₁(N) = 0` (string relation at `1` with zero
normal degrees) uniformly. -/
theorem exists_center_divisor_basis
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let data := masterCenterNormalData X I r hr codimension
    let Z := data.1
    let D := effectiveNumericalCurveClasses Z.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
    let ρ_C : H := algebraicBundleChernClass Z.over r data.2.2.2.2.2.2.1 ℂ
      ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
    ∃ (N_b : ℕ) (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
      (B_pair : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor : D → ℕ → List H → Module.Dual ℂ H)
      (u r₀ : Fin N_b) (δ : D → ℂ) (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ),
      OrdinaryFundamentalSolutionInputs Z B_pair cor ∧
      b u = 1 ∧ deg u = 0 ∧ Even (deg r₀) ∧
      (∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
        b t = DirectSum.of
          (fun n : ℕ => ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (deg t) c) ∧
      (∀ t d (P : Fin N_b →₀ ℕ) k,
        ((P u : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single u 1) k =
          if k = 0 then 0 else basisSolution Z B_pair cor b deg t (d, P) (k - 1)) ∧
      (∀ t d (P : Fin N_b →₀ ℕ) k,
        ((P r₀ : ℂ) + 1) • basisSolution Z B_pair cor b deg t (d, P + Finsupp.single r₀ 1) k =
          δ d • basisSolution Z B_pair cor b deg t (d, P) k +
            if k = 0 then 0 else N_op (basisSolution Z B_pair cor b deg t (d, P) (k - 1))) ∧
      (ηr_coeff ≠ 0 → deg r₀ = 2) ∧
      (∀ d : D, -(ρd d : ℂ) = δ d * ηr_coeff) ∧
      (∀ (i : ℕ) (x : H), (ηr_coeff ^ i) • ((N_op ^ i) x) = ((-1 : ℂ) ^ i) • (ρ_C ^ i * x)) := by
  dsimp only
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let D := effectiveNumericalCurveClasses Z.structureMap
  let H := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let N := data.2.2.2.2.2.2.1
  let detN : InvertibleSheaf Z.scheme := (FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N
  let ρd (d : D) := ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2
  let ρ_C : H := algebraicBundleChernClass Z.over r N ℂ
    ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Z.over.hom
  have : T2Space (ComplexPoint Z.over) := data.2.2.2.2.2.2.2.2.1
  have : SecondCountableTopology (ComplexPoint Z.over) := data.2.2.2.2.2.2.2.2.2.1
  let ρ_Z : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Z.over)) 2 :=
    algebraicVectorBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) r N
  let ρ_Q : (TopCat.of (ComplexPoint Z.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom ρ_Z)
  have hρ_C_eq : ρ_C = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)))
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2 ρ_Q) := by
    rw [DirectSum.map_of]
    have h1 := masterCenterNormalData_rho_eq X I r hr codimension
    dsimp only at h1
    exact h1.trans (congrArg _ (HodgeAtoms.Stack.rationalToComplexCohomology_integralCoefficientMap'
      (TopCat.of (ComplexPoint Z.over)) 2 ρ_Z).symm)
  have hρ_Z_det : ρ_Z = algebraicLineBundleFirstChernClass Z.over
      (TopologicalSpace.dim Z.over.left) detN :=
    algebraicVectorBundleFirstChernClass_eq_determinant Z.over
      (TopologicalSpace.dim Z.over.left) r N
  have hρd_eq : ∀ d : D, ρd d = degreeOnNumericalQuotient Z.over.hom detN d.val :=
    masterFourierNovikovExponents_center_snd X I r hr codimension g
  obtain ⟨B_pair, cor, hIn⟩ := ordinaryFSInputsExist Z
  by_cases hρ0 : ρ_C = 0
  · -- Case `ρ_C = 0`: then `ρ_Q = 0`, so `ρd d = 0` for all `d`, and the string relation suffices.
    have hρ_Q0 : ρ_Q = 0 := by
      have h1 : DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Z.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q) = 0 := by
        have h2 := hρ_C_eq.symm.trans hρ0
        rwa [DirectSum.map_of] at h2
      have h3 : rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q = 0 :=
        DirectSum.of_injective 2 (h1.trans (map_zero _).symm)
      exact HodgeAtoms.Stack.rationalToComplexCohomology_injective'
        (TopCat.of (ComplexPoint Z.over)) 2 (h3.trans (map_zero _).symm)
    have hρd0 : ∀ d : D, ρd d = 0 := by
      intro d
      rw [hρd_eq d]
      have : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
      have : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.structureMap)
      obtain ⟨α, hα⟩ := QuotientAddGroup.mk'_surjective
        (⨅ L : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom L).ker) d.val
      have hnd := numericalPairingDegreeRational Z.over (TopologicalSpace.dim Z.over.left) detN α
      dsimp only at hnd
      have hρQ_det : ((integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom
            (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN))) = 0 := by
        rw [← hρ_Z_det]
        exact hρ_Q0
      rw [hρQ_det] at hnd
      have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Z.over)) 2 0
        (((projectiveCycleClass Z.over 1).toAddMonoidHom.comp
          (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup Z.over.left 1)) 1).toAddMonoidHom.comp
            (cycleClass.comp (AddSubgroup.inclusion
              (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)
      have h0eq : (0 : ℚ) = ((oneCyclePairing Z.over.hom detN α : ℤ) : ℚ) := by
        rw [← hnd]
        have h0k : (0 : ℚ) = (((TopCat.of (ComplexPoint Z.over)).singularKronecker
            (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 0).hom
          (((projectiveCycleClass Z.over 1).toAddMonoidHom.comp
            (((TensorProduct.mk ℤ ℚ (Chow.ChowGroup Z.over.left 1)) 1).toAddMonoidHom.comp
              (cycleClass.comp (AddSubgroup.inclusion
                (show oneCycleGroup Z.scheme ≤ cyclesOfDimension Z.scheme 1 from
                  fun _ hZ => mem_cyclesOfDimension_iff.mpr
                    (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))))) α)) := by
          rw [map_zero]
          rfl
        exact h0k.trans hkron.symm
      have hpair0 : oneCyclePairing Z.over.hom detN α = 0 := by exact_mod_cast h0eq.symm
      have hmk := degreeOnNumericalQuotient_mk Z.over.hom detN α
      rw [hα, hpair0] at hmk
      exact hmk
    obtain ⟨N_b, b, deg, u, hbu, hdu, hb⟩ := exists_homogeneousBasis_with_one Z
    refine ⟨N_b, b, deg, B_pair, cor, u, u, fun _ => 0, LinearMap.id, 0, hIn, hbu, hdu,
      hdu ▸ Even.zero, hb,
      fun t d P k => basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k,
      fun t d P k => by
        rw [zero_smul, zero_add]
        have h := basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k
        simpa using h,
      fun h => absurd rfl h,
      fun d => by
        change -(ρd d : ℂ) = 0 * 0
        rw [hρd0 d]
        simp,
      fun i x => by
        change (0 : ℂ) ^ i • ((LinearMap.id ^ i) x) = ((-1 : ℂ) ^ i) • (ρ_C ^ i * x)
        cases i with
        | zero => simp
        | succ i => simp [hρ0]⟩
  · -- Case `ρ_C ≠ 0`: extend `[1, ρ_C]` to a homogeneous basis and use `basisSolution_divisor`.
    let V : ℕ → Type := fun n =>
      ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
    obtain ⟨M_b, bH, _⟩ := bulkExistsHomogeneousBasis Z
    have : FiniteDimensional ℂ H := Module.Finite.of_basis bH
    have : Nonempty (ComplexPoint Z.over) := inferInstance
    have h1ne : (1 : H) ≠ 0 := by
      intro h10
      have h10' : (DirectSum.of V 0
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z.over)))) = 0 := by
        rw [← one_ordinaryCohomologyRing (ComplexPoint Z.over)]
        exact h10
      have hu := DirectSum.of_injective (β := V) 0 (h10'.trans (map_zero _).symm)
      obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexPoint Z.over))
      have hev := congrArg (TauCeti.singularCohomologyZeroEval x) hu
      simp at hev
    let v2 : Fin 2 → DirectSum ℕ V := ![1, ρ_C]
    let d2 : Fin 2 → ℕ := ![0, 2]
    have hv2_homog : ∀ j : Fin 2, ∃ a : V (d2 j), v2 j = DirectSum.of V (d2 j) a := by
      intro j
      fin_cases j
      · exact ⟨TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z.over)),
          one_ordinaryCohomologyRing (ComplexPoint Z.over)⟩
      · refine ⟨rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q, ?_⟩
        change ρ_C = DirectSum.of V 2 (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)) 2 ρ_Q)
        have h := hρ_C_eq
        rw [DirectSum.map_of] at h
        exact h
    have hv2_li : LinearIndependent ℂ v2 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • (1 : H) + c 1 • ρ_C = 0 := by
        simpa [Fin.sum_univ_two, v2] using hc
      have hc0 : c 0 = 0 := by
        obtain ⟨a0, ha0⟩ := hv2_homog 0
        obtain ⟨a2, ha2⟩ := hv2_homog 1
        change (1 : H) = DirectSum.of V 0 a0 at ha0
        change ρ_C = DirectSum.of V 2 a2 at ha2
        have hsum' : c 0 • DirectSum.of V 0 a0 + c 1 • DirectSum.of V 2 a2 = 0 := by
          rw [← ha0, ← ha2]
          exact hsum
        have hcomp := congrArg (fun x : DirectSum ℕ V => x 0) hsum'
        change c 0 • (DirectSum.of V 0 a0) 0 + c 1 • (DirectSum.of V 2 a2) 0 = 0 at hcomp
        rw [DirectSum.of_eq_same 0 a0, DirectSum.of_eq_of_ne 2 0 a2 (by decide), smul_zero,
          add_zero] at hcomp
        have ha0ne : a0 ≠ 0 := fun h => h1ne (by rw [ha0, h]; exact map_zero (DirectSum.of V 0))
        exact (smul_eq_zero.mp hcomp).resolve_right ha0ne
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hρ0
      intro j
      fin_cases j
      · exact hc0
      · exact hc1
    obtain ⟨L', h1L', b, deg, hb, hbv, hbd⟩ :=
      exists_homogeneousBasis_extending (K := ℂ) (V := V) 1 v2 d2 hv2_homog hv2_li
    let emb : Fin 2 ↪ Fin (L' + 1) := Fin.castLEEmb (Nat.add_le_add_right h1L' 1)
    let u : Fin (L' + 1) := emb 0
    let r₀ : Fin (L' + 1) := emb 1
    have hbu : b u = 1 := hbv 0
    have hdu : deg u = 0 := hbd 0
    have hbr' : b r₀ = ρ_C := hbv 1
    have hbr : b r₀ = DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Z.over)))
        (DirectSum.of _ 2 ρ_Q) := hbr'.trans hρ_C_eq
    have hdr : deg r₀ = 2 := hbd 1
    have hδ : ∀ d : D, ∀ β ∈ representedStableMapHomologyClasses Z.over d,
        ((TopCat.of (ComplexPoint Z.over)).singularKronecker
          (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ_Q).hom
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
              (TopCat.of (ComplexPoint Z.over)) 2
              (HodgeAtoms.IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint Z.over)) 2 β)) = (ρd d : ℚ) := by
      intro d β hβ
      have : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
      have : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.structureMap)
      have : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
        inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
      obtain ⟨n, F, hF⟩ := hβ
      have hcl := numericalPairingStableMapCycleClass Z.over (TopologicalSpace.dim Z.over.left) F
      have hnd := numericalPairingDegreeRational Z.over (TopologicalSpace.dim Z.over.left) detN
        (markedMapPointImageCycle Z.over.hom F.toStableMap.obj)
      dsimp only at hnd
      rw [hcl] at hnd
      have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Z.over)) 2
        ρ_Q
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint Z.over)) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison
            (TopCat.of (ComplexPoint Z.over)) 2 β))
      rw [← hkron]
      have hρQ_eq : ρ_Q = (integralCoefficientMap (TopCat.of (ComplexPoint Z.over)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Z.over)) 2).hom
            (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) detN)) := by
        dsimp only [ρ_Q]
        rw [hρ_Z_det]
      rw [hρQ_eq, hnd, hρd_eq d]
      have hmk := degreeOnNumericalQuotient_mk Z.over.hom detN
        (markedMapPointImageCycle Z.over.hom F.toStableMap.obj)
      have h3 : QuotientAddGroup.mk'
          (⨅ B : InvertibleSheaf Z.scheme, (oneCyclePairing Z.over.hom B).ker)
          (markedMapPointImageCycle Z.over.hom F.toStableMap.obj) = d.1 := hF
      rw [h3] at hmk
      rw [← hmk]
    have hδ0 : (ρd 0 : ℚ) = 0 := by
      rw [hρd_eq 0]
      change ((degreeOnNumericalQuotient Z.over.hom detN 0 : ℤ) : ℚ) = 0
      rw [map_zero, Int.cast_zero]
    have hmul_pow : ∀ (i : ℕ) (x : H), ((LinearMap.mulLeft ℂ ρ_C) ^ i) x = ρ_C ^ i * x := by
      intro i
      induction i with
      | zero => intro x; simp
      | succ i ih =>
        intro x
        rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ]
    refine ⟨L' + 1, b, deg, B_pair, cor, u, r₀, fun d => (ρd d : ℂ), LinearMap.mulLeft ℂ ρ_C, -1,
      hIn, hbu, hdu, hdr ▸ even_two, hb,
      fun t d P k => basisSolution_string Z b deg hb B_pair cor hIn u hbu hdu t d P k,
      fun t d P k => by
        have h := basisSolution_divisor Z b deg hb B_pair cor hIn u hbu hdu r₀ hdr ρ_Q hbr
          (fun d => (ρd d : ℚ)) hδ hδ0 t d P k
        simpa [hbr'] using h,
      fun _ => hdr,
      fun d => by ring,
      fun i x => by rw [hmul_pow]⟩

end HodgeAtoms
