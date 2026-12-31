module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- Finiteness and Laurent bounds at the linear target point, including support of its divisor columns. -/
@[blueprint "HodgeAtoms.comparison_divisor_blowup_target_bounds"]
theorem comparison_divisor_blowup_target_bounds
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {K : Type} [LinearOrder K] [Fintype K]
    {nY : ℕ}
    (cY : Module.Basis (Fin nY) ℂ
      (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (dY : Fin nY → ℕ)
    (hcY : ∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x)
    (BY : OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (corY : effectiveNumericalCurveClasses
        (smoothCenterBlowupVariety X I r hr codimension).structureMap → ℕ →
      List (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hInY : OrdinaryFundamentalSolutionInputs
      (smoothCenterBlowupVariety X I r hr codimension) BY corY) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) :
        ((oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
            (Fin 3 → ℤ)) × ℤ :=
      (((ex.2.1 d).1, (0 : Fin 3 → ℤ)), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Dmax : ℕ := (Finset.univ : Finset (Fin nY)).sup dY
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let Wdeg := lat.2.1.1
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    ∀ (bXt : Module.Basis K ℂ HY) (wt : L →+ ℂ) (ξY : HY) (deg : K → ℤ),
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let wFam (j : K) := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
    (∀ (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l', m') ∧
        divisorLetterFamily wt ξY τY s.2.1.1 s.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0}.Finite) ∧
    (∀ (o α : Fin nY) (d : Wdeg) (u : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Xt.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ)))
          (P₁ : Fin nY →₀ ℕ) (i₀ : Fin nY),
          (exY dd, 0) + φ + Λ₁.sum = ((d.val, k), u) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          divisorLetterFamily wt ξY τY φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ₁, τY y.1 y.2 ≠ 0) →
          cY.repr (bulkProdOrd Xt cY (fun j => decide (dY j % 2 = 1)) BY corY
            (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 → False) ∧
    (∀ (j : K) (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        unitColumn j s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξY τY s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY y.1 y.2 ≠ 0}.Finite) ∧
    (∀ j l' u, l'.1 ∉ Wdeg → (wFam j l' u).coeff 0 = 0) := by
  intro Xt stride ex exY lat Dmax L Wdeg HY bXt wt ξY deg τY unitColumn wFam
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hexY_fib : ∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite :=
    hfibs.2.2.2.2.2
  have hdd_lb_of_prod := slice_bulk_blowup_product_bound X I r hr codimension g cY dY hcY BY corY hInY
  have hdiv_τY : ∀ (l' : L) (u : K →₀ ℕ),
      divisorLetterFamily wt ξY τY l' u = if (l', u) = 0 then ξY else 0 := fun l' u => by
    rw [divisorLetterFamily_def]
    have hwt_τ : wt l' • τY l' u = 0 := by
      dsimp only [τY]
      by_cases hl0 : l' = 0
      · rw [hl0, map_zero, zero_smul]
      · rw [ite_eq_right hl0, smul_zero]
    rw [hwt_τ, zero_add]; split_ifs <;> rfl
  have hτY_nz : ∀ (l' : L) (u : K →₀ ℕ), τY l' u ≠ 0 → l' = 0 ∧ ∃ a : K, u = Finsupp.single a 1 := by
    intro l' u hne
    dsimp only [τY] at hne
    have hl0 : l' = 0 := by by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hl0] at hne
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hu : u = Finsupp.single a 1 := by by_contra h; exact ha (ite_eq_right h)
    exact ⟨hl0, a, hu⟩
  have hfin_MDY_target : ∀ (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l', m') ∧
        divisorLetterFamily wt ξY τY s.2.1.1 s.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0}.Finite := by
    intro l' m'
    let Yfin : Finset (L × (K →₀ ℕ)) := Finset.univ.image fun a : K => ((0 : L), Finsupp.single a 1)
    have hlistFin : ∀ M : ℕ, {ys : List (L × (K →₀ ℕ)) | ys.length ≤ M ∧ ∀ y ∈ ys, y ∈ Yfin}.Finite := by
      intro M; induction M with
      | zero =>
        refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ)))).subset fun ys hys => ?_
        exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hys.1))
      | succ M ih =>
        refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ))) |>.union
          (((Yfin.finite_toSet).prod ih).image fun q => q.1 :: q.2)).subset fun ys hys => ?_
        cases ys with
        | nil => exact Or.inl rfl
        | cons y ys =>
          exact Or.inr ⟨(y, ys), ⟨hys.2 y (List.mem_cons_self ..),
            ⟨Nat.le_of_succ_le_succ hys.1, fun z hz => hys.2 z (List.mem_cons_of_mem y hz)⟩⟩, rfl⟩
    refine ((hlistFin (Finsupp.degree m')).biUnion fun ys _ =>
      (hexY_fib l').image fun dd => (dd, (0 : L × (K →₀ ℕ)), ys)).subset ?_
    rintro ⟨dd, φ, Λ₁⟩ ⟨hsum, hφ, hΛ⟩
    have hφ0 : φ = 0 := by by_contra hne; apply hφ; rw [hdiv_τY, ite_eq_right hne]
    subst hφ0
    have hΛ_mem : ∀ y ∈ Λ₁, y ∈ Yfin := fun y hy => by
      obtain ⟨hl0, a, hu⟩ := hτY_nz y.1 y.2 (hΛ y hy)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Prod.ext hl0.symm hu.symm⟩
    have hΛ_sum1 : Λ₁.sum.1 = 0 := by
      have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, y ∈ Yfin) → ys.sum.1 = 0 := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hall
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hall y (List.mem_cons_self ..))
          have hy1 : y.1 = 0 := (congrArg Prod.fst ha).symm
          simp [List.sum_cons, hy1, ih fun z hz => hall z (List.mem_cons_of_mem y hz)]
      exact haux Λ₁ hΛ_mem
    have hΛ_deg : Λ₁.length = Finsupp.degree Λ₁.sum.2 := by
      have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, y ∈ Yfin) → ys.length = Finsupp.degree ys.sum.2 := by
        intro ys; induction ys with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hall
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hall y (List.mem_cons_self ..))
          have hy2 : y.2 = Finsupp.single a 1 := (congrArg Prod.snd ha).symm
          rw [List.length_cons, List.sum_cons, Prod.snd_add, map_add, hy2,
            Finsupp.degree_single, ih fun z hz => hall z (List.mem_cons_of_mem y hz), add_comm]
      exact haux Λ₁ hΛ_mem
    have hm_eq : Λ₁.sum.2 = m' := by
      have he := congrArg Prod.snd hsum
      simp only [Prod.snd_add, Prod.snd_zero, zero_add] at he
      exact he
    have hl_eq : exY dd = l' := by simpa [hΛ_sum1] using congrArg Prod.fst hsum
    exact Set.mem_iUnion₂.mpr ⟨Λ₁, ⟨by rw [hΛ_deg, hm_eq], hΛ_mem⟩, dd, hl_eq, rfl⟩
  have hlow_MDY_target : ∀ (o α : Fin nY) (d : Wdeg) (u : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Xt.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ)))
          (P₁ : Fin nY →₀ ℕ) (i₀ : Fin nY),
          (exY dd, 0) + φ + Λ₁.sum = ((d.val, k), u) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          divisorLetterFamily wt ξY τY φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ₁, τY y.1 y.2 ≠ 0) →
          cY.repr (bulkProdOrd Xt cY (fun j => decide (dY j % 2 = 1)) BY corY
            (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 → False := by
    intro o α d u
    let W0 : ℤ := lat.1.2.2.2 d.val
    let L0 : ℕ := Finsupp.degree u
    let Kdd : ℤ := min 0 (W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ)))
    refine ⟨Kdd, fun k hk dd φ Λ₁ P₁ i₀ hsum hlen hφ hΛ hrep => ?_⟩
    have hφ0 : φ = 0 := by by_contra hne; apply hφ; rw [hdiv_τY, ite_eq_right hne]
    subst hφ0
    have hΛ_sum1 : Λ₁.sum.1 = 0 := by
      have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, τY y.1 y.2 ≠ 0) → ys.sum.1 = 0 := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hall
          have hy1 := (hτY_nz y.1 y.2 (hall y (List.mem_cons_self ..))).1
          simp [List.sum_cons, hy1, ih fun z hz => hall z (List.mem_cons_of_mem y hz)]
      exact haux Λ₁ hΛ
    have hΛ_deg : Λ₁.length = Finsupp.degree Λ₁.sum.2 := by
      have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, τY y.1 y.2 ≠ 0) →
          ys.length = Finsupp.degree ys.sum.2 := by
        intro ys; induction ys with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hall
          obtain ⟨-, a, hy2⟩ := hτY_nz y.1 y.2 (hall y (List.mem_cons_self ..))
          rw [List.length_cons, List.sum_cons, Prod.snd_add, map_add, hy2,
            Finsupp.degree_single, ih fun z hz => hall z (List.mem_cons_of_mem y hz), add_comm]
      exact haux Λ₁ hΛ
    have hex_eq : exY dd = (d.val, k) := by simpa [hΛ_sum1] using congrArg Prod.fst hsum
    have hm_eq : Λ₁.sum.2 = u := by
      have he := congrArg Prod.snd hsum
      simp only [Prod.snd_add, Prod.snd_zero, zero_add] at he
      exact he
    have hdd_mul : W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ)) ≤
        (exY dd).2 * (if Even (r : ℤ) then (2 : ℤ) else 1) :=
      hdd_lb_of_prod dd P₁ i₀ α o W0 L0 (by rw [congrArg Prod.fst hex_eq])
        (by rw [hlen, hΛ_deg, hm_eq]) hrep
    rw [congrArg Prod.snd hex_eq] at hdd_mul
    dsimp only [Kdd] at hk
    by_cases he : Even (r : ℤ)
    · rw [ite_eq_left he] at hdd_mul
      have hle0 : min 0 (W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ))) ≤ 0 := min_le_left _ _
      have hleW : min 0 (W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ))) ≤
          W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ)) := min_le_right _ _
      omega
    · rw [ite_eq_right he, mul_one] at hdd_mul
      have hleW : min 0 (W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ))) ≤
          W0 - (2 * (Dmax : ℤ) + (L0 : ℤ) * (Dmax : ℤ)) := min_le_right _ _
      omega
  have hfin_unit_div : ∀ (j : K) (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l', m') ∧
        unitColumn j s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily wt ξY τY s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τY y.1 y.2 ≠ 0}.Finite := by
    intro j l' m'
    refine ((hfin_MDY_target l' m').image fun t => (t.1, (0 : L × (K →₀ ℕ)), t.2.1, t.2.2)).subset ?_
    rintro ⟨dd, ψ, φ, Λ₁⟩ ⟨hsum, hψ, hφ, hΛ⟩
    have hψ0 : ψ = 0 := by
      by_contra hne; apply hψ; dsimp only [unitColumn]
      exact ite_eq_right fun h => hne (Prod.ext h.1 h.2)
    subst hψ0
    exact ⟨(dd, φ, Λ₁), ⟨by rw [add_zero] at hsum; exact hsum, hφ, hΛ⟩, rfl⟩
  have hwFam_supp : ∀ j l' u, l'.1 ∉ Wdeg → (wFam j l' u).coeff 0 = 0 := by
    intro j l' u hl
    dsimp only [wFam]
    by_cases hrep : ∃ i, Odd (deg i) ∧ 1 < u i
    · rw [divisorVPrime_of_repeated Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY
        (unitColumn j) l' u hrep, Polynomial.coeff_zero]
    · rw [divisorVPrime_of_not_repeated Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY
        (unitColumn j) l' u hrep, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add]
      have hbsf0 : bulkStarFamily Xt deg exY (fun _ => 1) cY dY BY corY τY 0
          (divisorLetterFamily wt ξY τY) (unitColumn j) l' u = 0 := by
        rw [bulkStarFamily_def]
        refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
        rcases s with ⟨dd, ψ, φ, Λ₁, P₁, i₀, k'⟩
        dsimp only
        by_cases hc : (exY dd, 0) + ψ + φ + Λ₁.sum = (l', u) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length
        · rw [ite_eq_left hc]
          by_cases hψ0 : ψ = 0
          · subst hψ0
            by_cases hφ0 : φ = 0
            · subst hφ0
              by_cases hΛ : ∀ y ∈ Λ₁, τY y.1 y.2 ≠ 0
              · exfalso; apply hl
                have hΛ1 : Λ₁.sum.1 = 0 := by
                  have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, τY y.1 y.2 ≠ 0) → ys.sum.1 = 0 := by
                    intro ys; induction ys with
                    | nil => intro _; rfl
                    | cons y ys ih =>
                      intro hall
                      have hy1 := (hτY_nz y.1 y.2 (hall y (List.mem_cons_self ..))).1
                      simp [List.sum_cons, hy1, ih fun z hz => hall z (List.mem_cons_of_mem y hz)]
                  exact haux Λ₁ hΛ
                have hl_eq : exY dd = l' := by simpa [hΛ1] using congrArg Prod.fst hc.1
                rw [← hl_eq]; exact hexY_mem dd
              · push Not at hΛ; obtain ⟨y, hy, hy0⟩ := hΛ
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
                have hli : idx < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
                  rw [List.length_zip, hc.2, min_self]; exact hidx
                have hmem : (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
                    Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)) := by
                  have hget : (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                      (Λ₁[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
                  rw [← hget]; exact List.getElem_mem hli
                have hprod0 : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
                    fun r => cY.repr (τY r.1.1 r.1.2) r.2).prod = 0 :=
                  List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, by rw [hy0, map_zero, Finsupp.zero_apply]⟩)
                rw [hprod0, mul_zero, zero_mul, zero_smul]
            · rw [hdiv_τY, ite_eq_right hφ0, map_zero, Finsupp.zero_apply, mul_zero, zero_smul]
          · have hu0 : unitColumn j ψ.1 ψ.2 = 0 := by
              dsimp only [unitColumn]; exact ite_eq_right fun h => hψ0 (Prod.ext h.1 h.2)
            rw [hu0, Polynomial.coeff_zero,
              bulkProdOrd_eq_zero_of_right_zero Xt cY dY BY corY hInY, map_zero, smul_zero]
        · exact ite_eq_right hc
      rw [hbsf0, Polynomial.coeff_zero]
  exact ⟨hfin_MDY_target, hlow_MDY_target, hfin_unit_div, hwFam_supp⟩

end HodgeAtoms
