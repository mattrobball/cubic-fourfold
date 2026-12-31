module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_vprime
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

/-- Finite-slice restriction commutes with the even-parity (`t = 0`) star product `bulkStarFamily`
at any odd-squarefree slice monomial, whenever the contributing source blocks at `(l, m)` (for `m`
in the coordinate support of the same degree as `n`) form a finite set. -/
theorem finiteSliceRestrictionCoefficient_bulkStarFamily_zero
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (n : K →₀ ℕ) (hn : ∀ i, Odd (degK i) → n i ≤ 1)
    (hfin : ∀ m : J →₀ ℕ,
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧
        ζ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    finiteSliceRestrictionCoefficient p c
      (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkStarFamily Y theta exponent character b deg B cor τ 0 ζ v l m else 0) n =
    bulkStarFamily Y degK exponent character b deg B cor
      (fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n') 0
      (fun l' n' => finiteSliceRestrictionCoefficient p c (ζ l') n')
      (fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n') l n := by
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let C := effectiveNumericalCurveClasses Y.structureMap
  let τK : L → (K →₀ ℕ) → HC := fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n'
  let ζK : L → (K →₀ ℕ) → HC := fun l' n' => finiteSliceRestrictionCoefficient p c (ζ l') n'
  let vK : L → (K →₀ ℕ) → Polynomial HC := fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n'
  let Lf (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => Lf j ^ m j).prod
  have hL_sq_zero : ∀ j : J, Odd (theta j) → Lf j * Lf j = 0 := by
    intro j hj
    have hXX : ∀ i₁ i₂ : K, (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁) *
        (c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) =
        -((c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) *
         (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁)) := by
      intro i₁ i₂
      by_cases h1 : c i₁ j = 0
      · simp [h1]
      · by_cases h2 : c i₂ j = 0
        · simp [h2]
        · have hp1 : p i₁ = 1 := (hc i₁ j h1).mp hj
          have hp2 : p i₂ = 1 := (hc i₂ j h2).mp hj
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c i₂ j) (c i₁ j),
            SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i₁ i₂,
            hp1, hp2, mul_one, uzpow_one]
          simp [Units.neg_smul, smul_neg]
    have hneg : Lf j * Lf j = -(Lf j * Lf j) := by
      dsimp only [Lf]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => hXX i₁ i₂
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    have hu := congrArg (fun s : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => s.coeff u) hneg
    rw [SuperMvPowerSeries.coeff_neg] at hu
    exact CharZero.eq_neg_self_iff.mp hu
  have hW_rep_zero : ∀ m : J →₀ ℕ, (∃ j, Odd (theta j) ∧ 1 < m j) → W m = 0 := by
    rintro m ⟨j, hj, hmj⟩
    have hj_mem : j ∈ m.support.sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.mem_support_iff.mpr (by omega))
    have hpow : Lf j ^ m j = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m j by omega)
      rw [hk, pow_add, pow_two, hL_sq_zero j hj, zero_mul]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hj_mem, hpow⟩)
  let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
  let Mset : Finset (J →₀ ℕ) :=
    (supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n)
  let LatTuple := C × L × L × List L
  let projLat : C × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → LatTuple :=
    fun s => (s.1, s.2.1.1, s.2.2.1.1, s.2.2.2.map Prod.fst)
  let Lset : Finset LatTuple :=
    Mset.biUnion fun m => ((hfin m).image projLat).toFinset
  let Pset (len : ℕ) : Finset (Fin N →₀ ℕ) :=
    (Finset.univ.finsupp fun _ : Fin N => Finset.range (len + 1)).filter
      (fun P₁ => (P₁.toMultiset.sort (· ≤ ·)).length = len)
  have hPset_mem : ∀ (len : ℕ) (P₁ : Fin N →₀ ℕ),
      P₁ ∈ Pset len ↔ (P₁.toMultiset.sort (· ≤ ·)).length = len := by
    intro len P₁
    rw [Finset.mem_filter, Finset.mem_finsupp_iff]
    refine ⟨fun h => h.2, fun h => ⟨⟨fun _ _ => Finset.mem_univ _, fun t _ => ?_⟩, h⟩⟩
    rw [Finset.mem_range]
    have hle : P₁ t ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
      have hcnt : P₁ t = (P₁.toMultiset.sort (· ≤ ·)).count t := by
        rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
      rw [hcnt]; exact List.count_le_length
    omega
  let IdxFin : Finset (LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N) :=
    Lset.biUnion fun q =>
      (Pset q.2.2.2.length).biUnion fun P₁ =>
        (Finset.univ : Finset (Fin N)).biUnion fun i₀ =>
          (Finset.univ : Finset (Fin N)).image fun t => (q, P₁, i₀, t)
  have hIdx_mem : ∀ (q : LatTuple) (P₁ : Fin N →₀ ℕ) (i₀ t : Fin N),
      (q, P₁, i₀, t) ∈ IdxFin ↔ q ∈ Lset ∧ (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length := by
    intro q P₁ i₀ t
    simp only [IdxFin, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨q', hq', P₁', hP₁', i₀', t', ⟨rfl, rfl, rfl, rfl⟩⟩
      exact ⟨hq', (hPset_mem _ _).mp hP₁'⟩
    · rintro ⟨hq, hlen⟩
      exact ⟨q, hq, P₁, (hPset_mem _ _).mpr hlen, i₀, t, rfl, rfl, rfl, rfl⟩
  let Qc (i₀ t : Fin N) (dd : C) (P₁ : Fin N →₀ ℕ) (o : Fin N) : ℂ :=
    b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
      (b i₀) (decide (deg i₀ % 2 = 1)) (b t) dd P₁) o
  have hW_mem_supp : ∀ (m : J →₀ ℕ) (u : K →₀ ℕ), (W m).coeff u ≠ 0 →
      m.support ⊆ supp ∧ Finsupp.degree m = Finsupp.degree u := by
    intro m u hne
    have hx : ∀ j (v' : K →₀ ℕ), (Lf j).coeff v' ≠ 0 →
        v'.sum (fun _ e => (e : ℤ) * 1) = 1 := by
      intro j v' hv'
      dsimp only [Lf] at hv'
      rw [superCoeff_sum] at hv'
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
      rw [SuperMvPowerSeries.coeff_smul] at hi
      have hv_eq : v' = Finsupp.single i 1 := by
        by_contra hne'
        exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
      rw [hv_eq, Finsupp.sum_single_index (by simp)]; simp
    have hdeg : Finsupp.degree m = Finsupp.degree u := by
      have hw := superLinearForms_prod_weight (fun _ : J => (1 : ℤ)) (fun _ : K => (1 : ℤ))
        Lf hx m (m.support.sort (· ≤ ·)) u hne
      have hL : (u.sum fun _ e => (e : ℤ) * 1) = ((Finsupp.degree u : ℕ) : ℤ) := by
        rw [Finsupp.degree_apply]; simp [Finsupp.sum]
      have hR : ((m.support.sort (· ≤ ·)).map fun j => (m j : ℤ) * 1).sum =
          ((Finsupp.degree m : ℕ) : ℤ) := by
        simp only [mul_one]
        rw [← List.sum_toFinset (fun j => (m j : ℤ)) (Finset.sort_nodup _ _),
          Finset.sort_toFinset, Finsupp.degree_apply]
        simp
      rw [hL, hR] at hw
      exact_mod_cast hw.symm
    have hsupp : m.support ⊆ supp := by
      intro j hj
      by_contra hnot
      have hLj : Lf j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hci : c i j = 0 := by
          by_contra hne0
          exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finsupp.mem_support_iff.mpr hne0⟩)
        rw [hci, zero_smul]
      have hpow : Lf j ^ m j = 0 := by
        rw [hLj, zero_pow (Finsupp.mem_support_iff.mp hj)]
      have hW0 : W m = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨j,
        (Finset.mem_sort (· ≤ ·)).mpr hj, hpow⟩)
      exact hne (by rw [hW0, SuperMvPowerSeries.coeff_zero])
    exact ⟨hsupp, hdeg⟩
  have hK_in_Lset : ∀ (dd : C) (ψ φ : L × (K →₀ ℕ)) (Λ : List (L × (K →₀ ℕ))),
      (exponent dd, 0) + ψ + φ + Λ.sum = (l, n) →
      vK ψ.1 ψ.2 ≠ 0 →
      ζK φ.1 φ.2 ≠ 0 →
      (∀ y ∈ Λ, τK y.1 y.2 ≠ 0) →
      (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := by
    intro dd ψ φ Λ hsum hvK hζK hΛK
    have hv_ex : ∃ m_v : J →₀ ℕ, m_v.support ⊆ supp ∧ Finsupp.degree m_v = Finsupp.degree ψ.2 ∧
        v ψ.1 m_v ≠ 0 := by
      dsimp only [vK] at hvK
      rw [finiteSliceRestrictionCoefficient_def] at hvK
      obtain ⟨m_v, -, hm_v⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvK
      have ⟨hs, hd⟩ := hW_mem_supp m_v ψ.2 (left_ne_zero_of_smul hm_v)
      exact ⟨m_v, hs, hd, right_ne_zero_of_smul hm_v⟩
    obtain ⟨m_v, hm_v_supp, hm_v_deg, hm_v_ne⟩ := hv_ex
    have hζ_ex : ∃ m_φ : J →₀ ℕ, m_φ.support ⊆ supp ∧ Finsupp.degree m_φ = Finsupp.degree φ.2 ∧
        ζ φ.1 m_φ ≠ 0 := by
      dsimp only [ζK] at hζK
      rw [finiteSliceRestrictionCoefficient_def] at hζK
      obtain ⟨m_φ, -, hm_φ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζK
      have ⟨hs, hd⟩ := hW_mem_supp m_φ φ.2 (left_ne_zero_of_smul hm_φ)
      exact ⟨m_φ, hs, hd, right_ne_zero_of_smul hm_φ⟩
    obtain ⟨m_φ, hm_φ_supp, hm_φ_deg, hm_φ_ne⟩ := hζ_ex
    have hΛ_ex : ∀ y ∈ Λ, ∃ m_y : J →₀ ℕ,
        m_y.support ⊆ supp ∧ Finsupp.degree m_y = Finsupp.degree y.2 ∧ τ y.1 m_y ≠ 0 := by
      intro y hy
      have hy_ne := hΛK y hy
      dsimp only [τK] at hy_ne
      rw [finiteSliceRestrictionCoefficient_def] at hy_ne
      obtain ⟨m_y, -, hm_y⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_ne
      have ⟨hs, hd⟩ := hW_mem_supp m_y y.2 (left_ne_zero_of_smul hm_y)
      exact ⟨m_y, hs, hd, right_ne_zero_of_smul hm_y⟩
    have hlist_ex : ∀ (L' : List (L × (K →₀ ℕ))),
        (∀ y ∈ L', ∃ m_y : J →₀ ℕ, m_y.support ⊆ supp ∧ Finsupp.degree m_y = Finsupp.degree y.2 ∧
          τ y.1 m_y ≠ 0) →
        ∃ ΛJ : List (L × (J →₀ ℕ)),
          ΛJ.map Prod.fst = L'.map Prod.fst ∧
          ΛJ.sum.2.support ⊆ supp ∧
          Finsupp.degree ΛJ.sum.2 = Finsupp.degree L'.sum.2 ∧
          ∀ y ∈ ΛJ, τ y.1 y.2 ≠ 0 := by
      intro L'
      induction L' with
      | nil =>
        intro _; exact ⟨[], rfl, by simp, by simp, fun _ h => by cases h⟩
      | cons y ys ih =>
        intro hys
        obtain ⟨m_y, hysupp, hydeg, hyne⟩ := hys y List.mem_cons_self
        obtain ⟨ΛJ, hfst, hsupp', hdeg', hall⟩ :=
          ih fun z hz => hys z (List.mem_cons_of_mem y hz)
        refine ⟨(y.1, m_y) :: ΛJ, by simp [hfst], ?_, ?_, ?_⟩
        · show (m_y + ΛJ.sum.2).support ⊆ supp
          exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset hysupp hsupp')
        · show Finsupp.degree (m_y + ΛJ.sum.2) = Finsupp.degree (y.2 + ys.sum.2)
          rw [map_add, map_add, hydeg, hdeg']
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hyne
          · exact hall z hz'
    obtain ⟨ΛJ, hΛJ_fst, hΛJ_supp, hΛJ_deg, hΛJ_ne⟩ := hlist_ex Λ hΛ_ex
    let m : J →₀ ℕ := m_v + m_φ + ΛJ.sum.2
    have hm_deg : Finsupp.degree m = Finsupp.degree n := by
      have hsum2 : ψ.2 + φ.2 + Λ.sum.2 = n := by
        have := congrArg Prod.snd hsum
        simpa using this
      dsimp only [m]
      rw [map_add, map_add, hm_v_deg, hm_φ_deg, hΛJ_deg, ← map_add, ← map_add, hsum2]
    have hm_supp : m.support ⊆ supp :=
      Finset.Subset.trans Finsupp.support_add
        (Finset.union_subset
          (Finset.Subset.trans Finsupp.support_add (Finset.union_subset hm_v_supp hm_φ_supp))
          hΛJ_supp)
    have hm_mem : m ∈ Mset := by
      rw [Finset.mem_filter, Finset.mem_finsupp_iff]
      refine ⟨⟨hm_supp, fun j _ => ?_⟩, hm_deg⟩
      rw [Finset.mem_range, ← hm_deg]
      exact Nat.lt_succ_of_le (by
        rw [Finsupp.degree_apply]
        by_cases hj : j ∈ m.support
        · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
        · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _)
    have hsum1 : exponent dd + ψ.1 + φ.1 + ΛJ.sum.1 = l := by
      have h1 : exponent dd + ψ.1 + φ.1 + Λ.sum.1 = l := congrArg Prod.fst hsum
      have hfst_sum : ∀ (L1 : List (L × (J →₀ ℕ))) (L2 : List (L × (K →₀ ℕ))),
          L1.map Prod.fst = L2.map Prod.fst → L1.sum.1 = L2.sum.1 := by
        intro L1 L2 hEq
        have hl1 : ∀ (L' : List (L × (J →₀ ℕ))), L'.sum.1 = (L'.map Prod.fst).sum := by
          intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
        have hl2 : ∀ (L' : List (L × (K →₀ ℕ))), L'.sum.1 = (L'.map Prod.fst).sum := by
          intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
        rw [hl1, hl2, hEq]
      rw [hfst_sum ΛJ Λ hΛJ_fst]; exact h1
    have hmem_fin : (dd, (ψ.1, m_v), (φ.1, m_φ), ΛJ) ∈
        {s : C × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
          (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
          v s.2.1.1 s.2.1.2 ≠ 0 ∧
          ζ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
          ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0} :=
      ⟨Prod.ext hsum1 (by show 0 + m_v + m_φ + ΛJ.sum.2 = m; simp [m]),
        hm_v_ne, hm_φ_ne, hΛJ_ne⟩
    refine Finset.mem_biUnion.mpr ⟨m, hm_mem, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨(dd, (ψ.1, m_v), (φ.1, m_φ), ΛJ), hmem_fin, by simp [projLat, hΛJ_fst]⟩
  -- Generic coordinate expansion of `bulkStarFamily ... 0` into `IdxFin` + `koszulListConv`.
  have hstar_expand : ∀ {J' : Type} [LinearOrder J'] (th : J' → ℤ)
      (τ' ζ' : L → (J' →₀ ℕ) → HC)
      (v' : L → (J' →₀ ℕ) → Polynomial HC)
      (m' : J' →₀ ℕ) (hm' : ∀ j, Odd (th j) → m' j ≤ 1)
      (hcov : ∀ (dd : C) (ψ φ : L × (J' →₀ ℕ)) (Λ : List (L × (J' →₀ ℕ))),
        (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') →
        v' ψ.1 ψ.2 ≠ 0 →
        ζ' φ.1 φ.2 ≠ 0 →
        (∀ y ∈ Λ, τ' y.1 y.2 ≠ 0) →
        (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset)
      (k : ℕ) (o : Fin N),
      b.repr ((bulkStarFamily Y th exponent character b deg B cor τ' 0 ζ' v' l m').coeff k) o =
        ∑ idx ∈ IdxFin,
          character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            koszulListConv th
              ((fun u => b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => b.repr (ζ' idx.1.2.2.1 u) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ' r.1 u) r.2)) m' := by
    intro J' _ th τ' ζ' v' m' hm' hcov k o
    have hfin_ms : ∀ (len : ℕ), {ms : List (J' →₀ ℕ) | ms.length = len ∧ ms.sum = m'}.Finite := by
      intro len
      suffices ∀ (k' : ℕ) (u : J' →₀ ℕ), {ms : List (J' →₀ ℕ) | ms.length = k' ∧ ms.sum = u}.Finite from
        this len m'
      intro k'
      induction k' with
      | zero =>
        intro u
        refine (Set.finite_singleton ([] : List (J' →₀ ℕ))).subset ?_
        rintro ms ⟨hlen, -⟩
        exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero hlen)
      | succ k' ih =>
        intro u
        have hsub : {ms : List (J' →₀ ℕ) | ms.length = k' + 1 ∧ ms.sum = u} ⊆
            ⋃ p ∈ (Finset.antidiagonal u : Set ((J' →₀ ℕ) × (J' →₀ ℕ))),
              (fun t => p.1 :: t) '' {t : List (J' →₀ ℕ) | t.length = k' ∧ t.sum = p.2} := by
          intro ms hms
          cases ms with
          | nil => exact absurd hms.1.symm (Nat.succ_ne_zero _)
          | cons x t =>
            rcases hms with ⟨hlen, hsum_u⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [List.sum_cons] at hsum_u
            refine Set.mem_iUnion₂.mpr ⟨(x, t.sum), ?_, t, ⟨hlen, rfl⟩, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hsum_u)
        exact ((Finset.finite_toSet (Finset.antidiagonal u)).biUnion fun p _ =>
          (ih p.2).image (fun t => p.1 :: t)).subset hsub
    let SType := C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) ×
      (Fin N →₀ ℕ) × Fin N × ℕ
    let Fterm : SType → Polynomial HC := fun s =>
      if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m') ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
        (character s.1 * bulkStarFamilySign th 0 deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
          ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun p => (b.repr (τ' p.1.1 p.1.2)) p.2).prod *
          (b.repr (ζ' s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
          Polynomial.monomial s.2.2.2.2.2.2
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
              ((v' s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
      else 0
    have hFsupp_blocks :
        {b0 : C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) |
          (exponent b0.1, 0) + b0.2.1 + b0.2.2.1 + b0.2.2.2.sum = (l, m') ∧
          v' b0.2.1.1 b0.2.1.2 ≠ 0 ∧
          ζ' b0.2.2.1.1 b0.2.2.1.2 ≠ 0 ∧
          ∀ y ∈ b0.2.2.2, τ' y.1 y.2 ≠ 0}.Finite := by
      have hsub :
          {b0 : C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) |
            (exponent b0.1, 0) + b0.2.1 + b0.2.2.1 + b0.2.2.2.sum = (l, m') ∧
            v' b0.2.1.1 b0.2.1.2 ≠ 0 ∧
            ζ' b0.2.2.1.1 b0.2.2.1.2 ≠ 0 ∧
            ∀ y ∈ b0.2.2.2, τ' y.1 y.2 ≠ 0} ⊆
          ⋃ q ∈ (Lset : Set LatTuple),
            (fun ms : List (J' →₀ ℕ) => match ms with
              | m_v :: m_φ :: ms' => (q.1, (q.2.1, m_v), (q.2.2.1, m_φ), q.2.2.2.zip ms')
              | _ => (q.1, (q.2.1, 0), (q.2.2.1, 0), [])) ''
              {ms : List (J' →₀ ℕ) | ms.length = q.2.2.2.length + 2 ∧ ms.sum = m'} := by
        rintro ⟨dd, ψ, φ, Λ⟩ ⟨hsum, hvne, hζne, hΛne⟩
        have hq := hcov dd ψ φ Λ hsum hvne hζne hΛne
        refine Set.mem_iUnion₂.mpr ⟨(dd, ψ.1, φ.1, Λ.map Prod.fst), hq,
          ψ.2 :: φ.2 :: Λ.map Prod.snd, ?_, ?_⟩
        · refine ⟨by simp, ?_⟩
          have h2 : ψ.2 + φ.2 + Λ.sum.2 = m' := by
            have := congrArg Prod.snd hsum; simpa using this
          rw [List.sum_cons, List.sum_cons, bulkListSum_snd, ← add_assoc, h2]
        · have hzip_fs : ∀ L' : List (L × (J' →₀ ℕ)), (L'.map Prod.fst).zip (L'.map Prod.snd) = L' :=
            fun L' => by induction L' with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih
          simp [hzip_fs]
      exact ((Finset.finite_toSet Lset).biUnion fun q _ =>
        (hfin_ms (q.2.2.2.length + 2)).image _).subset hsub
    have hFfin : (Function.support Fterm).Finite := by
      obtain ⟨Kdeg, hKdeg⟩ := (hFsupp_blocks.image fun b0 => (v' b0.2.1.1 b0.2.1.2).natDegree).bddAbove
      have hsub : Function.support Fterm ⊆
          ⋃ b0 ∈ hFsupp_blocks.toFinset,
            (fun r : (Fin N →₀ ℕ) × Fin N × ℕ =>
              (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1, r.2.2)) ''
              ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ
                (Set.univ ×ˢ Set.Iic Kdeg)) := by
        rintro ⟨dd, ψ, φ, Λ, P₁, i₀, k'⟩ hs
        rw [Function.mem_support] at hs
        dsimp only [Fterm] at hs
        have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
          by_contra hc; exact hs (ite_eq_right hc)
        rw [ite_eq_left hc] at hs
        have hsc := left_ne_zero_of_smul hs
        have hmo := right_ne_zero_of_smul hs
        have hvco : (v' ψ.1 ψ.2).coeff k' ≠ 0 := fun h0 => hmo (by
          rw [h0, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
        have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero])
        have hζne : ζ' φ.1 φ.2 ≠ 0 := fun h0 =>
          right_ne_zero_of_mul hsc (by rw [h0, map_zero, Finsupp.zero_apply])
        have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
          have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul hsc)
          intro y hy h0
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
          have hli : idx < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hidx
          have hmem : (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
              Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hli
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [h0, map_zero, Finsupp.zero_apply]
        have hb0_mem : (dd, ψ, φ, Λ) ∈ hFsupp_blocks.toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hζne, hΛne⟩
        refine Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ), hb0_mem, (P₁, i₀, k'), ?_, rfl⟩
        refine ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _, ?_⟩
        exact (Polynomial.le_natDegree_of_ne_zero hvco).trans
          (hKdeg (Set.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mp hb0_mem)))
      exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
        (((Finset.finite_toSet _).prod (Set.finite_univ.prod (Set.finite_Iic Kdeg))).image _)).subset hsub
    let Φ : Polynomial HC →+ ℂ :=
      (Finsupp.applyAddHom o).comp (b.repr.toLinearMap.toAddMonoidHom.comp
        (Polynomial.lcoeff HC k).toAddMonoidHom)
    have hΦ : ∀ p : Polynomial HC, Φ p = b.repr (p.coeff k) o := fun _ => rfl
    rw [show b.repr ((bulkStarFamily Y th exponent character b deg B cor τ' 0 ζ' v' l m').coeff k) o =
        Φ (bulkStarFamily Y th exponent character b deg B cor τ' 0 ζ' v' l m') from rfl,
      bulkStarFamily_def]
    change Φ (∑ᶠ s, Fterm s) = _
    rw [Φ.map_finsum hFfin]
    let Gidx (idx : LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N) (ms : List (J' →₀ ℕ)) : ℂ :=
      if ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m' then
        character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
          (((bulkKoszulSign th ((ms.flatMap fun u => u.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((ms.zip
              ((fun u => b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => b.repr (ζ' idx.1.2.2.1 u) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ' r.1 u) r.2))).map
              fun r => r.2 r.1).prod)
      else 0
    have hRHS_eq : (∑ idx ∈ IdxFin,
          character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            koszulListConv th
              ((fun u => b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => b.repr (ζ' idx.1.2.2.1 u) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ' r.1 u) r.2)) m') =
        ∑ idx ∈ IdxFin, ∑ᶠ ms : List (J' →₀ ℕ), Gidx idx ms := by
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hlen_idx : (idx.2.1.toMultiset.sort (· ≤ ·)).length = idx.1.2.2.2.length :=
        ((hIdx_mem _ _ _ _).mp hidx).2
      rw [koszulListConv_eq_sum_lists th _ m' hm', ← smul_eq_mul, smul_finsum]
      refine finsum_congr fun ms => ?_
      dsimp only [Gidx]
      have hlen_list : ((fun u => b.repr ((v' idx.1.2.1 u).coeff k) idx.2.2.2) ::
          (fun u => b.repr (ζ' idx.1.2.2.1 u) idx.2.2.1) ::
          ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
            fun r => fun u => b.repr (τ' r.1 u) r.2)).length = idx.1.2.2.2.length + 2 := by
        simp [List.length_zip, hlen_idx]
      rw [hlen_list]
      by_cases hcond : ms.length = idx.1.2.2.2.length + 2 ∧ ms.sum = m'
      · rw [ite_eq_left hcond, ite_eq_left hcond, smul_eq_mul]
      · rw [ite_eq_right hcond, ite_eq_right hcond, smul_zero]
    rw [hRHS_eq]
    let Z := C × (L × (J' →₀ ℕ)) × (L × (J' →₀ ℕ)) × List (L × (J' →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N
    let ιZ : Z → SType := fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2, k)
    have hιZ_inj : Function.Injective ιZ := by
      rintro ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h
      simp only [ιZ] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl
    rw [finsum_eq_finsum_comp_of_support ιZ hιZ_inj (fun s => Φ (Fterm s)) ?_]
    swap
    · rintro ⟨dd, ψ, φ, Λ, P₁, i₀, k'⟩ hne
      have hk' : k' = k := by
        by_contra hk'
        apply hne
        dsimp only [Fterm]
        by_cases hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length
        · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
            Finsupp.single_eq_of_ne (Ne.symm hk'), smul_zero, map_zero, Finsupp.zero_apply]
        · rw [ite_eq_right hc]; exact map_zero Φ
      exact ⟨(dd, ψ, φ, Λ, P₁, i₀), by dsimp only [ιZ]; rw [hk']⟩
    have hGfin : ∀ idx ∈ IdxFin, (Function.support (Gidx idx)).Finite := fun idx _ =>
      (hfin_ms (idx.1.2.2.2.length + 2)).subset fun ms hms => by
        by_contra hc; exact hms (ite_eq_right hc)
    let Hzt : Z × Fin N → ℂ := fun zt =>
      let z := zt.1; let t := zt.2
      if (exponent z.1, 0) + z.2.1 + z.2.2.1 + z.2.2.2.1.sum = (l, m') ∧
          (z.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = z.2.2.2.1.length then
        character z.1 * Qc z.2.2.2.2.2 t z.1 z.2.2.2.2.1 o *
          (bulkStarFamilySign th 0 deg z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 *
            ((z.2.2.2.1.zip (z.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
              fun r => (b.repr (τ' r.1.1 r.1.2)) r.2).prod *
            (b.repr (ζ' z.2.2.1.1 z.2.2.1.2)) z.2.2.2.2.2 *
            b.repr ((v' z.2.1.1 z.2.1.2).coeff k) t)
      else 0
    have hLHS_zt : (∑ᶠ z : Z, Φ (Fterm (ιZ z))) = ∑ᶠ z : Z, ∑ t : Fin N, Hzt (z, t) := by
      refine finsum_congr fun z => ?_
      obtain ⟨dd, ψ, φ, Λ, P₁, i₀⟩ := z
      dsimp only [ιZ, Fterm, Hzt]
      by_cases hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length
      · rw [ite_eq_left hc, hΦ, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial,
          Finsupp.single_eq_same,
          map_smul, Finsupp.smul_apply, smul_eq_mul,
          bulkProdOrd_right_sum Y B cor hIn b _ (b i₀) _ ((v' ψ.1 ψ.2).coeff k) dd P₁,
          map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ite_eq_left hc, map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [Qc]; ring
      · rw [ite_eq_right hc, map_zero]
        exact (Finset.sum_eq_zero fun t _ => ite_eq_right hc).symm
    rw [hLHS_zt]
    have hHzt_fin : (Function.support Hzt).Finite := by
      have hsub : Function.support Hzt ⊆
          (⋃ b0 ∈ hFsupp_blocks.toFinset,
            (fun r : (Fin N →₀ ℕ) × Fin N × Fin N =>
              ((b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, r.1, r.2.1), r.2.2)) ''
              ((Pset b0.2.2.2.length : Set (Fin N →₀ ℕ)) ×ˢ Set.univ)) := by
        rintro ⟨⟨dd, ψ, φ, Λ, P₁, i₀⟩, t⟩ hne
        rw [Function.mem_support] at hne
        dsimp only [Hzt] at hne
        have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
          by_contra hc; exact hne (ite_eq_right hc)
        rw [ite_eq_left hc] at hne
        have h1 := right_ne_zero_of_mul hne
        have hvco := right_ne_zero_of_mul h1
        have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
        have h2 := left_ne_zero_of_mul h1
        have hζne : ζ' φ.1 φ.2 ≠ 0 := fun h0 =>
          right_ne_zero_of_mul h2 (by rw [h0, map_zero, Finsupp.zero_apply])
        have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
          have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
          intro y hy h0
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
          have hli : idx < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
            rw [List.length_zip, hc.2, min_self]; exact hidx
          have hmem : (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
              Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
            have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
                (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
            rw [← hget]; exact List.getElem_mem hli
          apply hprod
          refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, ?_⟩)
          rw [h0, map_zero, Finsupp.zero_apply]
        have hb0_mem : (dd, ψ, φ, Λ) ∈ hFsupp_blocks.toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨hc.1, hvne, hζne, hΛne⟩
        exact Set.mem_iUnion₂.mpr ⟨(dd, ψ, φ, Λ), hb0_mem, (P₁, i₀, t),
          ⟨(hPset_mem _ _).mpr hc.2, Set.mem_univ _⟩, rfl⟩
      exact ((Finset.finite_toSet _).biUnion fun b0 _ =>
        (((Finset.finite_toSet _).prod Set.finite_univ).image _)).subset hsub
    have hLHS_pair : (∑ᶠ z : Z, ∑ t : Fin N, Hzt (z, t)) = ∑ᶠ zt : Z × Fin N, Hzt zt := by
      rw [finsum_curry Hzt hHzt_fin]
      refine finsum_congr fun z => (finsum_eq_sum_of_fintype _).symm
    rw [hLHS_pair]
    let IdxType := LatTuple × (Fin N →₀ ℕ) × Fin N × Fin N
    let pack : IdxType × List (J' →₀ ℕ) → ℂ := fun p => if p.1 ∈ IdxFin then Gidx p.1 p.2 else 0
    have hpack_fin : (Function.support pack).Finite := by
      have hsub : Function.support pack ⊆
          ⋃ idx ∈ (IdxFin : Set IdxType),
            (fun ms => (idx, ms)) '' Function.support (Gidx idx) := by
        rintro ⟨idx, ms⟩ h
        rw [Function.mem_support] at h
        dsimp only [pack] at h
        have hmem : idx ∈ IdxFin := by
          by_contra hnot; exact h (ite_eq_right hnot)
        rw [ite_eq_left hmem] at h
        exact Set.mem_iUnion₂.mpr ⟨idx, hmem, ms, h, rfl⟩
      exact ((Finset.finite_toSet IdxFin).biUnion fun idx hidx =>
        (hGfin idx hidx).image _).subset hsub
    have hRHS_pack : (∑ idx ∈ IdxFin, ∑ᶠ ms : List (J' →₀ ℕ), Gidx idx ms) =
        ∑ᶠ p : IdxType × List (J' →₀ ℕ), pack p := by
      rw [finsum_curry pack hpack_fin]
      have hsupp_idx : Function.support (fun idx : IdxType => ∑ᶠ ms, pack (idx, ms)) ⊆ ↑IdxFin := by
        intro idx hne
        rw [Function.mem_support] at hne
        by_contra hnot
        apply hne
        refine finsum_eq_zero_of_forall_eq_zero fun ms => ite_eq_right hnot
      rw [finsum_eq_sum_of_support_subset _ hsupp_idx]
      refine Finset.sum_congr rfl fun idx hidx => finsum_congr fun ms => ?_
      exact (ite_eq_left hidx).symm
    rw [hRHS_pack]
    let S_L : Finset (Z × Fin N) := hHzt_fin.toFinset
    let S_R : Finset (IdxType × List (J' →₀ ℕ)) := hpack_fin.toFinset
    rw [finsum_eq_sum_of_support_subset Hzt (s := S_L)
          (fun x hx => Finset.mem_coe.mpr (hHzt_fin.mem_toFinset.mpr hx)),
      finsum_eq_sum_of_support_subset pack (s := S_R)
          (fun x hx => Finset.mem_coe.mpr (hpack_fin.mem_toFinset.mpr hx))]
    let bwd : IdxType × List (J' →₀ ℕ) → Z × Fin N := fun p =>
      match p.2 with
      | m_v :: m_φ :: ms' =>
        ((p.1.1.1, (p.1.1.2.1, m_v), (p.1.1.2.2.1, m_φ),
          p.1.1.2.2.2.zip ms', p.1.2.1, p.1.2.2.1), p.1.2.2.2)
      | _ => ((p.1.1.1, (p.1.1.2.1, 0), (p.1.1.2.2.1, 0), [], p.1.2.1, p.1.2.2.1), p.1.2.2.2)
    have hval_match : ∀ (dd : C) (ψ φ : L × (J' →₀ ℕ)) (Λ : List (L × (J' →₀ ℕ)))
        (P₁ : Fin N →₀ ℕ) (i₀ t : Fin N),
        (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') →
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length →
        Hzt ((dd, ψ, φ, Λ, P₁, i₀), t) =
          Gidx ((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t)
            (ψ.2 :: φ.2 :: Λ.map Prod.snd) := by
      intro dd ψ φ Λ P₁ i₀ t hsum hlen
      have hlen_ms : (ψ.2 :: φ.2 :: Λ.map Prod.snd).length = (Λ.map Prod.fst).length + 2 := by
        simp
      have hsum_ms : (ψ.2 :: φ.2 :: Λ.map Prod.snd).sum = m' := by
        have h2 : ψ.2 + φ.2 + Λ.sum.2 = m' := by
          have := congrArg Prod.snd hsum; simpa using this
        rw [List.sum_cons, List.sum_cons, bulkListSum_snd, ← add_assoc, h2]
      dsimp only [Hzt, Gidx]
      rw [ite_eq_left ⟨hsum, hlen⟩, ite_eq_left ⟨hlen_ms, hsum_ms⟩]
      have hflat : ((ψ.2 :: φ.2 :: Λ.map Prod.snd).flatMap fun u => u.toMultiset.sort (· ≤ ·)) =
          ((ψ :: φ :: Λ).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) := by
        simp [List.flatMap_cons, List.flatMap_map]
      have hzip_prod : (((Λ.map Prod.snd).zip
            (((Λ.map Prod.fst).zip (P₁.toMultiset.sort (· ≤ ·))).map
              fun r => fun u => b.repr (τ' r.1 u) r.2)).map
            fun r => r.2 r.1).prod =
          ((Λ.zip (P₁.toMultiset.sort (· ≤ ·))).map fun r => b.repr (τ' r.1.1 r.1.2) r.2).prod := by
        congr 1
        refine List.ext_getElem ?_ ?_
        · simp [List.length_zip, hlen]
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_zip]
      rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons,
        List.prod_cons, List.prod_cons, hflat, hzip_prod,
        bulkStarFamilySign_of_even th 0 ⟨0, rfl⟩, bulkStarSignIn_def]
      ring
    have hLset_sum : ∀ q ∈ Lset, exponent q.1 + q.2.1 + q.2.2.1 + q.2.2.2.sum = l := by
      intro q hq
      obtain ⟨m0, -, hq'⟩ := Finset.mem_biUnion.mp hq
      rw [Set.Finite.mem_toFinset] at hq'
      obtain ⟨s, hs, rfl⟩ := hq'
      have h1 : exponent s.1 + s.2.1.1 + s.2.2.1.1 + s.2.2.2.sum.1 = l :=
        congrArg Prod.fst hs.1
      have hfst : ∀ L' : List (L × (J →₀ ℕ)), L'.sum.1 = (L'.map Prod.fst).sum := by
        intro L'; induction L' with | nil => rfl | cons x xs ih => exact congrArg (x.1 + ·) ih
      dsimp only [projLat]
      rw [← hfst]; exact h1
    have hzip_sum1 : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
        (ls.zip ms').sum.1 = ls.sum ∧ (ls.zip ms').sum.2 = ms'.sum := by
      intro ls ms' hlen
      induction ls generalizing ms' with
      | nil => cases ms' with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases ms' with
        | nil => simp at hlen
        | cons y ys =>
          obtain ⟨h1, h2⟩ := ih ys (by simpa using hlen)
          exact ⟨congrArg (x + ·) h1, congrArg (y + ·) h2⟩
    have hzip_fst : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
        (ls.zip ms').map Prod.fst = ls := by
      intro ls ms' hlen
      induction ls generalizing ms' with
      | nil => cases ms' with | nil => rfl | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases ms' with
        | nil => simp at hlen
        | cons y ys => exact congrArg (x :: ·) (ih ys (by simpa using hlen))
    have hzip_snd : ∀ (ls : List L) (ms' : List (J' →₀ ℕ)), ls.length = ms'.length →
        (ls.zip ms').map Prod.snd = ms' := by
      intro ls ms' hlen
      induction ls generalizing ms' with
      | nil => cases ms' with | nil => rfl | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases ms' with
        | nil => simp at hlen
        | cons y ys => exact congrArg (y :: ·) (ih ys (by simpa using hlen))
    symm
    refine Finset.sum_bij (fun p _ => bwd p) ?_ ?_ ?_ ?_
    · intro p hp
      have hpne : pack p ≠ 0 := (Set.Finite.mem_toFinset _).mp hp
      rcases p with ⟨⟨⟨dd, l_v, l_φ, ls⟩, P₁, i₀, t⟩, ms⟩
      dsimp only [pack] at hpne
      have hidx : ((dd, l_v, l_φ, ls), P₁, i₀, t) ∈ IdxFin := by
        by_contra hnot; exact hpne (ite_eq_right hnot)
      rw [ite_eq_left hidx] at hpne
      dsimp only [Gidx] at hpne
      have hms : ms.length = ls.length + 2 ∧ ms.sum = m' := by
        by_contra hnot; exact hpne (ite_eq_right hnot)
      rcases ms with _ | ⟨m_v, _ | ⟨m_φ, ms'⟩⟩
      · simp at hms
      · simp at hms
      · have hlen_ms' : ls.length = ms'.length := by simp at hms; omega
        have hidx_parts := (hIdx_mem (dd, l_v, l_φ, ls) P₁ i₀ t).mp hidx
        have hsum_pair : (exponent dd, (0 : J' →₀ ℕ)) + (l_v, m_v) + (l_φ, m_φ) +
            (ls.zip ms').sum = (l, m') := by
          obtain ⟨h1, h2⟩ := hzip_sum1 ls ms' hlen_ms'
          apply Prod.ext
          · show exponent dd + l_v + l_φ + (ls.zip ms').sum.1 = l
            rw [h1]; exact hLset_sum _ hidx_parts.1
          · show 0 + m_v + m_φ + (ls.zip ms').sum.2 = m'
            rw [h2, zero_add]
            simpa [List.sum_cons, add_assoc] using hms.2
        have hlen_P : (P₁.toMultiset.sort (· ≤ ·)).length = (ls.zip ms').length := by
          rw [List.length_zip, hlen_ms', min_self, ← hlen_ms']; exact hidx_parts.2
        have hmatch := hval_match dd (l_v, m_v) (l_φ, m_φ) (ls.zip ms') P₁ i₀ t hsum_pair hlen_P
        rw [hzip_fst ls ms' hlen_ms', hzip_snd ls ms' hlen_ms'] at hmatch
        have hne : Hzt (bwd (((dd, l_v, l_φ, ls), P₁, i₀, t), m_v :: m_φ :: ms')) ≠ 0 := by
          change Hzt ((dd, (l_v, m_v), (l_φ, m_φ), ls.zip ms', P₁, i₀), t) ≠ 0
          rw [hmatch]
          exact hpne
        exact (Set.Finite.mem_toFinset _).mpr hne
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1ne : pack p₁ ≠ 0 := (Set.Finite.mem_toFinset _).mp hp₁
      have hp2ne : pack p₂ ≠ 0 := (Set.Finite.mem_toFinset _).mp hp₂
      rcases p₁ with ⟨⟨⟨dd1, l_v1, l_φ1, ls1⟩, P₁1, i₀1, t1⟩, ms1⟩
      rcases p₂ with ⟨⟨⟨dd2, l_v2, l_φ2, ls2⟩, P₁2, i₀2, t2⟩, ms2⟩
      have hidx1 : ((dd1, l_v1, l_φ1, ls1), P₁1, i₀1, t1) ∈ IdxFin := by
        by_contra hnot; exact hp1ne (ite_eq_right hnot)
      have hidx2 : ((dd2, l_v2, l_φ2, ls2), P₁2, i₀2, t2) ∈ IdxFin := by
        by_contra hnot; exact hp2ne (ite_eq_right hnot)
      dsimp only [pack] at hp1ne hp2ne
      rw [ite_eq_left hidx1] at hp1ne; rw [ite_eq_left hidx2] at hp2ne
      have hms1 : ms1.length = ls1.length + 2 ∧ ms1.sum = m' := by
        by_contra hnot; exact hp1ne (ite_eq_right hnot)
      have hms2 : ms2.length = ls2.length + 2 ∧ ms2.sum = m' := by
        by_contra hnot; exact hp2ne (ite_eq_right hnot)
      rcases ms1 with _ | ⟨mv1, _ | ⟨mφ1, ms1'⟩⟩
      · simp at hms1
      · simp at hms1
      rcases ms2 with _ | ⟨mv2, _ | ⟨mφ2, ms2'⟩⟩
      · simp at hms2
      · simp at hms2
      have hlen1 : ls1.length = ms1'.length := by simp at hms1; omega
      have hlen2 : ls2.length = ms2'.length := by simp at hms2; omega
      have hheq : ((dd1, (l_v1, mv1), (l_φ1, mφ1), ls1.zip ms1', P₁1, i₀1), t1) =
          ((dd2, (l_v2, mv2), (l_φ2, mφ2), ls2.zip ms2', P₁2, i₀2), t2) := heq
      have hdd : dd1 = dd2 := congrArg (fun x => x.1.1) hheq
      have hlv : l_v1 = l_v2 := congrArg (fun x => x.1.2.1.1) hheq
      have hmv : mv1 = mv2 := congrArg (fun x => x.1.2.1.2) hheq
      have hlφ : l_φ1 = l_φ2 := congrArg (fun x => x.1.2.2.1.1) hheq
      have hmφ : mφ1 = mφ2 := congrArg (fun x => x.1.2.2.1.2) hheq
      have hzip : ls1.zip ms1' = ls2.zip ms2' := congrArg (fun x => x.1.2.2.2.1) hheq
      have hP1 : P₁1 = P₁2 := congrArg (fun x => x.1.2.2.2.2.1) hheq
      have hi0 : i₀1 = i₀2 := congrArg (fun x => x.1.2.2.2.2.2) hheq
      have ht : t1 = t2 := congrArg Prod.snd hheq
      have hls_eq : ls1 = ls2 := by
        have := congrArg (List.map Prod.fst) hzip
        rwa [hzip_fst ls1 ms1' hlen1, hzip_fst ls2 ms2' hlen2] at this
      have hms_eq : ms1' = ms2' := by
        have := congrArg (List.map Prod.snd) hzip
        rwa [hzip_snd ls1 ms1' hlen1, hzip_snd ls2 ms2' hlen2] at this
      exact Prod.ext
        (Prod.ext (Prod.ext hdd (Prod.ext hlv (Prod.ext hlφ hls_eq)))
          (Prod.ext hP1 (Prod.ext hi0 ht)))
        (congrArg₂ List.cons hmv (congrArg₂ List.cons hmφ hms_eq))
    · rintro ⟨⟨dd, ψ, φ, Λ, P₁, i₀⟩, t⟩ hmem
      have hne : Hzt ((dd, ψ, φ, Λ, P₁, i₀), t) ≠ 0 := (Set.Finite.mem_toFinset _).mp hmem
      dsimp only [Hzt] at hne
      have hc : (exponent dd, 0) + ψ + φ + Λ.sum = (l, m') ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ.length := by
        by_contra hc; exact hne (ite_eq_right hc)
      rw [ite_eq_left hc] at hne
      have h1 := right_ne_zero_of_mul hne
      have hvco := right_ne_zero_of_mul h1
      have hvne : v' ψ.1 ψ.2 ≠ 0 := fun h0 => hvco (by rw [h0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply])
      have h2 := left_ne_zero_of_mul h1
      have hζne : ζ' φ.1 φ.2 ≠ 0 := fun h0 =>
        right_ne_zero_of_mul h2 (by rw [h0, map_zero, Finsupp.zero_apply])
      have hΛne : ∀ y ∈ Λ, τ' y.1 y.2 ≠ 0 := by
        have hprod := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
        intro y hy h0
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hy
        have hli : idx < (Λ.zip (P₁.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]; exact hidx
        have hmem' : (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) ∈
            Λ.zip (P₁.toMultiset.sort (· ≤ ·)) := by
          have hget : (Λ.zip (P₁.toMultiset.sort (· ≤ ·)))[idx]'hli =
              (Λ[idx]'hidx, (P₁.toMultiset.sort (· ≤ ·))[idx]'(hc.2.symm ▸ hidx)) := List.getElem_zip
          rw [← hget]; exact List.getElem_mem hli
        apply hprod
        refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem', ?_⟩)
        rw [h0, map_zero, Finsupp.zero_apply]
      have hq : (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := hcov dd ψ φ Λ hc.1 hvne hζne hΛne
      have hidx : ((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t) ∈ IdxFin :=
        (hIdx_mem _ _ _ _).mpr ⟨hq, by rw [List.length_map]; exact hc.2⟩
      have hmatch := hval_match dd ψ φ Λ P₁ i₀ t hc.1 hc.2
      refine ⟨(((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t), ψ.2 :: φ.2 :: Λ.map Prod.snd), ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]
        show pack (((dd, ψ.1, φ.1, Λ.map Prod.fst), P₁, i₀, t), ψ.2 :: φ.2 :: Λ.map Prod.snd) ≠ 0
        dsimp only [pack]
        rw [ite_eq_left hidx, ← hmatch]
        exact (Set.Finite.mem_toFinset _).mp hmem
      · have hzip_self : ∀ L' : List (L × (J' →₀ ℕ)), (L'.map Prod.fst).zip (L'.map Prod.snd) = L' :=
          fun L' => by induction L' with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih
        dsimp only [bwd]
        rw [hzip_self Λ]
    · intro p hp
      have hpne : pack p ≠ 0 := (Set.Finite.mem_toFinset _).mp hp
      rcases p with ⟨⟨⟨dd, l_v, l_φ, ls⟩, P₁, i₀, t⟩, ms⟩
      dsimp only [pack] at hpne
      have hidx : ((dd, l_v, l_φ, ls), P₁, i₀, t) ∈ IdxFin := by
        by_contra hnot; exact hpne (ite_eq_right hnot)
      rw [ite_eq_left hidx] at hpne
      have hms : ms.length = ls.length + 2 ∧ ms.sum = m' := by
        by_contra hnot; exact hpne (ite_eq_right hnot)
      rcases ms with _ | ⟨m_v, _ | ⟨m_φ, ms'⟩⟩
      · simp at hms
      · simp at hms
      · have hlen_ms' : ls.length = ms'.length := by simp at hms; omega
        have hidx_parts := (hIdx_mem (dd, l_v, l_φ, ls) P₁ i₀ t).mp hidx
        have hsum_pair : (exponent dd, (0 : J' →₀ ℕ)) + (l_v, m_v) + (l_φ, m_φ) +
            (ls.zip ms').sum = (l, m') := by
          obtain ⟨h1, h2⟩ := hzip_sum1 ls ms' hlen_ms'
          apply Prod.ext
          · show exponent dd + l_v + l_φ + (ls.zip ms').sum.1 = l
            rw [h1]; exact hLset_sum _ hidx_parts.1
          · show 0 + m_v + m_φ + (ls.zip ms').sum.2 = m'
            rw [h2, zero_add]
            simpa [List.sum_cons, add_assoc] using hms.2
        have hlen_P : (P₁.toMultiset.sort (· ≤ ·)).length = (ls.zip ms').length := by
          rw [List.length_zip, hlen_ms', min_self, ← hlen_ms']; exact hidx_parts.2
        have hmatch := hval_match dd (l_v, m_v) (l_φ, m_φ) (ls.zip ms') P₁ i₀ t hsum_pair hlen_P
        rw [hzip_fst ls ms' hlen_ms', hzip_snd ls ms' hlen_ms'] at hmatch
        dsimp only [pack, bwd]
        rw [ite_eq_left hidx, ← hmatch]
  -- Finish by comparing each polynomial coefficient `k` and basis coordinate `o`.
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  refine b.repr.injective (Finsupp.ext fun o => ?_)
  have hcoord_res : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f : (J →₀ ℕ) → M)
      (φ : M →ₗ[ℂ] ℂ) (u : K →₀ ℕ),
      φ (finiteSliceRestrictionCoefficient p c f u) =
        finiteSliceRestrictionCoefficient p c (fun m => φ (f m)) u := by
    intro M _ _ f φ u
    rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def, map_sum]
    refine Finset.sum_congr rfl fun m _ => map_smul φ _ _
  let coordMap : Polynomial HC →ₗ[ℂ] ℂ :=
    (Finsupp.lapply o).comp (b.repr.toLinearMap.comp ((Polynomial.lcoeff HC k).restrictScalars ℂ))
  change coordMap (finiteSliceRestrictionCoefficient p c
      (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkStarFamily Y theta exponent character b deg B cor τ 0 ζ v l m else 0) n) =
    b.repr ((bulkStarFamily Y degK exponent character b deg B cor τK 0 ζK vK l n).coeff k) o
  rw [hcoord_res _ coordMap n,
    hstar_expand degK τK ζK vK n hn hK_in_Lset k o]
  have hLHS_exp : finiteSliceRestrictionCoefficient p c
      (fun m => coordMap (if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkStarFamily Y theta exponent character b deg B cor τ 0 ζ v l m else 0)) n =
    ∑ idx ∈ IdxFin,
      character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
        finiteSliceRestrictionCoefficient p c
          (koszulListConv theta
            ((fun u => b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
             (fun u => b.repr (ζ idx.1.2.2.1 u) idx.2.2.1) ::
             ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                fun r => fun u => b.repr (τ r.1 u) r.2))) n := by
    rw [finiteSliceRestrictionCoefficient_def]
    have hterm_eq : ∀ m ∈ Mset,
        (W m).coeff n • coordMap (if ∀ j, Odd (theta j) → m j ≤ 1 then
          bulkStarFamily Y theta exponent character b deg B cor τ 0 ζ v l m else 0) =
        ∑ idx ∈ IdxFin,
          character idx.1.1 * Qc idx.2.2.1 idx.2.2.2 idx.1.1 idx.2.1 o *
            ((W m).coeff n • koszulListConv theta
              ((fun u => b.repr ((v idx.1.2.1 u).coeff k) idx.2.2.2) ::
               (fun u => b.repr (ζ idx.1.2.2.1 u) idx.2.2.1) ::
               ((idx.1.2.2.2.zip (idx.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => fun u => b.repr (τ r.1 u) r.2)) m) := by
      intro m hm
      by_cases hm_sq : ∀ j, Odd (theta j) → m j ≤ 1
      · rw [ite_eq_left hm_sq]
        have hcovJ : ∀ (dd : C) (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))),
            (exponent dd, 0) + ψ + φ + Λ.sum = (l, m) →
            v ψ.1 ψ.2 ≠ 0 → ζ φ.1 φ.2 ≠ 0 → (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
            (dd, ψ.1, φ.1, Λ.map Prod.fst) ∈ Lset := by
          intro dd ψ φ Λ hsum hvne hζne hΛne
          refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
          rw [Set.Finite.mem_toFinset]
          exact ⟨(dd, ψ, φ, Λ), ⟨hsum, hvne, hζne, hΛne⟩, rfl⟩
        change (W m).coeff n •
            b.repr ((bulkStarFamily Y theta exponent character b deg B cor τ 0 ζ v l m).coeff k) o = _
        rw [hstar_expand theta τ ζ v m hm_sq hcovJ k o, Finset.smul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [smul_eq_mul]; ring
      · have hrep : ∃ j, Odd (theta j) ∧ 1 < m j := by push Not at hm_sq; exact hm_sq
        have hW0 : (W m).coeff n = 0 := by rw [hW_rep_zero m hrep, SuperMvPowerSeries.coeff_zero]
        rw [hW0, zero_smul]
        exact (Finset.sum_eq_zero fun idx _ => by rw [zero_smul, mul_zero]).symm
    change (∑ m ∈ Mset, (W m).coeff n • coordMap _) = _
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Finset.mul_sum, finiteSliceRestrictionCoefficient_def]
  rw [hLHS_exp]
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  rw [finiteSliceRestrictionCoefficient_koszulListConv p degK theta hp c hc _ n]
  congr 1
  simp only [List.map_cons, List.map_map]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_)
  · funext u
    exact (hcoord_res (v idx.1.2.1)
      ((Finsupp.lapply idx.2.2.2).comp (b.repr.toLinearMap.comp ((Polynomial.lcoeff HC k).restrictScalars ℂ))) u).symm
  · funext u
    exact (hcoord_res (ζ idx.1.2.2.1)
      ((Finsupp.lapply idx.2.2.1).comp b.repr.toLinearMap) u).symm
  · refine List.map_congr_left fun r _ => ?_
    funext u
    exact (hcoord_res (τ r.1) ((Finsupp.lapply r.2).comp b.repr.toLinearMap) u).symm

/-- Finite-slice restriction commutes with `divisorVPrime` whenever the contributing source blocks
for `divisorLetterFamily η D τ` at `(l, m)` form a finite set. -/
theorem finiteSliceRestrictionCoefficient_divisorVPrime
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (l : L) (n : K →₀ ℕ)
    (hfin : ∀ m : J →₀ ℕ,
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
          (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v s.2.1.1 s.2.1.2 ≠ 0 ∧
        divisorLetterFamily η D τ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite) :
    finiteSliceRestrictionCoefficient p c
      (divisorVPrime Y theta exponent character b deg B cor η D τ v l) n =
    divisorVPrime Y degK exponent character b deg B cor η D
      (fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n')
      (fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n') l n := by
  let Lf (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => Lf j ^ m j).prod
  have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (degK i) → u i ≤ 1 := fun u => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  by_cases hn : ∀ i, Odd (degK i) → n i ≤ 1
  swap
  · have hrep : ∃ i, Odd (degK i) ∧ 1 < n i := by push Not at hn; exact hn
    rw [divisorVPrime_of_repeated Y degK exponent character b deg B cor η D _ _ l n hrep]
    have hnsq : ¬ OddSquarefree p n := fun h => by
      obtain ⟨i, hi, hlt⟩ := hrep
      have := (hsq_iff n).mp h i hi; omega
    rw [finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_eq_zero fun m _ => ?_
    change (W m).coeff n • _ = 0
    rw [(W m).coeff_eq_zero_of_not_oddSquarefree hnsq, zero_smul]
  have hL_sq_zero : ∀ j : J, Odd (theta j) → Lf j * Lf j = 0 := by
    intro j hj
    have hXX : ∀ i₁ i₂ : K, (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁) *
        (c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) =
        -((c i₂ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₂) *
         (c i₁ j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i₁)) := by
      intro i₁ i₂
      by_cases h1 : c i₁ j = 0
      · simp [h1]
      · by_cases h2 : c i₂ j = 0
        · simp [h2]
        · have hp1 : p i₁ = 1 := (hc i₁ j h1).mp hj
          have hp2 : p i₂ = 1 := (hc i₂ j h2).mp hj
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c i₂ j) (c i₁ j),
            SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i₁ i₂,
            hp1, hp2, mul_one, uzpow_one]
          simp [Units.neg_smul, smul_neg]
    have hneg : Lf j * Lf j = -(Lf j * Lf j) := by
      dsimp only [Lf]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => hXX i₁ i₂
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    have hu := congrArg (fun s : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => s.coeff u) hneg
    rw [SuperMvPowerSeries.coeff_neg] at hu
    exact CharZero.eq_neg_self_iff.mp hu
  have hW_rep_zero : ∀ m : J →₀ ℕ, (∃ j, Odd (theta j) ∧ 1 < m j) → W m = 0 := by
    rintro m ⟨j, hj, hmj⟩
    have hj_mem : j ∈ m.support.sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.mem_support_iff.mpr (by omega))
    have hpow : Lf j ^ m j = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m j by omega)
      rw [hk, pow_add, pow_two, hL_sq_zero j hj, zero_mul]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hj_mem, hpow⟩)
  have hnot_rep : ¬ ∃ i, Odd (degK i) ∧ 1 < n i := by
    rintro ⟨i, hoi, hgt⟩; have := hn i hoi; omega
  rw [divisorVPrime_of_not_repeated Y degK exponent character b deg B cor η D _ _ l n hnot_rep]
  have hdrop : finiteSliceRestrictionCoefficient p c
      (divisorVPrime Y theta exponent character b deg B cor η D τ v l) n =
      Polynomial.X * (η l • finiteSliceRestrictionCoefficient p c (v l) n) +
        finiteSliceRestrictionCoefficient p c
          (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkStarFamily Y theta exponent character b deg B cor τ 0
              (divisorLetterFamily η D τ) v l m else 0) n := by
    rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def,
      finiteSliceRestrictionCoefficient_def, Finset.smul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
    · have h0 : (W m).coeff n = 0 := by rw [hW_rep_zero m hrep, SuperMvPowerSeries.coeff_zero]
      change (W m).coeff n • _ =
        Polynomial.X * (η l • ((W m).coeff n • v l m)) + (W m).coeff n • _
      rw [h0, zero_smul, zero_smul, zero_smul, smul_zero, mul_zero, add_zero]
    · have hm : ∀ j, Odd (theta j) → m j ≤ 1 := by
        intro j hj; by_contra hgt; exact hrep ⟨j, hj, by omega⟩
      rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
        ite_eq_left hm, smul_add]
      congr 1
      rw [← mul_smul_comm, smul_comm]
  rw [hdrop, finiteSliceRestrictionCoefficient_bulkStarFamily_zero Y p degK theta hp c hc
    exponent character b deg B cor hIn τ (divisorLetterFamily η D τ) v l n hn hfin]
  congr 1
  have hlet : (fun l' n' => finiteSliceRestrictionCoefficient p c (divisorLetterFamily η D τ l') n') =
      divisorLetterFamily η D (fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n') := by
    funext l' n'
    rw [finiteSliceRestrictionCoefficient_def, divisorLetterFamily_def,
      finiteSliceRestrictionCoefficient_def]
    simp_rw [divisorLetterFamily_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    · by_cases hl0 : l' = 0
      · subst hl0
        by_cases hn0 : n' = 0
        · subst hn0
          have h0mem : (0 : J →₀ ℕ) ∈ ((Finset.univ.biUnion fun α => (c α).support).finsupp
              fun _ => Finset.range (Finsupp.degree (0 : K →₀ ℕ) + 1)).filter
              (fun m => Finsupp.degree m = Finsupp.degree (0 : K →₀ ℕ)) := by
            rw [Finset.mem_filter, Finset.mem_finsupp_iff]
            exact ⟨⟨by simp, fun _ _ => by simp⟩, rfl⟩
          rw [Finset.sum_eq_single_of_mem 0 h0mem (fun m _ hm0 => by
            simp [Prod.mk_eq_zero, hm0])]
          simp only [Prod.mk_eq_zero, and_self, ↓reduceIte, Finsupp.support_zero, Finset.sort_empty,
            List.map_nil, List.prod_nil, SuperMvPowerSeries.coeff_one, one_smul]
        · rw [ite_eq_right (by simp [hn0])]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hdegm : Finsupp.degree m = Finsupp.degree n' := (Finset.mem_filter.mp hm).2
          have hm0 : m ≠ 0 := by
            intro h0; subst h0
            have hd0 : Finsupp.degree n' = 0 := by simpa using hdegm.symm
            exact hn0 ((Finsupp.degree_eq_zero_iff n').mp hd0)
          simp [Prod.mk_eq_zero, hm0]
      · rw [ite_eq_right (by simp [hl0])]
        refine Finset.sum_eq_zero fun m _ => by simp [Prod.mk_eq_zero, hl0]
  rw [hlet]

/-- Finiteness of the contributing divisor-derivative star-product blocks when curve exponents,
`τ` (with `τ 0 0 = 0`), and a lattice-shifted `v` are supported inside an additive submonoid
whose elements admit only finitely many decompositions into lists of nonzero elements. -/
theorem divisorStarBlocks_finite_of_submonoid
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfin : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpMem : ∀ d, (exponent d, (0 : J →₀ ℕ)) ∈ A)
    (hexpFib : ∀ x : L, {d | exponent d = x}.Finite)
    (hτA : ∀ l m, τ l m ≠ 0 → (l, m) ∈ A)
    (hτ0 : τ 0 0 = 0)
    (shift : L)
    (hvA : ∀ l m, v l m ≠ 0 → (l + shift, m) ∈ A)
    (l : L) (m : J →₀ ℕ) :
    {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
        (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
      (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
      v s.2.1.1 s.2.1.2 ≠ 0 ∧
      divisorLetterFamily η D τ s.2.2.1.1 s.2.2.1.2 ≠ 0 ∧
      ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite := by
  have hζA : ∀ y : L × (J →₀ ℕ), divisorLetterFamily η D τ y.1 y.2 ≠ 0 → y ∈ A := by
    intro y hy
    by_cases h0 : y = 0
    · rw [h0]; exact A.zero_mem
    · apply hτA y.1 y.2
      intro hτ
      apply hy
      rw [divisorLetterFamily_def, hτ, smul_zero, zero_add, ite_eq_right h0]
  have hfilter_sum : ∀ l0 : List (L × (J →₀ ℕ)),
      (l0.filter fun y => decide (y ≠ 0)).sum = l0.sum := by
    intro l0
    induction l0 with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx; rw [List.filter_cons_of_neg (by simp), List.sum_cons, ih]; simp
      · rw [List.filter_cons_of_pos (by simp [hx]), List.sum_cons, List.sum_cons, ih]
  by_cases hxA : (l + shift, m) ∈ A
  · set F0 := (hAfin (l + shift, m) hxA).toFinset with hF0
    set ElemFin : Finset (L × (J →₀ ℕ)) := insert 0 (F0.biUnion fun L0 => L0.toFinset)
    set VFin : Finset (L × (J →₀ ℕ)) := ElemFin.image fun y => (y.1 - shift, y.2)
    set ListsFin : Finset (List (L × (J →₀ ℕ))) := F0.biUnion fun L0 => L0.sublists.toFinset
    set Vals : Finset L := (VFin ×ˢ ElemFin ×ˢ ListsFin).image fun t =>
      l - (t.1.1 + t.2.1.1 + t.2.2.sum.1)
    set DFin : Finset (effectiveNumericalCurveClasses Y.structureMap) :=
      Vals.biUnion fun val => (hexpFib val).toFinset
    have hprod : ((DFin : Set (effectiveNumericalCurveClasses Y.structureMap)) ×ˢ
        (VFin : Set (L × (J →₀ ℕ))) ×ˢ (ElemFin : Set (L × (J →₀ ℕ))) ×ˢ
        (ListsFin : Set (List (L × (J →₀ ℕ))))).Finite :=
      (Finset.finite_toSet DFin).prod ((Finset.finite_toSet VFin).prod
        ((Finset.finite_toSet ElemFin).prod (Finset.finite_toSet ListsFin)))
    refine hprod.subset ?_
    rintro ⟨dd, ψ, φ, Λ⟩ ⟨hsum, hvne, hζne, hΛne⟩
    have hψA : (ψ.1 + shift, ψ.2) ∈ A := hvA ψ.1 ψ.2 hvne
    have hφA : φ ∈ A := hζA φ hζne
    have hΛA : ∀ y ∈ Λ, y ∈ A ∧ y ≠ 0 := fun y hy =>
      ⟨hτA y.1 y.2 (hΛne y hy), fun hy0 => hΛne y hy (by rw [hy0]; exact hτ0)⟩
    let L0 : List (L × (J →₀ ℕ)) :=
      ((exponent dd, 0) :: (ψ.1 + shift, ψ.2) :: φ :: Λ).filter fun y => decide (y ≠ 0)
    have hL0sum : L0.sum = (l + shift, m) := by
      dsimp only [L0]
      rw [hfilter_sum, List.sum_cons, List.sum_cons, List.sum_cons, ← add_assoc, ← add_assoc]
      apply Prod.ext
      · have h1 : exponent dd + ψ.1 + φ.1 + Λ.sum.1 = l := congrArg Prod.fst hsum
        show exponent dd + (ψ.1 + shift) + φ.1 + Λ.sum.1 = l + shift
        rw [← h1]; abel
      · have h2 : (0 : J →₀ ℕ) + ψ.2 + φ.2 + Λ.sum.2 = m := congrArg Prod.snd hsum
        exact h2
    have hL0mem : L0 ∈ F0 := by
      rw [hF0, Set.Finite.mem_toFinset]
      refine ⟨fun y hy => ?_, hL0sum⟩
      rw [List.mem_filter] at hy
      refine ⟨?_, of_decide_eq_true hy.2⟩
      simp only [List.mem_cons] at hy
      rcases hy.1 with rfl | rfl | rfl | hyΛ
      · exact hexpMem dd
      · exact hψA
      · exact hφA
      · exact (hΛA y hyΛ).1
    have hψElem : (ψ.1 + shift, ψ.2) ∈ ElemFin := by
      by_cases h0 : (ψ.1 + shift, ψ.2) = 0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨L0, hL0mem,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp, by simp [h0]⟩)⟩)
    have hψV : ψ ∈ VFin := Finset.mem_image.mpr ⟨(ψ.1 + shift, ψ.2), hψElem,
      Prod.ext (add_sub_cancel_right ψ.1 shift) rfl⟩
    have hφElem : φ ∈ ElemFin := by
      by_cases h0 : φ = 0
      · rw [h0]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨L0, hL0mem,
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp, by simp [h0]⟩)⟩)
    have hΛsub : List.Sublist Λ L0 := by
      have hfilt : Λ.filter (fun y => decide (y ≠ 0)) = Λ :=
        List.filter_eq_self.mpr fun y hy => by simp [(hΛA y hy).2]
      have hsub := (List.sublist_append_right [(exponent dd, 0), (ψ.1 + shift, ψ.2), φ] Λ).filter
        (fun y => decide (y ≠ 0))
      rwa [hfilt] at hsub
    have hΛElem : Λ ∈ ListsFin :=
      Finset.mem_biUnion.mpr ⟨L0, hL0mem, List.mem_toFinset.mpr (List.mem_sublists.mpr hΛsub)⟩
    have hddElem : dd ∈ DFin := by
      have hval : exponent dd ∈ Vals := by
        refine Finset.mem_image.mpr ⟨(ψ, φ, Λ),
          Finset.mem_product.mpr ⟨hψV, Finset.mem_product.mpr ⟨hφElem, hΛElem⟩⟩, ?_⟩
        have h1 : exponent dd + ψ.1 + φ.1 + Λ.sum.1 = l := congrArg Prod.fst hsum
        rw [← h1]; abel
      exact Finset.mem_biUnion.mpr ⟨exponent dd, hval, (hexpFib _).mem_toFinset.mpr rfl⟩
    exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr hddElem, Set.mem_prod.mpr
      ⟨Finset.mem_coe.mpr hψV, Set.mem_prod.mpr ⟨Finset.mem_coe.mpr hφElem, Finset.mem_coe.mpr hΛElem⟩⟩⟩
  · refine Set.finite_empty.subset ?_
    rintro ⟨dd, ψ, φ, Λ⟩ ⟨hsum, hvne, hζne, hΛne⟩
    exfalso
    apply hxA
    have hΛsum : Λ.sum ∈ A := bulkListSum_mem_of_mem A Λ fun y hy => hτA y.1 y.2 (hΛne y hy)
    have htot : (exponent dd, 0) + (ψ.1 + shift, ψ.2) + φ + Λ.sum ∈ A :=
      A.add_mem (A.add_mem (A.add_mem (hexpMem dd) (hvA ψ.1 ψ.2 hvne)) (hζA φ hζne)) hΛsum
    have heq : (exponent dd, 0) + (ψ.1 + shift, ψ.2) + φ + Λ.sum = (l + shift, m) := by
      apply Prod.ext
      · have h1 : exponent dd + ψ.1 + φ.1 + Λ.sum.1 = l := congrArg Prod.fst hsum
        show exponent dd + (ψ.1 + shift) + φ.1 + Λ.sum.1 = l + shift
        rw [← h1]; abel
      · have h2 : (0 : J →₀ ℕ) + ψ.2 + φ.2 + Λ.sum.2 = m := congrArg Prod.snd hsum
        exact h2
    rwa [heq] at htot

end HodgeAtoms
