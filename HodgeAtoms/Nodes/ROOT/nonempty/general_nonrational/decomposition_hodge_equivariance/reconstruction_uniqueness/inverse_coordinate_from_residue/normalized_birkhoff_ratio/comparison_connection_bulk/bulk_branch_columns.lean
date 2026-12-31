module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_vprime_cone_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_branch_coordinates

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "HC[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ
/-- On one branch the bulk derivative of a family of columns is computed by one matrix of quantum
products. The matrix is formed at the point on the slice, and the chain rule moves it to the point
after the change of coordinates. -/
@[blueprint "HodgeAtoms.bulkBranch_columns_action"]
theorem bulkBranch_columns_action
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {J : Type} [Fintype J] {N : ℕ} (e : J ≃ Fin N) (q : J → ℕ)
    (b : Module.Basis (Fin N) ℂ HC[Y])
    (hb : ∀ o, ∃ x, b o = DirectSum.of _ (q (e.symm o)) x)
    (φ : J → HC[Y]) (hφ : ∀ i, b (e i) = φ i)
    (rpr : J → HC[Y] → ℂ) (hrpr : ∀ i y, b.repr y (e i) = rpr i y)
    (B : HC[Y] ≃ₗ[ℂ] Module.Dual ℂ HC[Y])
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC[Y] → Module.Dual ℂ HC[Y])
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (u : K → 𝒮(p, eW, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar_u : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, eW, A∞) →+* 𝒮(p, eW, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p eW u f (σ f))
    (D : K → 𝒮(p, eW, A∞) →ₗ[A∞] 𝒮(p, eW, A∞))
    (hD : ∀ (a : K) (x : 𝒮(p, eW, A∞)) (d : Wdeg),
      (D a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (τs τ : (Λ × ℤ) → (K →₀ ℕ) → HC[Y])
    (hτs_supp : ∀ l m, l.1 ∉ Wdeg → τs l m = 0) (hτ_supp : ∀ l m, l.1 ∉ Wdeg → τ l m = 0)
    (hτs_par : ∀ l m n, (τs l m) n ≠ 0 → (Odd n ↔ Odd (m.sum fun i c => (c : ℤ) * degK i)))
    (hτ_par : ∀ l m n, (τ l m) n ≠ 0 → (Odd n ↔ Odd (m.sum fun i c => (c : ℤ) * degK i)))
    (hτs_fin : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τs s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τs y.1 y.2 ≠ 0}.Finite)
    (hτ_fin : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τ s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0}.Finite)
    (hτs_low : ∀ (a : K) (d : Wdeg) (m : K →₀ ℕ), ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
        (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
        τs φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
        (∀ y ∈ Λ₁, τs y.1 y.2 ≠ 0) → False)
    (hτ_low : ∀ (a : K) (d : Wdeg) (m : K →₀ ℕ), ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
        (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
        τ φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
        (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) → False)
    (xs x : J → 𝒮(p, eW, A∞))
    (hxs : ∀ i (d : Wdeg) m k z, ((((xs i).coeff d).coeff m).coeff k).coeff z =
      if z = 0 ∧ OddSquarefree p m then rpr i (τs (d.val, k) m) else 0)
    (hx : ∀ i (d : Wdeg) m k z, ((((x i).coeff d).coeff m).coeff k).coeff z =
      if z = 0 ∧ OddSquarefree p m then rpr i (τ (d.val, k) m) else 0)
    (hσx : ∀ i, σ (xs i) = x i)
    (vs v : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial HC[Y])
    (hvs_supp : ∀ j l m, l.1 ∉ Wdeg → vs j l m = 0)
    (hvs_fin : ∀ (a j : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        vs j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τs s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τs y.1 y.2 ≠ 0}.Finite)
    (hv_fin : ∀ (a j : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.sum = (l, m) ∧
        v j s.2.1.1 s.2.1.2 ≠ 0 ∧
        τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2.2, τ y.1 y.2 ≠ 0}.Finite)
    (Φ Ψ : J → K → 𝒮(p, eW, A∞))
    (hΦ : ∀ i j (d : Wdeg) m k z, ((((Φ i j).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q i) *
        rpr i ((vs j (d.val, k) m).coeff z.toNat) else 0)
    (hΨ : ∀ i j (d : Wdeg) m k z, z < 0 → ((((Ψ i j).coeff d).coeff m).coeff k).coeff z = 0)
    (hv : ∀ j l m (n : ℕ), (v j l m).coeff n =
      ∑ i, (if hl : l.1 ∈ Wdeg then (-1 : ℂ) ^ (oddDegree p m * q i) *
        ((((Ψ i j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ) else 0) • φ i) :
    ∃ M : K → Matrix J J 𝒮(p, eW, A∞),
      (∀ a i j (d : Wdeg) m k z,
        (((((if p a = 1 ∧ (q i : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
            ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (Φ i j)) +
          ∑ i', M a i i' * Φ i' j).coeff d).coeff m).coeff k).coeff z =
        if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q i) *
          rpr i ((bulkVPrime Y degK ex ch b (fun o => q (e.symm o)) B cor τs (vs j) a (d.val, k)
            m).coeff z.toNat) else 0) ∧
      ∀ W : K → 𝒮(p, eW, A∞), (∀ i d m, ((W i).coeff d).coeff m =
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((u i).coeff d).coeff m)) →
      ∀ a j l m (n : ℕ),
        (bulkVPrime Y degK ex ch b (fun o => q (e.symm o)) B cor τ (v j) a l m).coeff n =
        ∑ i, (if hl : l.1 ∈ Wdeg then (-1 : ℂ) ^ (oddDegree p m * q i) *
          (((((if p a = 1 ∧ (q i : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
            ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a (Ψ i j)) +
            ∑ i', (∑ c, ((if p a + p c = 1 ∧ (q i : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
              D a (W c)) * σ (M c i i')) * Ψ i' j).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ)
          else 0) • φ i := by
  obtain ⟨Ms, hMs, hMs_par⟩ := exists_bulkStarMatrix Y Wdeg eW p degK hp ex ch b
    (fun o => q (e.symm o)) hb B cor hIn τs hτs_par
    (fun a _ _ d m => (hτs_low a d m).imp fun low hlow k hk dd ψ Λ₁ _ _ hsum _ hψ hΛ _ =>
      hlow k hk dd ψ Λ₁ hsum hψ hΛ) hfin_eW
  obtain ⟨Mt, hMt, hMt_par⟩ := exists_bulkStarMatrix Y Wdeg eW p degK hp ex ch b
    (fun o => q (e.symm o)) hb B cor hIn τ hτ_par
    (fun a _ _ d m => (hτ_low a d m).imp fun low hlow k hk dd ψ Λ₁ _ _ hsum _ hψ hΛ _ =>
      hlow k hk dd ψ Λ₁ hsum hψ hΛ) hfin_eW
  have hs : ∀ (m : K →₀ ℕ) (i : J), (-1 : ℂ) ^ (oddDegree p m * q i) *
      (-1 : ℂ) ^ (oddDegree p m * q i) = 1 := fun m i => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hv_supp : ∀ j l m, l.1 ∉ Wdeg → v j l m = 0 := fun j l m hl => Polynomial.ext fun n => by
    rw [hv, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [dite_eq_right hl, zero_smul]
  have hΨ' : ∀ i j (d : Wdeg) m k z, ((((Ψ i j).coeff d).coeff m).coeff k).coeff z =
      if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q i) *
        rpr i ((v j (d.val, k) m).coeff z.toNat) else 0 := fun i j d m k z => by
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz]
      refine signed_coeff_eq_repr e b φ hφ rpr hrpr (fun i => (-1 : ℂ) ^ (oddDegree p m * q i))
        (fun i => ((((Ψ i j).coeff d).coeff m).coeff k).coeff z) (hs m) _ ?_ i
      rw [hv]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [dite_eq_left d.property, Int.toNat_of_nonneg hz]
    · rw [ite_eq_right hz]
      exact hΨ i j d m k z (not_le.mp hz)
  have hmat : ∀ (F : J → K → 𝒮(p, eW, A∞)) (w : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial HC[Y]),
      (∀ i j (d : Wdeg) m k z, ((((F i j).coeff d).coeff m).coeff k).coeff z =
        if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q i) *
          rpr i ((w j (d.val, k) m).coeff z.toNat) else 0) →
      ∀ (o : Fin N) (j : K) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
        ((((F (e.symm o) j).coeff d).coeff m).coeff k).coeff z =
          if 0 ≤ z ∧ OddSquarefree p m then
            ((-1 : ℂ) ^ (oddDegree p m * q (e.symm o))) *
              b.repr ((w j (d.val, k) m).coeff z.toNat) o
          else 0 := fun F w hF o j d m k z => by
    by_cases hsq : OddSquarefree p m
    · by_cases hz : 0 ≤ z
      · rw [hF, ite_eq_left hz, ite_eq_left ⟨hz, hsq⟩, ← hrpr, e.apply_symm_apply]
      · rw [hF, ite_eq_right hz, ite_eq_right fun hc => hz hc.1]
    · rw [ite_eq_right fun hc => hsq hc.2, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  let der (a : K) (n : ℕ) (y : 𝒮(p, eW, A∞)) : 𝒮(p, eW, A∞) :=
    (if p a = 1 ∧ (n : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
      ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : A∞) • D a y)
  obtain ⟨hs_neg, hs_nat⟩ := bulkVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp
    ex ch b (fun o => q (e.symm o)) hb B cor hIn τs hτs_supp hτs_par hexMem hτs_fin D hD
    Ms hMs hMs_par vs hvs_supp (fun o j => Φ (e.symm o) j) (hmat Φ vs hΦ) hvs_fin
  obtain ⟨-, ht_nat⟩ := bulkVPrime_eq_matrix_deriv_add_mul Y Wdeg eW hpos hfin_eW p degK hp
    ex ch b (fun o => q (e.symm o)) hb B cor hIn τ hτ_supp hτ_par hexMem hτ_fin D hD
    Mt hMt hMt_par v hv_supp (fun o j => Ψ (e.symm o) j) (hmat Ψ v hΨ') hv_fin
  refine ⟨fun a i i' => Ms a (e i) (e i'), fun a i j d m k z => ?_, fun W hW a j l m n => ?_⟩
  · have hrow := matrix_row_reindex e q (der a) (Ms a) Φ i j
    by_cases hz : 0 ≤ z
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have h1 := hs_nat a (e i) j d m k n
      rw [ite_eq_left hz, Int.toNat_natCast, ← hrpr]
      rw [e.symm_apply_apply] at h1
      exact (congrArg (fun y : 𝒮(p, eW, A∞) => (((y.coeff d).coeff m).coeff k).coeff (n : ℤ))
        hrow).symm.trans h1
    · rw [ite_eq_right hz]
      exact (congrArg (fun y : 𝒮(p, eW, A∞) => (((y.coeff d).coeff m).coeff k).coeff z)
        hrow).symm.trans (hs_neg a (e i) j d m k z (not_le.mp hz))
  · by_cases hl : l.1 ∈ Wdeg
    · have hchain := bulkStarMatrix_subst_chain Y Wdeg eW hpos hfin_eW p degK hp ex hexMem
        ch b (fun o => q (e.symm o)) B cor u hu hpar_u σ hσ D hD W hW τs τ hτs_supp hτ_supp hτs_fin
        (fun a _ _ d m => (hτs_low a d m).imp fun low hlow k hk dd ψ Λ₁ _ _ hsum _ hψ hΛ _ =>
          hlow k hk dd ψ Λ₁ hsum hψ hΛ) hτ_fin
        (fun o => xs (e.symm o)) (fun o => x (e.symm o))
        (fun o d m k z => by rw [hxs, ← hrpr, e.apply_symm_apply])
        (fun o d m k z => by rw [hx, ← hrpr, e.apply_symm_apply])
        (fun o => hσx (e.symm o)) Ms Mt hMs hMt a
      have hentry : ∀ i i', ∑ c, ((if p a + p c = 1 ∧ (q i : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
          D a (W c)) * σ (Ms c (e i) (e i')) = Mt a (e i) (e i') := fun i i' => by
        rw [← hchain, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.diagonal_mul, Matrix.map_apply, e.symm_apply_apply]
      refine (sum_signed_repr e b φ hφ rpr hrpr (fun i => (-1 : ℂ) ^ (oddDegree p m * q i))
        (fun i => _) (hs m) _ fun i => ?_).trans
          (Finset.sum_congr rfl fun i _ => by rw [dite_eq_left hl])
      have h1 := ht_nat a (e i) j ⟨l.1, hl⟩ m l.2 n
      rw [e.symm_apply_apply, hrpr] at h1
      simp only [hentry]
      exact (congrArg (fun y : 𝒮(p, eW, A∞) =>
        (((y.coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff (n : ℤ))
          (matrix_row_reindex e q (der a) (Mt a) Ψ i j)).symm.trans h1
    · rw [bulkVPrime_eq_zero_of_not_mem_cone Y Wdeg degK ex ch b (fun o => q (e.symm o)) B cor hIn
        τ (v j) hexMem hτ_supp (hv_supp j) a l m hl, Polynomial.coeff_zero]
      exact (Finset.sum_eq_zero fun i _ => by rw [dite_eq_right hl, zero_smul]).symm

end HodgeAtoms
