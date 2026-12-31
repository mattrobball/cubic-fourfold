module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_convolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_convolution_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_bulk_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Algebra.Module.Injective
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Group.Subgroup.Finsupp
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api

public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Classical MonObj DirectSum TensorProduct

namespace HodgeAtoms
/-- The coefficientwise Euler identity for the descendant matrix, given the local
coefficient, sign, parity, convolution and support facts assembled in the main proof. -/
theorem isDescendantMatrixEvaluation_euler_conv
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (hpos : ∀ x : D, x ≠ 0 → 0 < energy x)
    (hfin : ∀ B : ℝ, {x : D | energy x < B}.Finite)
    (δ : J → ℕ)
    (M Q cup : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy))
    (eta : (Λ × ℤ) →+ ℂ)
    (xiClass : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (cupVal : J → J → ℂ)
    (alpha : (K →₀ ℕ) → J → ℂ)
    (before : K → (K →₀ ℕ) → ℕ)
    (mu : K → (K →₀ ℕ) → ℂ)
    (c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ)
    (out : J → (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (get : (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy) → ℤ → (Λ × ℤ) → (K →₀ ℕ) → ℂ)
    (hc_def : ∀ i j d m k z, c i j d m k z = ((((M i j).coeff d).coeff m).coeff k).coeff z)
    (hbefore_def : ∀ a m, before a m = bulkBeforeExp degree a m)
    (halpha_def : ∀ m i, alpha m i = (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i))
    (hget_def : ∀ a t l u, get a t l u =
      if h : l.1 ∈ D then ((((a.coeff ⟨l.1, h⟩).coeff u).coeff l.2).coeff t) else 0)
    (hcupVal_def : ∀ i j : J, cupVal i j = b.repr (xiClass * b j) i)
    (hp_odd : ∀ k : K, p k = 1 ↔ Odd (degree k))
    (hηE : ∀ (x : Λ) (hx : x ∈ D) (k : ℤ),
      eta (x, k) = ((energy ⟨x, hx⟩ : ℝ) : ℂ))
    (hout_coord : ∀ (j' : J) (l : (Λ × ℤ)) (m' : K →₀ ℕ) (z' : ℤ) (i' : J),
        b.repr (out j' l m' z') i' =
          if h : l.1 ∈ D then alpha m' i' * c i' j' ⟨l.1, h⟩ m' l.2 z' else 0)
    (hMpar : ∀ (row col : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        c row col d' m' k' z' ≠ 0 →
        (TauCeti.oddDegree p m' : ZMod 2) = (δ row : ZMod 2) + (δ col : ZMod 2))
    (hzero_nonodd : ∀ (a : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        ¬ TauCeti.OddSquarefree p m' →
        ((((a.coeff d').coeff m').coeff k').coeff z') = 0)
    (hout_loop0 : ∀ (j' : J) (l : (Λ × ℤ)) (m' : K →₀ ℕ),
        out j' l m' 0 = if l = 0 ∧ m' = 0 then b j' else 0)
    (hxi_out_coord : ∀ (j : J) (l : (Λ × ℤ)) (m' : K →₀ ℕ) (z' : ℤ) (i : J),
        b.repr (xiClass * out j l m' z') i =
          if h : l.1 ∈ D then alpha m' i *
            (∑ r : J, c r j ⟨l.1, h⟩ m' l.2 z' * cupVal i r) else 0)
    (hsign_core : ∀ (u' m1 : K →₀ ℕ) (i r : J),
        TauCeti.OddSquarefree p (m1 + u') →
        (TauCeti.oddDegree p m1 : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) →
        ((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) * alpha m1 i * alpha u' r =
          alpha (m1 + u') i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u'))
    (hOS_mono : ∀ {M N : K →₀ ℕ}, TauCeti.OddSquarefree p M → N ≤ M →
        TauCeti.OddSquarefree p N)
    (hsubadd : ∀ (m' : K →₀ ℕ) (a : K), 1 ≤ m' a →
        (m' - Finsupp.single a 1) + Finsupp.single a 1 = m')
    (hflc_before : ∀ (a : K) (m t : K →₀ ℕ),
        TauCeti.OddSquarefree p m → t ≤ m → 1 ≤ t a →
        mu a m * (fourierLeftBulkCoefficient degree a (t - Finsupp.single a 1) : ℂ) =
          ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) * (t a : ℂ))
    (hbulk_step : ∀ (a : K) (m t : K →₀ ℕ) (i r : J),
        TauCeti.OddSquarefree p m → TauCeti.OddSquarefree p t → t ≤ m → 1 ≤ t a →
        (TauCeti.oddDegree p (m - t) : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) →
        ((-1 : ℂ) ^ TauCeti.koszulExponent p (t - Finsupp.single a 1) (m - t)) *
          alpha (m - t) i *
          (mu a m * (fourierLeftBulkCoefficient degree a (t - Finsupp.single a 1) : ℂ)) *
          alpha t r =
        alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) t) * (t a : ℂ))
    (hM_cup_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        (((((M * cup) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ r : J, ((((M i r).coeff d').coeff m').coeff k').coeff z' * cupVal r j)
    (hcup_M_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        (((((cup * M) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ r : J, cupVal i r * ((((M r j).coeff d').coeff m').coeff k').coeff z')
    (hM_Q_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        TauCeti.OddSquarefree p m' →
        (((((M * Q) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), if s.2 ≤ m' then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m' - s.2) s.2) *
              (∑ r : J, (get (M i r) z' ((d'.1, k') - s.1) (m' - s.2) *
                get (Q r j) 0 s.1 s.2))) else 0)
    (hbulk_j : ∀ j' : J, ∀ a : K,
        let sign (u m : K →₀ ℕ) : ℤ :=
          if u ≤ m ∧ ∀ i, Odd (degree i) → m i ≤ 1 then
            bulkKoszulSign degree (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
        let solves (out' : (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
          ∀ l m z, out' l m z = ∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), sign s.2 m •
            (∑ i, b.repr (out' s.1 s.2 0) i • out i (l - s.1) (m - s.2) z)
        solves (fun l m z =>
          fourierLeftBulkCoefficient degree a m •
            out j' l (m + Finsupp.single a 1) (z - 1)))
    (hdiv_j : ∀ j' : J,
        let sign (u m : K →₀ ℕ) : ℤ :=
          if u ≤ m ∧ ∀ i, Odd (degree i) → m i ≤ 1 then
            bulkKoszulSign degree (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
        let solves (out' : (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
          ∀ l m z, out' l m z = ∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), sign s.2 m •
            (∑ i, b.repr (out' s.1 s.2 0) i • out i (l - s.1) (m - s.2) z)
        solves (fun l m z => eta l • out j' l m (z - 1) + xiClass * out j' l m z))
    (hQ : ∀ i j d m k z,
        ((((Q i j).coeff d).coeff m).coeff k).coeff z =
          if z = 0 then
            ((energy d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) *
              ((((M i j).coeff d).coeff m).coeff k).coeff (-1)
          else 0) :
    ∀ i j d m k z,
      ((energy d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) *
        ((((M i j).coeff d).coeff m).coeff k).coeff z =
      (((((M * (cup + Q) - cup * M) i j).coeff d).coeff m).coeff k).coeff (z + 1) := by
  let R := TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let L := Λ × ℤ
  let coef (a : R) d m k z := ((((a.coeff d).coeff m).coeff k).coeff z)
  let euler (d : D) (m : K →₀ ℕ) : ℂ := (energy d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
  let coefR (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ) : R →+ ℂ :=
    { toFun := fun a => ((((a.coeff d').coeff m').coeff k').coeff z')
      map_zero' := by simp
      map_add' := by
        intro a c
        change ((((a + c).coeff d').coeff m').coeff k').coeff z' =
          ((((a.coeff d').coeff m').coeff k').coeff z') +
            ((((c.coeff d').coeff m').coeff k').coeff z')
        rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
          HahnSeries.coeff_add]
        change (((a.coeff d').coeff m').coeff k' +
          ((c.coeff d').coeff m').coeff k').coeff z' = _
        simp [AddMonoidAlgebra.coeff_add] }
  intro i j d m k z
  by_cases hm : TauCeti.OddSquarefree p m
  · let Ufin : Finset (K →₀ ℕ) := Finset.Iic m
    let Dfin : Finset D := (hfin (energy d + 1)).toFinset
    let Fbig : Finset (L × (K →₀ ℕ)) :=
      Dfin.biUnion fun d2 =>
        Ufin.biUnion fun tb =>
          if hd : d.1 - d2.1 ∈ D then
            let d1 : D := ⟨d.1 - d2.1, hd⟩
            ((Finset.univ : Finset J).biUnion fun i' =>
              (Finset.univ : Finset J).biUnion fun r =>
                (Finset.antidiagonal
                  (((M r j).coeff d2).coeff tb).isPWO_support
                  (((M i' r).coeff d1).coeff (m - tb)).isPWO_support k).image
                  (fun ij : ℤ × ℤ => (((d2.1, ij.1), tb))))
          else ∅
    let FbigU : Finset (L × (K →₀ ℕ)) := insert 0 Fbig
    have hFbig_mem : ∀ (i' : J) (r : J) (x : Λ) (hx : x ∈ D) (tb : K →₀ ℕ) (k2 : ℤ)
        (hdiff : d.1 - x ∈ D),
        tb ≤ m →
        (((M r j).coeff ⟨x, hx⟩).coeff tb).coeff k2 ≠ 0 →
        (((M i' r).coeff ⟨d.1 - x, hdiff⟩).coeff (m - tb)).coeff
          (k - k2) ≠ 0 →
        (((x, k2), tb) ∈ FbigU) := by
      intro i' r x hx tb k2 hdiff htb hA hB
      have hmemU : tb ∈ Ufin := Finset.mem_Iic.mpr htb
      let d2 : D := ⟨x, hx⟩
      let d1 : D := ⟨d.1 - x, hdiff⟩
      have hd2d1 : d2 + d1 = d := by
        apply Subtype.ext
        show x + (d.1 - x) = d.1
        abel
      have hnonneg : 0 ≤ energy d1 := by
        by_cases h0 : d1 = 0
        · rw [h0, map_zero]
        · exact (hpos d1 h0).le
      have hE : energy d2 + energy d1 = energy d := by
        rw [← map_add, hd2d1]
      have hE2 : energy d2 ≤ energy d := by linarith
      have hmemD : d2 ∈ Dfin := by
        change d2 ∈ (hfin (energy d + 1)).toFinset
        rw [Set.Finite.mem_toFinset]
        exact lt_of_le_of_lt hE2 (lt_add_one _)
      have hmemAnt : (k2, k - k2) ∈ Finset.antidiagonal
          (((M r j).coeff d2).coeff tb).isPWO_support
          (((M i' r).coeff d1).coeff (m - tb)).isPWO_support k := by
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by ring⟩
        · change (((M r j).coeff d2).coeff tb).coeff k2 ≠ 0
          simpa [d2] using hA
        · change (((M i' r).coeff d1).coeff (m - tb)).coeff (k - k2) ≠ 0
          simpa [d1] using hB
      have hFmem : (((d2.1, k2), tb) ∈ Fbig) := by
        dsimp only [Fbig]
        rw [Finset.mem_biUnion]
        refine ⟨d2, hmemD, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨tb, hmemU, ?_⟩
        have hxeq : d.1 - d2.1 = d.1 - x := rfl
        rw [dif_pos (by simpa [hxeq] using hdiff)]
        rw [Finset.mem_biUnion]
        refine ⟨i', Finset.mem_univ i', ?_⟩
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        rw [Finset.mem_image]
        refine ⟨(k2, k - k2), ?_, ?_⟩
        · have hd1eq : (⟨d.1 - d2.1, by simpa [hxeq] using hdiff⟩ : D) = d1 :=
            Subtype.ext rfl
          rw [hd1eq]
          exact hmemAnt
        · rfl
      exact Finset.mem_insert_of_mem hFmem
    let signF (u mp : K →₀ ℕ) : ℤ :=
      if u ≤ mp ∧ ∀ i, Odd (degree i) → mp i ≤ 1 then
        bulkKoszulSign degree (u.toMultiset.sort ++ (mp - u).toMultiset.sort).get else 0
    let l0 : L := (d.1, k)
    let bodyBi (i' : J) (a : K) (s : L × (K →₀ ℕ)) : ℂ :=
      (signF s.2 (m - Finsupp.single a 1) : ℂ) *
        ∑ r : J,
          b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
            out j s.1 (s.2 + Finsupp.single a 1) (-1))) r *
          b.repr (out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1)) i'
    let bodyB (a : K) (s : L × (K →₀ ℕ)) : ℂ := bodyBi i a s
    let bodyGi (i' : J) (s : L × (K →₀ ℕ)) : ℂ :=
      (signF s.2 m : ℂ) *
        ∑ r : J,
          b.repr (eta s.1 • out j s.1 s.2 (-1) + xiClass * out j s.1 s.2 0) r *
          b.repr (out r (l0 - s.1) (m - s.2) (z + 1)) i'
    let bodyG (s : L × (K →₀ ℕ)) : ℂ := bodyGi i s
    let TQ (s : L × (K →₀ ℕ)) : ℂ :=
      if s.2 ≤ m then
        ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
          (∑ r : J, (get (M i r) (z + 1) (l0 - s.1) (m - s.2) *
            get (Q r j) 0 s.1 s.2))
      else 0
    have hsignF_cond : ∀ {u mp : K →₀ ℕ}, signF u mp ≠ 0 →
        u ≤ mp ∧ ∀ i, Odd (degree i) → mp i ≤ 1 := by
      intro u mp h
      by_contra hc
      apply h
      dsimp only [signF]
      rw [if_neg hc]
    have hp_iff : ∀ k : K, Odd (degree k) ↔ p k = 1 := fun k => (hp_odd k).symm
    have hsignF_eq : ∀ {u mp : K →₀ ℕ}, TauCeti.OddSquarefree p mp → u ≤ mp →
        ((signF u mp : ℤ) : ℂ) =
          (-1 : ℂ) ^ TauCeti.koszulExponent p u (mp - u) := by
      intro u mp hmp hu
      have hgood : ∀ i, Odd (degree i) → mp i ≤ 1 :=
        fun i hi => TauCeti.oddSquarefree_iff.mp hmp i ((hp_odd i).mpr hi)
      dsimp only [signF]
      rw [if_pos ⟨hu, hgood⟩, bulkKoszulSign_sort_append,
        bulkCrossExp_eq_koszulExponent degree p hp_iff]
      push_cast
      rfl
    have hQraw : ∀ (i' j' : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        ((((Q i' j').coeff d').coeff m').coeff k').coeff z' =
          if z' = 0 then
            euler d' m' * ((((M i' j').coeff d').coeff m').coeff k').coeff (-1)
          else 0 := by
      intro i' j' d' m' k' z'
      have h := hQ i' j' d' m' k' z'
      simpa only [euler] using h
    have hFA_coord : ∀ (a : K) (j' : J) (s : L × (K →₀ ℕ)) (r : J),
        b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
          out j' s.1 (s.2 + Finsupp.single a 1) (-1))) r =
          if h : s.1.1 ∈ D then
            (fourierLeftBulkCoefficient degree a s.2 : ℂ) *
              alpha (s.2 + Finsupp.single a 1) r *
              c r j' ⟨s.1.1, h⟩ (s.2 + Finsupp.single a 1) s.1.2 (-1)
          else 0 := by
      intro a j' s r
      rw [map_zsmul]
      change ((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
        b.repr (out j' s.1 (s.2 + Finsupp.single a 1) (-1))) r = _
      rw [Finsupp.smul_apply, zsmul_eq_mul]
      rw [hout_coord]
      by_cases h : s.1.1 ∈ D
      · simp only [dif_pos h]
        push_cast
        ring
      · simp [h]
    have hG_origin_coord : ∀ (j' : J) (s : L × (K →₀ ℕ)) (r : J),
        b.repr (eta s.1 • out j' s.1 s.2 (-1) + xiClass * out j' s.1 s.2 0) r =
          (if h : s.1.1 ∈ D then eta s.1 * alpha s.2 r *
            c r j' ⟨s.1.1, h⟩ s.2 s.1.2 (-1) else 0) +
          (if s = 0 then cupVal r j' else 0) := by
      intro j' s r
      have hfirst : b.repr (eta s.1 • out j' s.1 s.2 (-1)) r =
          if h : s.1.1 ∈ D then eta s.1 * alpha s.2 r *
            c r j' ⟨s.1.1, h⟩ s.2 s.1.2 (-1) else 0 := by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [hout_coord]
        by_cases h : s.1.1 ∈ D
        · simp only [dif_pos h]; ring
        · simp [h]
      have hsecond : b.repr (xiClass * out j' s.1 s.2 0) r =
          if s = 0 then cupVal r j' else 0 := by
        rw [hout_loop0]
        by_cases hs : s = 0
        · subst hs
          have hc0 : ((0 : L × (K →₀ ℕ)).1 = 0 ∧ (0 : L × (K →₀ ℕ)).2 = 0) :=
            ⟨rfl, rfl⟩
          rw [if_pos hc0, if_pos (show (0 : L × (K →₀ ℕ)) = 0 from rfl)]
          rw [hcupVal_def]
        · have hc0 : ¬ (s.1 = 0 ∧ s.2 = 0) := fun h => hs (Prod.ext h.1 h.2)
          rw [if_neg hc0, if_neg hs]
          simp
      rw [map_add, Finsupp.add_apply, hfirst, hsecond]
    have hadd_tsub : ∀ (M' : K →₀ ℕ) (a : K),
        (M' + Finsupp.single a 1) - Finsupp.single a 1 = M' := by
      intro M' a
      apply Finsupp.ext
      intro i
      rw [Finsupp.tsub_apply, Finsupp.add_apply]
      by_cases hia : i = a
      · subst hia
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hia]
        omega
    let FsmallB (a : K) : Finset (L × (K →₀ ℕ)) :=
      (FbigU.filter (fun t => 1 ≤ t.2 a)).image
        (fun t => (t.1, t.2 - Finsupp.single a 1))
    have hbodyBi_subset : ∀ (i' : J) (a : K), 1 ≤ m a →
        Function.support (bodyBi i' a) ⊆ ↑(FsmallB a) := by
      intro i' a hma s hs
      change bodyBi i' a s ≠ 0 at hs
      dsimp only [bodyBi] at hs
      have hsignne : signF s.2 (m - Finsupp.single a 1) ≠ 0 := by
        intro h0
        apply hs
        have hc0 : ((signF s.2 (m - Finsupp.single a 1) : ℤ) : ℂ) = 0 := by
          simp [h0]
        rw [hc0, zero_mul]
      have hcond := hsignF_cond hsignne
      have hle : s.2 ≤ m - Finsupp.single a 1 := hcond.1
      have hprodne := mul_ne_zero_iff.mp hs
      have hsumne := hprodne.2
      have hex : ∃ r : J,
          b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
            out j s.1 (s.2 + Finsupp.single a 1) (-1))) r *
            b.repr (out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1)) i' ≠ 0 := by
        by_contra h
        push_neg at h
        exact hsumne (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      have hrparts := mul_ne_zero_iff.mp hr
      have hAcoord := hrparts.1
      have hBcoord := hrparts.2
      rw [hFA_coord a j s r] at hAcoord
      by_cases hx : s.1.1 ∈ D
      · rw [dif_pos hx] at hAcoord
        have hcR : (((M r j).coeff ⟨s.1.1, hx⟩).coeff
            (s.2 + Finsupp.single a 1)).coeff s.1.2 ≠ 0 := by
          intro h0
          apply hAcoord
          rw [hc_def]
          rw [h0]
          simp
        rw [hout_coord] at hBcoord
        by_cases hd1 : (l0 - s.1).1 ∈ D
        · rw [dif_pos hd1] at hBcoord
          have hcBne : c i' r ⟨(l0 - s.1).1, hd1⟩
              ((m - Finsupp.single a 1) - s.2) (l0 - s.1).2 (z + 1) ≠ 0 :=
            (mul_ne_zero_iff.mp hBcoord).2
          have hcL :
              ((((M i' r).coeff ⟨(l0 - s.1).1, hd1⟩).coeff
                ((m - Finsupp.single a 1) - s.2)).coeff (l0 - s.1).2) ≠ 0 := by
            intro h0
            apply hcBne
            rw [hc_def]
            rw [h0]
            simp
          have hleval : (l0 - s.1).1 = d.1 - s.1.1 := rfl
          have hkval : (l0 - s.1).2 = k - s.1.2 := rfl
          have hdiff : d.1 - s.1.1 ∈ D := by rwa [← hleval]
          have htb : s.2 + Finsupp.single a 1 ≤ m := by
            rw [Finsupp.le_def]
            intro i
            have h1 := (Finsupp.le_def.mp hle) i
            rw [Finsupp.tsub_apply] at h1
            rw [Finsupp.add_apply]
            by_cases hia : i = a
            · subst hia
              simp only [Finsupp.single_eq_same] at h1 ⊢
              omega
            · rw [Finsupp.single_eq_of_ne hia]
              omega
          have hm1eq : (m - Finsupp.single a 1) - s.2 = m - (s.2 + Finsupp.single a 1) := by
            apply Finsupp.ext
            intro i
            simp only [Finsupp.tsub_apply, Finsupp.add_apply]
            omega
          have hcL' :
              ((((M i' r).coeff ⟨d.1 - s.1.1, hdiff⟩).coeff
                (m - (s.2 + Finsupp.single a 1))).coeff (k - s.1.2)) ≠ 0 := by
            simpa only [hleval, hkval, hm1eq] using hcL
          have hmem := hFbig_mem i' r s.1.1 hx (s.2 + Finsupp.single a 1) s.1.2
            hdiff htb hcR hcL'
          change s ∈ FsmallB a
          rw [Finset.mem_image]
          refine ⟨(s.1, s.2 + Finsupp.single a 1), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · simpa [Prod.mk.eta] using hmem
            · simp [Finsupp.add_apply, Finsupp.single_eq_same]
          · dsimp only
            rw [hadd_tsub]
        · rw [dif_neg hd1] at hBcoord; exact absurd rfl hBcoord
      · rw [dif_neg hx] at hAcoord; exact absurd rfl hAcoord
    have hbodyB_subset : ∀ a : K, 1 ≤ m a →
        Function.support (bodyB a) ⊆ ↑(FsmallB a) := by
      intro a hma
      change Function.support (bodyBi i a) ⊆ ↑(FsmallB a)
      exact hbodyBi_subset i a hma
    have hbodyB_support : ∀ a : K, 1 ≤ m a → Function.HasFiniteSupport (bodyB a) :=
      fun a hma => (Finset.finite_toSet (FsmallB a)).subset (hbodyB_subset a hma)
    have hbodyGi_subset : ∀ (i' : J), Function.support (bodyGi i') ⊆ ↑FbigU := by
      intro i' s hs
      change bodyGi i' s ≠ 0 at hs
      dsimp only [bodyGi] at hs
      have hsignne : signF s.2 m ≠ 0 := by
        intro h0
        apply hs
        have hc0 : ((signF s.2 m : ℤ) : ℂ) = 0 := by
          simp [h0]
        rw [hc0, zero_mul]
      have hcond := hsignF_cond hsignne
      have hle : s.2 ≤ m := hcond.1
      have hprodne := mul_ne_zero_iff.mp hs
      have hsumne := hprodne.2
      have hex : ∃ r : J,
          b.repr (eta s.1 • out j s.1 s.2 (-1) + xiClass * out j s.1 s.2 0) r *
            b.repr (out r (l0 - s.1) (m - s.2) (z + 1)) i' ≠ 0 := by
        by_contra h
        push_neg at h
        exact hsumne (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      rw [hG_origin_coord j s r] at hr
      by_cases hs0 : s = 0
      · subst hs0
        change (0 : L × (K →₀ ℕ)) ∈ FbigU
        exact Finset.mem_insert_self 0 Fbig
      · rw [if_neg hs0, add_zero] at hr
        have hrparts := mul_ne_zero_iff.mp hr
        have hfirstne := hrparts.1
        by_cases hx : s.1.1 ∈ D
        · rw [dif_pos hx] at hfirstne
          have hcR :
              (((M r j).coeff ⟨s.1.1, hx⟩).coeff s.2).coeff s.1.2 ≠ 0 := by
            intro h0
            apply hfirstne
            rw [hc_def]
            rw [h0]
            simp
          have hBcoord := hrparts.2
          rw [hout_coord] at hBcoord
          by_cases hd1 : (l0 - s.1).1 ∈ D
          · rw [dif_pos hd1] at hBcoord
            have hcBne : c i' r ⟨(l0 - s.1).1, hd1⟩
                (m - s.2) (l0 - s.1).2 (z + 1) ≠ 0 :=
              (mul_ne_zero_iff.mp hBcoord).2
            have hcL :
                ((((M i' r).coeff ⟨(l0 - s.1).1, hd1⟩).coeff
                  (m - s.2)).coeff (l0 - s.1).2) ≠ 0 := by
              intro h0
              apply hcBne
              rw [hc_def]
              rw [h0]
              simp
            have hleval : (l0 - s.1).1 = d.1 - s.1.1 := rfl
            have hkval : (l0 - s.1).2 = k - s.1.2 := rfl
            have hdiff : d.1 - s.1.1 ∈ D := by rwa [← hleval]
            have hcL' :
                ((((M i' r).coeff ⟨d.1 - s.1.1, hdiff⟩).coeff
                  (m - s.2)).coeff (k - s.1.2)) ≠ 0 := by
              simpa only [hleval, hkval] using hcL
            have hmem := hFbig_mem i' r s.1.1 hx s.2 s.1.2 hdiff hle hcR hcL'
            change s ∈ FbigU
            simpa [Prod.mk.eta] using hmem
          · rw [dif_neg hd1] at hBcoord; exact absurd rfl hBcoord
        · rw [dif_neg hx] at hfirstne; exact absurd rfl hfirstne
    have hbodyG_subset : Function.support bodyG ⊆ ↑FbigU := by
      change Function.support (bodyGi i) ⊆ ↑FbigU
      exact hbodyGi_subset i
    have hbodyG_support : Function.HasFiniteSupport bodyG :=
      (Finset.finite_toSet FbigU).subset hbodyG_subset
    have hTQ_subset : Function.support TQ ⊆ ↑FbigU := by
      intro s hs
      change TQ s ≠ 0 at hs
      dsimp only [TQ] at hs
      by_cases hle : s.2 ≤ m
      · rw [if_pos hle] at hs
        have hsumne : (∑ r : J, get (M i r) (z + 1) (l0 - s.1) (m - s.2) *
            get (Q r j) 0 s.1 s.2) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hs; exact hs rfl
        have hex : ∃ r : J, get (M i r) (z + 1) (l0 - s.1) (m - s.2) *
            get (Q r j) 0 s.1 s.2 ≠ 0 := by
          by_contra h
          push_neg at h
          exact hsumne (Finset.sum_eq_zero fun r _ => h r)
        obtain ⟨r, hr⟩ := hex
        have hrp := mul_ne_zero_iff.mp hr
        have hMget := hrp.1
        have hQget := hrp.2
        rw [hget_def] at hMget hQget
        by_cases hx : s.1.1 ∈ D
        · rw [dif_pos hx] at hQget
          rw [hQraw] at hQget
          have hQget' : euler ⟨s.1.1, hx⟩ s.2 *
              ((((M r j).coeff ⟨s.1.1, hx⟩).coeff s.2).coeff s.1.2).coeff (-1) ≠ 0 := by
            simpa using hQget
          have hcrcoeff := (mul_ne_zero_iff.mp hQget').2
          have hcr : (((M r j).coeff ⟨s.1.1, hx⟩).coeff s.2).coeff s.1.2 ≠ 0 := by
            intro h0
            apply hcrcoeff
            rw [h0]
            simp
          by_cases hd1 : (l0 - s.1).1 ∈ D
          · rw [dif_pos hd1] at hMget
            have hcL :
                ((((M i r).coeff ⟨(l0 - s.1).1, hd1⟩).coeff
                  (m - s.2)).coeff (l0 - s.1).2) ≠ 0 := by
              intro h0
              apply hMget
              rw [h0]
              simp
            have hleval : (l0 - s.1).1 = d.1 - s.1.1 := rfl
            have hkval : (l0 - s.1).2 = k - s.1.2 := rfl
            have hdiff : d.1 - s.1.1 ∈ D := by rwa [← hleval]
            have hcL' :
                ((((M i r).coeff ⟨d.1 - s.1.1, hdiff⟩).coeff
                  (m - s.2)).coeff (k - s.1.2)) ≠ 0 := by
              simpa only [hleval, hkval] using hcL
            have hmem := hFbig_mem i r s.1.1 hx s.2 s.1.2 hdiff hle hcr hcL'
            change s ∈ FbigU
            simpa [Prod.mk.eta] using hmem
          · rw [dif_neg hd1] at hMget; exact absurd rfl hMget
        · rw [dif_neg hx] at hQget; exact absurd rfl hQget
      · rw [if_neg hle] at hs; exact absurd rfl hs
    have hTQ_support : Function.HasFiniteSupport TQ :=
      (Finset.finite_toSet FbigU).subset hTQ_subset
    let coordLin : H →ₗ[ℂ] ℂ :=
      { toFun := fun v => b.repr v i
        map_add' := by intro x y; simp
        map_smul' := by intro c x; simp }
    have hcoordLin : ∀ v : H, coordLin v = b.coord i v := by
      intro v
      rw [Module.Basis.coord_apply]
      rfl
    have hbulk_lhs :
        (∑ a ∈ m.support, if 1 ≤ m a then
          mu a m • (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
            out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1)))
          else 0) = ((Finsupp.degree m : ℕ) : ℂ) • out j l0 m z := by
      have hterm : ∀ a ∈ m.support,
          (if 1 ≤ m a then
            mu a m • (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
              out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1)))
            else 0) = (m a : ℂ) • out j l0 m z := by
        intro a ha
        have hma : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
        rw [if_pos hma, hsubadd m a hma]
        have hz1 : (z + 1) - 1 = z := by ring
        rw [hz1, ← Int.cast_smul_eq_zsmul ℂ
          (fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1)) (out j l0 m z)]
        rw [smul_smul]
        rw [hflc_before a m m hm le_rfl hma]
        have hb0 : before a (m - m) = 0 := by
          rw [hbefore_def]
          have hmm : m - m = 0 := by
            ext i
            simp [Finsupp.tsub_apply]
          rw [hmm, bulkBeforeExp_def]
          simp
        rw [hb0]
        simp
      calc
        (∑ a ∈ m.support, if 1 ≤ m a then
            mu a m • (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
              out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1)))
            else 0)
            = ∑ a ∈ m.support, (m a : ℂ) • out j l0 m z :=
              Finset.sum_congr rfl hterm
        _ = (∑ a ∈ m.support, (m a : ℂ)) • out j l0 m z := by
              rw [Finset.sum_smul]
        _ = ((Finsupp.degree m : ℕ) : ℂ) • out j l0 m z := by
              have hdeg : ((Finsupp.degree m : ℕ) : ℂ) = ∑ a ∈ m.support, (m a : ℂ) := by
                rw [Finsupp.degree_apply, Nat.cast_sum]
              rw [hdeg]
    let TermB (a : K) (t : L × (K →₀ ℕ)) : ℂ :=
      if 1 ≤ t.2 a then bodyB a (t.1, t.2 - Finsupp.single a 1) else 0
    have hIMG : ∀ a ∈ m.support,
        (∑ᶠ s : L × (K →₀ ℕ), bodyB a s) = ∑ t ∈ FbigU, TermB a t := by
      intro a ha
      have hma : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      rw [finsum_eq_sum_of_support_subset (bodyB a) (hbodyB_subset a hma)]
      let Filt : Finset (L × (K →₀ ℕ)) := FbigU.filter (fun t => 1 ≤ t.2 a)
      have hFsmall : FsmallB a = Filt.image
          (fun t : L × (K →₀ ℕ) => (t.1, t.2 - Finsupp.single a 1)) := rfl
      have hinj : Set.InjOn (fun t : L × (K →₀ ℕ) =>
          (t.1, t.2 - Finsupp.single a 1)) ↑Filt := by
        intro x hx y hy hxy
        change (x.1, x.2 - Finsupp.single a 1) = (y.1, y.2 - Finsupp.single a 1) at hxy
        rw [Prod.mk.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        have hx1 : 1 ≤ x.2 a := (Finset.mem_filter.mp hx).2
        have hy1 : 1 ≤ y.2 a := (Finset.mem_filter.mp hy).2
        apply Prod.ext h1
        calc
          x.2 = (x.2 - Finsupp.single a 1) + Finsupp.single a 1 :=
                (hsubadd x.2 a hx1).symm
          _ = (y.2 - Finsupp.single a 1) + Finsupp.single a 1 := by rw [h2]
          _ = y.2 := hsubadd y.2 a hy1
      rw [hFsmall, Finset.sum_image hinj]
      trans ∑ t ∈ FbigU, (if 1 ≤ t.2 a then
          bodyB a (t.1, t.2 - Finsupp.single a 1) else 0)
      · rw [← Finset.sum_filter]
      · refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [TermB]
    have hbulk_scalar_a : ∀ a ∈ m.support,
        coordLin (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
          out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1))) =
          ∑ t ∈ FbigU, TermB a t := by
      intro a ha
      have hma : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      have hH := hbulk_j j a l0 (m - Finsupp.single a 1) (z + 1)
      dsimp only at hH
      have hterm_eq : ∀ s : L × (K →₀ ℕ),
          coordLin ((signF s.2 (m - Finsupp.single a 1) : ℤ) •
            (∑ r : J,
              b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
              out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) =
            bodyB a s := by
        intro s
        rw [← Int.cast_smul_eq_zsmul ℂ (signF s.2 (m - Finsupp.single a 1)) _]
        dsimp only [bodyB, bodyBi]
        simp only [← Module.Basis.coord_apply]
        rw [map_smul]
        simp only [smul_eq_mul]
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul, hcoordLin]
      have hrepr_gBi : ∀ (i' : J) (s : L × (K →₀ ℕ)),
          b.repr ((signF s.2 (m - Finsupp.single a 1) : ℤ) •
            (∑ r : J,
              b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
              out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) i' =
            bodyBi i' a s := by
        intro i' s
        dsimp only [bodyBi]
        simp only [← Module.Basis.coord_apply]
        rw [← Int.cast_smul_eq_zsmul ℂ
          (signF s.2 (m - Finsupp.single a 1)) _]
        rw [map_smul, map_sum]
        simp only [smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul]
      have hfin : Function.HasFiniteSupport (fun s : L × (K →₀ ℕ) =>
          (signF s.2 (m - Finsupp.single a 1) : ℤ) •
            (∑ r : J,
              b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
              out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) := by
        refine (Finset.finite_toSet (FsmallB a)).subset ?_
        intro s hs
        have hex : ∃ i' : J,
            b.repr ((signF s.2 (m - Finsupp.single a 1) : ℤ) •
              (∑ r : J,
                b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                  out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
                out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) i' ≠ 0 := by
          by_contra h
          push_neg at h
          apply hs
          apply b.repr.injective
          rw [map_zero]
          ext i'
          simpa using h i'
        obtain ⟨i', hi'⟩ := hex
        rw [hrepr_gBi i' s] at hi'
        exact hbodyBi_subset i' a hma hi'
      have hmap := map_finsum (coordLin.toAddMonoidHom) hfin
      have heq : (∑ᶠ s : L × (K →₀ ℕ), bodyB a s) =
          coordLin (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
            out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1))) := by
        calc
          (∑ᶠ s : L × (K →₀ ℕ), bodyB a s)
              = ∑ᶠ s : L × (K →₀ ℕ),
                  coordLin ((signF s.2 (m - Finsupp.single a 1) : ℤ) •
                    (∑ r : J,
                      b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                        out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
                      out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) := by
                refine finsum_congr fun s => ?_
                exact (hterm_eq s).symm
          _ = coordLin (∑ᶠ s : L × (K →₀ ℕ),
                  (signF s.2 (m - Finsupp.single a 1) : ℤ) •
                    (∑ r : J,
                      b.repr (((fourierLeftBulkCoefficient degree a s.2 : ℤ) •
                        out j s.1 (s.2 + Finsupp.single a 1) (-1))) r •
                      out r (l0 - s.1) ((m - Finsupp.single a 1) - s.2) (z + 1))) :=
                hmap.symm
          _ = coordLin (((fourierLeftBulkCoefficient degree a (m - Finsupp.single a 1) : ℤ) •
                out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1) ((z + 1) - 1))) := by
                rw [hH]
                rfl
      rw [← heq, hIMG a ha]
    have hG_scalar :
        coordLin (eta l0 • out j l0 m z + xiClass * out j l0 m (z + 1)) =
          ∑ t ∈ FbigU, bodyG t := by
      have hH := hdiv_j j l0 m (z + 1)
      dsimp only at hH
      rw [show z + 1 - 1 = z from by ring] at hH
      have hterm_eq : ∀ s : L × (K →₀ ℕ),
          coordLin ((signF s.2 m : ℤ) •
            (∑ r : J,
              b.repr (eta s.1 • out j s.1 s.2 (-1) +
                xiClass * out j s.1 s.2 0) r •
              out r (l0 - s.1) (m - s.2) (z + 1))) = bodyG s := by
        intro s
        rw [← Int.cast_smul_eq_zsmul ℂ (signF s.2 m) _]
        dsimp only [bodyG, bodyGi]
        simp only [← Module.Basis.coord_apply]
        rw [map_smul]
        simp only [smul_eq_mul]
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul, hcoordLin]
      have hrepr_gGi : ∀ (i' : J) (s : L × (K →₀ ℕ)),
          b.repr ((signF s.2 m : ℤ) •
            (∑ r : J,
              b.repr (eta s.1 • out j s.1 s.2 (-1) +
                xiClass * out j s.1 s.2 0) r •
              out r (l0 - s.1) (m - s.2) (z + 1))) i' = bodyGi i' s := by
        intro i' s
        dsimp only [bodyGi]
        simp only [← Module.Basis.coord_apply]
        rw [← Int.cast_smul_eq_zsmul ℂ (signF s.2 m) _]
        rw [map_smul, map_sum]
        simp only [smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul]
      have hfin : Function.HasFiniteSupport (fun s : L × (K →₀ ℕ) =>
          (signF s.2 m : ℤ) •
            (∑ r : J,
              b.repr (eta s.1 • out j s.1 s.2 (-1) +
                xiClass * out j s.1 s.2 0) r •
              out r (l0 - s.1) (m - s.2) (z + 1))) := by
        refine (Finset.finite_toSet FbigU).subset ?_
        intro s hs
        have hex : ∃ i' : J,
            b.repr ((signF s.2 m : ℤ) •
              (∑ r : J,
                b.repr (eta s.1 • out j s.1 s.2 (-1) +
                  xiClass * out j s.1 s.2 0) r •
                out r (l0 - s.1) (m - s.2) (z + 1))) i' ≠ 0 := by
          by_contra h
          push_neg at h
          apply hs
          apply b.repr.injective
          rw [map_zero]
          ext i'
          simpa using h i'
        obtain ⟨i', hi'⟩ := hex
        rw [hrepr_gGi i' s] at hi'
        exact hbodyGi_subset i' hi'
      have hmap := map_finsum (coordLin.toAddMonoidHom) hfin
      have heq : (∑ᶠ s : L × (K →₀ ℕ), bodyG s) =
          coordLin (eta l0 • out j l0 m z + xiClass * out j l0 m (z + 1)) := by
        calc
          (∑ᶠ s : L × (K →₀ ℕ), bodyG s)
              = ∑ᶠ s : L × (K →₀ ℕ),
                  coordLin ((signF s.2 m : ℤ) •
                    (∑ r : J,
                      b.repr (eta s.1 • out j s.1 s.2 (-1) +
                        xiClass * out j s.1 s.2 0) r •
                      out r (l0 - s.1) (m - s.2) (z + 1))) := by
                refine finsum_congr fun s => ?_
                exact (hterm_eq s).symm
          _ = coordLin (∑ᶠ s : L × (K →₀ ℕ),
                  (signF s.2 m : ℤ) •
                    (∑ r : J,
                      b.repr (eta s.1 • out j s.1 s.2 (-1) +
                        xiClass * out j s.1 s.2 0) r •
                      out r (l0 - s.1) (m - s.2) (z + 1))) :=
                hmap.symm
          _ = coordLin (eta l0 • out j l0 m z + xiClass * out j l0 m (z + 1)) := by
                rw [hH]
                rfl
      rw [← heq, finsum_eq_sum_of_support_subset bodyG hbodyG_subset]
    have hMQ_sum :
        (((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) =
          ∑ t ∈ FbigU, TQ t := by
      have h := hM_Q_coeff i j d m k (z + 1) hm
      rw [h]
      rw [finsum_eq_sum_of_support_subset TQ hTQ_subset]
    let Cup : ℂ := (((((M * cup) i j).coeff d).coeff m).coeff k).coeff (z + 1)
    have hCup_eq : Cup = ∑ r : J,
        ((((M i r).coeff d).coeff m).coeff k).coeff (z + 1) * cupVal r j :=
      hM_cup_coeff i j d m k (z + 1)
    let Ccup : ℂ := (((((cup * M) i j).coeff d).coeff m).coeff k).coeff (z + 1)
    have hFbig_conds : ∀ t ∈ Fbig, t.1.1 ∈ D ∧ t.2 ≤ m := by
      intro t ht
      dsimp only [Fbig] at ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨d2, _, ht⟩ := ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨tb, htb, ht⟩ := ht
      have htb_le : tb ≤ m := Finset.mem_Iic.mp htb
      by_cases hd : d.1 - d2.1 ∈ D
      · rw [dif_pos hd] at ht
        rw [Finset.mem_biUnion] at ht
        obtain ⟨i', _, ht⟩ := ht
        rw [Finset.mem_biUnion] at ht
        obtain ⟨r, _, ht⟩ := ht
        rw [Finset.mem_image] at ht
        obtain ⟨ij, _, ht_eq⟩ := ht
        have ht1 : t.1.1 = d2.1 := by rw [← ht_eq]
        have ht2 : t.2 = tb := by rw [← ht_eq]
        exact ⟨ht1 ▸ d2.2, ht2 ▸ htb_le⟩
      · rw [dif_neg hd] at ht
        simp at ht
    have hpoint : ∀ t ∈ FbigU,
        (∑ a ∈ m.support, if 1 ≤ m a then mu a m * TermB a t else 0) + bodyG t =
          alpha m i * (TQ t + if t = 0 then Cup else 0) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hbulk0 : (∑ a ∈ m.support, if 1 ≤ m a then
            mu a m * TermB a (0 : L × (K →₀ ℕ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hTerm0 : TermB a (0 : L × (K →₀ ℕ)) = 0 := by
            dsimp only [TermB]
            have h0 : ¬ 1 ≤ ((0 : L × (K →₀ ℕ)).2) a := by simp
            rw [if_neg h0]
          rw [hTerm0, mul_zero]
          by_cases h : 1 ≤ m a <;> simp [h]
        have hout_l0 : ∀ r : J,
            b.repr (out r l0 m (z + 1)) i = alpha m i * c i r d m k (z + 1) := by
          intro r
          rw [hout_coord, dif_pos d.2]
        have hG0 : ∀ r : J,
            b.repr (eta ((0 : L × (K →₀ ℕ)).1) • out j ((0 : L × (K →₀ ℕ)).1)
                ((0 : L × (K →₀ ℕ)).2) (-1) +
              xiClass * out j ((0 : L × (K →₀ ℕ)).1) ((0 : L × (K →₀ ℕ)).2) 0) r =
              cupVal r j := by
          intro r
          rw [hG_origin_coord j (0 : L × (K →₀ ℕ)) r]
          simp
        have hsign0 : ((signF ((0 : L × (K →₀ ℕ)).2) m : ℤ) : ℂ) = 1 := by
          rw [hsignF_eq hm (by simp)]
          simp
        have hbodyG0 : bodyG (0 : L × (K →₀ ℕ)) = alpha m i * Cup := by
          dsimp only [bodyG, bodyGi]
          rw [hsign0, one_mul]
          have hsumeq : (∑ r : J,
              b.repr (eta ((0 : L × (K →₀ ℕ)).1) • out j ((0 : L × (K →₀ ℕ)).1)
                  ((0 : L × (K →₀ ℕ)).2) (-1) +
                xiClass * out j ((0 : L × (K →₀ ℕ)).1) ((0 : L × (K →₀ ℕ)).2) 0) r *
                b.repr (out r (l0 - (0 : L × (K →₀ ℕ)).1)
                  (m - (0 : L × (K →₀ ℕ)).2) (z + 1)) i) =
              ∑ r : J, cupVal r j * (alpha m i * c i r d m k (z + 1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hG0 r]
            rw [show l0 - (0 : L × (K →₀ ℕ)).1 = l0 from by simp]
            rw [show m - (0 : L × (K →₀ ℕ)).2 = m from by simp]
            rw [hout_l0 r]
          rw [hsumeq]
          calc
            (∑ r : J, cupVal r j * (alpha m i * c i r d m k (z + 1)))
                = alpha m i * ∑ r : J,
                    ((((M i r).coeff d).coeff m).coeff k).coeff (z + 1) * cupVal r j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [hc_def]
                  ring
            _ = alpha m i * Cup := by rw [hCup_eq]
        have hTQ0 : TQ (0 : L × (K →₀ ℕ)) = 0 := by
          dsimp only [TQ]
          have hle0 : (0 : L × (K →₀ ℕ)).2 ≤ m := by simp
          rw [if_pos hle0]
          have hsum0 : (∑ r : J, get (M i r) (z + 1)
              (l0 - (0 : L × (K →₀ ℕ)).1) (m - (0 : L × (K →₀ ℕ)).2) *
              get (Q r j) 0 (0 : L × (K →₀ ℕ)).1 (0 : L × (K →₀ ℕ)).2) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hQ0 : get (Q r j) 0 ((0 : L × (K →₀ ℕ)).1)
                ((0 : L × (K →₀ ℕ)).2) = 0 := by
              rw [hget_def]
              have h0D : (((0 : L × (K →₀ ℕ)).1).1) ∈ D := by
                simpa using D.zero_mem
              rw [dif_pos h0D, hQraw, if_pos rfl]
              have hd0 : (⟨(((0 : L × (K →₀ ℕ)).1).1), h0D⟩ : D) = 0 :=
                Subtype.ext (by simp)
              rw [hd0]
              have he00 : euler (0 : D) ((0 : L × (K →₀ ℕ)).2) = 0 := by
                dsimp only [euler]; simp
              rw [he00, zero_mul]
            rw [hQ0, mul_zero]
          rw [hsum0, mul_zero]
        rw [hbulk0, zero_add, hbodyG0, hTQ0]
        simp
      · have htF : t ∈ Fbig := by
          rcases Finset.mem_insert.mp ht with h0 | hF
          · exact absurd h0 ht0
          · exact hF
        obtain ⟨hx, htb_le⟩ := hFbig_conds t htF
        let d2 : D := ⟨t.1.1, hx⟩
        let k2 : ℤ := t.1.2
        let m1 : K →₀ ℕ := m - t.2
        have hOS_tb : TauCeti.OddSquarefree p t.2 := hOS_mono hm htb_le
        by_cases hdiff : d.1 - t.1.1 ∈ D
        · let d1 : D := ⟨d.1 - t.1.1, hdiff⟩
          have hleval : (l0 - t.1).1 = d1.1 := rfl
          have hkval : (l0 - t.1).2 = k - k2 := rfl
          have hpar_r : ∀ r : J,
              ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) ≠ 0 →
                (TauCeti.oddDegree p m1 : ZMod 2) =
                  (δ i : ZMod 2) + (δ r : ZMod 2) := by
            intro r hne
            exact hMpar i r d1 m1 (k - k2) (z + 1) (by rw [hc_def]; exact hne)
          have hTermB_eval : ∀ a ∈ m.support,
              mu a m * TermB a t =
                if 1 ≤ t.2 a then
                  alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    (t.2 a : ℂ) *
                    ∑ r : J,
                      ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) *
                      ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1)
                else 0 := by
            intro a _
            have hu_le : t.2 - Finsupp.single a 1 ≤ m - Finsupp.single a 1 := by
              rw [Finsupp.le_def]
              intro k'
              rw [Finsupp.tsub_apply, Finsupp.tsub_apply]
              have hle_k' := (Finsupp.le_def.mp htb_le) k'
              by_cases hka : k' = a
              · rw [hka]
                simp only [Finsupp.single_eq_same]
                have hle_a := (Finsupp.le_def.mp htb_le) a
                omega
              · rw [Finsupp.single_eq_of_ne hka]
                omega
            dsimp only [TermB]
            by_cases hta : 1 ≤ t.2 a
            · simp only [if_pos hta]
              have hmeu : (m - Finsupp.single a 1) - (t.2 - Finsupp.single a 1) = m1 := by
                apply Finsupp.ext
                intro k'
                dsimp only [m1]
                rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply,
                  Finsupp.tsub_apply]
                by_cases hka : k' = a
                · rw [hka]
                  simp only [Finsupp.single_eq_same]
                  have hle_a := (Finsupp.le_def.mp htb_le) a
                  omega
                · rw [Finsupp.single_eq_of_ne hka]
                  have hle_k' := (Finsupp.le_def.mp htb_le) k'
                  omega
              have huaddtb : (t.2 - Finsupp.single a 1) + Finsupp.single a 1 = t.2 :=
                hsubadd t.2 a hta
              have hOS_me : TauCeti.OddSquarefree p (m - Finsupp.single a 1) :=
                hOS_mono hm tsub_le_self
              have hsignm1 : ((signF (t.2 - Finsupp.single a 1)
                  (m - Finsupp.single a 1) : ℤ) : ℂ) =
                  (-1 : ℂ) ^ TauCeti.koszulExponent p
                    (t.2 - Finsupp.single a 1) m1 := by
                have h := hsignF_eq hOS_me hu_le
                rwa [hmeu] at h
              have hbody_eq : bodyB a (t.1, t.2 - Finsupp.single a 1) =
                  ((-1 : ℂ) ^ TauCeti.koszulExponent p
                      (t.2 - Finsupp.single a 1) m1) *
                    ∑ r : J,
                      ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) *
                      ((fourierLeftBulkCoefficient degree a
                        (t.2 - Finsupp.single a 1) : ℂ) * alpha t.2 r *
                        (alpha m1 i *
                          ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1))) := by
                dsimp only [bodyB, bodyBi]
                rw [hsignm1]
                congr 1
                refine Finset.sum_congr rfl fun r _ => ?_
                have hfirst : b.repr (((fourierLeftBulkCoefficient degree a
                    (t.2 - Finsupp.single a 1) : ℤ) •
                    out j t.1 ((t.2 - Finsupp.single a 1) + Finsupp.single a 1) (-1))) r =
                    (fourierLeftBulkCoefficient degree a
                      (t.2 - Finsupp.single a 1) : ℂ) * alpha t.2 r *
                      ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) := by
                  rw [hFA_coord a j (t.1, t.2 - Finsupp.single a 1) r, dif_pos hx]
                  have hd2eq : (⟨t.1.1, hx⟩ : D) = d2 := Subtype.ext rfl
                  rw [huaddtb, hd2eq]
                  simp only [hc_def, k2, d2]
                have hsecond : b.repr (out r (l0 - t.1)
                    ((m - Finsupp.single a 1) - (t.2 - Finsupp.single a 1)) (z + 1)) i =
                    alpha m1 i *
                      ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) := by
                  rw [hmeu, hout_coord]
                  have hd1' : (l0 - t.1).1 ∈ D := by rwa [hleval]
                  rw [dif_pos hd1']
                  have hsubD : (⟨(l0 - t.1).1, hd1'⟩ : D) = d1 := Subtype.ext hleval
                  rw [show (l0 - t.1).2 = k - k2 from hkval, hsubD]
                  simp only [hc_def]
                rw [hfirst, hsecond]
                ring
              have hmu_body := congrArg (fun x : ℂ => mu a m * x) hbody_eq
              have hpull : mu a m * bodyB a (t.1, t.2 - Finsupp.single a 1) =
                  ∑ r : J, mu a m *
                    (((-1 : ℂ) ^ TauCeti.koszulExponent p
                        (t.2 - Finsupp.single a 1) m1) *
                      ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) *
                      ((fourierLeftBulkCoefficient degree a
                        (t.2 - Finsupp.single a 1) : ℂ) * alpha t.2 r *
                        (alpha m1 i *
                          ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1)))) := by
                calc
                  mu a m * bodyB a (t.1, t.2 - Finsupp.single a 1)
                      = mu a m * (((-1 : ℂ) ^ TauCeti.koszulExponent p
                            (t.2 - Finsupp.single a 1) m1) *
                          ∑ r : J,
                            ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) *
                            ((fourierLeftBulkCoefficient degree a
                              (t.2 - Finsupp.single a 1) : ℂ) * alpha t.2 r *
                              (alpha m1 i *
                                ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1)))) := by
                        rw [hbody_eq]
                  _ = _ := by
                        rw [← mul_assoc, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        ring
              rw [hpull]
              trans ∑ r : J,
                  (alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    (t.2 a : ℂ)) *
                    ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) *
                    ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1)
              · refine Finset.sum_congr rfl fun r _ => ?_
                by_cases hci : ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) = 0
                · simp [hci]
                · have hpar := hpar_r r hci
                  have hbst := hbulk_step a m t.2 i r hm hOS_tb htb_le hta hpar
                  calc
                    mu a m * (((-1 : ℂ) ^ TauCeti.koszulExponent p
                          (t.2 - Finsupp.single a 1) m1) *
                        ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) *
                        ((fourierLeftBulkCoefficient degree a
                          (t.2 - Finsupp.single a 1) : ℂ) * alpha t.2 r *
                          (alpha m1 i *
                            ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1))))
                        = (((-1 : ℂ) ^ TauCeti.koszulExponent p
                              (t.2 - Finsupp.single a 1) (m - t.2)) *
                            alpha (m - t.2) i *
                            (mu a m * (fourierLeftBulkCoefficient degree a
                              (t.2 - Finsupp.single a 1) : ℂ)) *
                            alpha t.2 r) *
                            ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) *
                            ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) := by
                          dsimp only [m1]; ring
                    _ = (alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                            (t.2 a : ℂ)) *
                            ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1) *
                            ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1) := by
                          rw [hbst]; ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                ring
            · rw [if_neg hta, mul_zero, if_neg hta]
          let Acoef (r : J) : ℂ :=
            ((((M i r).coeff d1).coeff m1).coeff (k - k2)).coeff (z + 1)
          let Bcoef (r : J) : ℂ :=
            ((((M r j).coeff d2).coeff t.2).coeff k2).coeff (-1)
          have hmadd : m1 + t.2 = m := by
            apply Finsupp.ext
            intro x
            dsimp only [m1]
            rw [Finsupp.add_apply, Finsupp.tsub_apply]
            have hle := (Finsupp.le_def.mp htb_le) x
            omega
          have hsign_t : ((signF t.2 m : ℤ) : ℂ) =
              (-1 : ℂ) ^ TauCeti.koszulExponent p t.2 m1 := by
            have h := hsignF_eq hm htb_le
            simpa only [m1] using h
          have hG_rep : ∀ r : J,
              b.repr (out r (l0 - t.1) m1 (z + 1)) i =
                alpha m1 i * Acoef r := by
            intro r
            rw [hout_coord]
            have hd1mem : (l0 - t.1).1 ∈ D := by
              rw [hleval]; exact d1.2
            rw [dif_pos hd1mem]
            have hsubD : (⟨(l0 - t.1).1, hd1mem⟩ : D) = d1 :=
              Subtype.ext hleval
            rw [show (l0 - t.1).2 = k - k2 from hkval, hsubD]
            simp only [hc_def, Acoef]
          have hGsum :
              (∑ r : J,
                b.repr (eta t.1 • out j t.1 t.2 (-1) +
                  xiClass * out j t.1 t.2 0) r *
                b.repr (out r (l0 - t.1) m1 (z + 1)) i) =
              ∑ r : J,
                eta t.1 * (alpha m1 i *
                  (alpha t.2 r * Bcoef r * Acoef r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hG_origin_coord j t r]
            have hif : (if h : t.1.1 ∈ D then eta t.1 * alpha t.2 r *
                c r j ⟨t.1.1, h⟩ t.2 t.1.2 (-1) else 0) =
                eta t.1 * alpha t.2 r * Bcoef r := by
              rw [dif_pos hx]
              simp only [hc_def, Bcoef, d2, k2]
            rw [hif, if_neg ht0, add_zero, hG_rep r]
            ring
          have hbodyG_eval : bodyG t =
              eta t.1 * alpha m i *
                ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                ∑ r : J, (Acoef r * Bcoef r) := by
            dsimp only [bodyG, bodyGi]
            rw [hsign_t, hGsum]
            calc
              ((-1 : ℂ) ^ TauCeti.koszulExponent p t.2 m1) *
                  ∑ r : J, eta t.1 * (alpha m1 i *
                    (alpha t.2 r * Bcoef r * Acoef r))
                  = ∑ r : J,
                      ((-1 : ℂ) ^ TauCeti.koszulExponent p t.2 m1) *
                      (eta t.1 * (alpha m1 i *
                        (alpha t.2 r * Bcoef r * Acoef r))) := by
                    rw [Finset.mul_sum]
              _ = ∑ r : J, eta t.1 * alpha m i *
                    ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    (Acoef r * Bcoef r) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    by_cases hA : Acoef r = 0
                    · rw [hA]; ring
                    · have hpar := hpar_r r (by simpa only [Acoef] using hA)
                      have hs : TauCeti.OddSquarefree p (m1 + t.2) := by
                        rw [hmadd]; exact hm
                      have hsign := hsign_core t.2 m1 i r hs hpar
                      rw [hmadd] at hsign
                      calc
                        ((-1 : ℂ) ^ TauCeti.koszulExponent p t.2 m1) *
                            (eta t.1 * (alpha m1 i *
                              (alpha t.2 r * Bcoef r * Acoef r)))
                            = eta t.1 *
                                (((((-1 : ℂ) ^ TauCeti.koszulExponent p t.2 m1) *
                                  alpha m1 i) * alpha t.2 r) *
                                  (Bcoef r * Acoef r)) := by ring
                        _ = eta t.1 *
                                ((alpha m i *
                                  ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2)) *
                                  (Bcoef r * Acoef r)) := by rw [hsign]
                        _ = eta t.1 * alpha m i *
                              ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                              (Acoef r * Bcoef r) := by ring
              _ = eta t.1 * alpha m i *
                    ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    ∑ r : J, (Acoef r * Bcoef r) := by
                    rw [Finset.mul_sum]
          have hbulk_terms : ∀ a ∈ m.support,
              (if 1 ≤ m a then mu a m * TermB a t else 0) =
                if 1 ≤ t.2 a then
                  alpha m i *
                    ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    (t.2 a : ℂ) *
                    (∑ r : J, (Acoef r * Bcoef r))
                else 0 := by
            intro a ha
            by_cases hma : 1 ≤ m a
            · rw [if_pos hma, hTermB_eval a ha]
            · rw [if_neg hma]
              have hta0 : ¬ 1 ≤ t.2 a := by
                intro hta
                have hle := (Finsupp.le_def.mp htb_le) a
                omega
              rw [if_neg hta0]
          have hbulk_eval :
              (∑ a ∈ m.support,
                if 1 ≤ m a then mu a m * TermB a t else 0) =
                alpha m i *
                  ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                  ((Finsupp.degree t.2 : ℕ) : ℂ) *
                  ∑ r : J, (Acoef r * Bcoef r) := by
            rw [Finset.sum_congr rfl hbulk_terms]
            have hfilter : m.support.filter (fun a => 1 ≤ t.2 a) =
                t.2.support := by
              ext a
              simp only [Finset.mem_filter, Finsupp.mem_support_iff]
              constructor
              · rintro ⟨_, hta⟩
                omega
              · intro ha
                have hle := (Finsupp.le_def.mp htb_le) a
                exact ⟨by omega, by omega⟩
            rw [← Finset.sum_filter, hfilter]
            calc
              (∑ a ∈ t.2.support,
                  alpha m i *
                    ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    (t.2 a : ℂ) *
                    (∑ r : J, (Acoef r * Bcoef r)))
                  = (alpha m i *
                      ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                      (∑ r : J, (Acoef r * Bcoef r))) *
                      ∑ a ∈ t.2.support, (t.2 a : ℂ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    ring
              _ = (alpha m i *
                      ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                      (∑ r : J, (Acoef r * Bcoef r))) *
                      ((Finsupp.degree t.2 : ℕ) : ℂ) := by
                    have hdeg : ((Finsupp.degree t.2 : ℕ) : ℂ) =
                        ∑ a ∈ t.2.support, (t.2 a : ℂ) := by
                      rw [Finsupp.degree_apply, Nat.cast_sum]
                    rw [hdeg]
              _ = alpha m i *
                    ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                    ((Finsupp.degree t.2 : ℕ) : ℂ) *
                    ∑ r : J, (Acoef r * Bcoef r) := by ring
          have hTQ_eval :
              TQ t = ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 t.2) *
                (euler d2 t.2 *
                  ∑ r : J, (Acoef r * Bcoef r)) := by
            dsimp only [TQ]
            rw [if_pos htb_le]
            congr 1
            have hgetM : ∀ r : J,
                get (M i r) (z + 1) (l0 - t.1) m1 = Acoef r := by
              intro r
              dsimp only [Acoef]; rw [hget_def]
              have hd1mem : (l0 - t.1).1 ∈ D := by
                rw [hleval]; exact d1.2
              rw [dif_pos hd1mem]
              have hsubD : (⟨(l0 - t.1).1, hd1mem⟩ : D) = d1 :=
                Subtype.ext hleval
              rw [show (l0 - t.1).2 = k - k2 from hkval, hsubD]
            have hgetQ : ∀ r : J,
                get (Q r j) 0 t.1 t.2 = euler d2 t.2 * Bcoef r := by
              intro r
              dsimp only [Bcoef]; rw [hget_def]
              rw [dif_pos hx]
              have hq := hQraw r j d2 t.2 k2 0
              simp only [if_pos rfl] at hq
              exact hq
            calc
              (∑ r : J, get (M i r) (z + 1) (l0 - t.1) m1 *
                  get (Q r j) 0 t.1 t.2)
                  = ∑ r : J,
                      Acoef r * (euler d2 t.2 * Bcoef r) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [hgetM r, hgetQ r]
              _ = euler d2 t.2 *
                    ∑ r : J, (Acoef r * Bcoef r) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    ring
          have heta_t : eta t.1 = ((energy d2 : ℝ) : ℂ) := by
                  simpa only [d2] using hηE t.1.1 hx t.1.2
          rw [hbulk_eval, hbodyG_eval, hTQ_eval]
          rw [if_neg ht0, add_zero, heta_t]
          dsimp only [euler]
          ring
        · have hTermB_zero : ∀ a : K, TermB a t = 0 := by
            intro a
            dsimp only [TermB]
            by_cases hta : 1 ≤ t.2 a
            · rw [if_pos hta]
              dsimp only [bodyB, bodyBi]
              have houtzero : ∀ r : J,
                  b.repr (out r (l0 - t.1)
                    ((m - Finsupp.single a 1) - (t.2 - Finsupp.single a 1))
                    (z + 1)) i = 0 := by
                intro r
                rw [hout_coord]
                have hcond : ¬ (l0 - t.1).1 ∈ D := by
                  have he : (l0 - t.1).1 = d.1 - t.1.1 := rfl
                  rwa [he]
                rw [dif_neg hcond]
              simp [houtzero]
            · rw [if_neg hta]
          have hbodyG_zero : bodyG t = 0 := by
            dsimp only [bodyG, bodyGi]
            have houtzero : ∀ r : J,
                b.repr (out r (l0 - t.1) (m - t.2) (z + 1)) i = 0 := by
              intro r
              rw [hout_coord]
              have hcond : ¬ (l0 - t.1).1 ∈ D := by
                have he : (l0 - t.1).1 = d.1 - t.1.1 := rfl
                rwa [he]
              rw [dif_neg hcond]
            simp [houtzero]
          have hTQ_zero : TQ t = 0 := by
            dsimp only [TQ]
            rw [if_pos htb_le]
            have hsum0 : (∑ r : J, get (M i r) (z + 1) (l0 - t.1) (m - t.2) *
                get (Q r j) 0 t.1 t.2) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              have hM0 : get (M i r) (z + 1) (l0 - t.1) (m - t.2) = 0 := by
                rw [hget_def]
                have hcond : ¬ (l0 - t.1).1 ∈ D := by
                  have he : (l0 - t.1).1 = d.1 - t.1.1 := rfl
                  rwa [he]
                rw [dif_neg hcond]
              rw [hM0, zero_mul]
            rw [hsum0, mul_zero]
          have hbulk_sum_zero : (∑ a ∈ m.support,
              if 1 ≤ m a then mu a m * TermB a t else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hTermB_zero a, mul_zero]
            by_cases h : 1 ≤ m a <;> simp [h]
          rw [hbulk_sum_zero, zero_add, hbodyG_zero, hTQ_zero]
          simp [ht0]
    have hout_l0_i : coordLin (out j l0 m z) =
        alpha m i * ((((M i j).coeff d).coeff m).coeff k).coeff z := by
      change b.repr (out j l0 m z) i = _
      rw [hout_coord j l0 m z i]
      have hmem : l0.1 ∈ D := d.2
      rw [dif_pos hmem]
      have hsubD : (⟨l0.1, hmem⟩ : D) = d := Subtype.ext rfl
      rw [show l0.2 = k from rfl, hsubD]
      simp only [hc_def]
    have hbulk_eval_coord :
        (∑ t ∈ FbigU, ∑ a ∈ m.support,
          if 1 ≤ m a then mu a m * TermB a t else 0) =
        ((Finsupp.degree m : ℕ) : ℂ) * (alpha m i *
          ((((M i j).coeff d).coeff m).coeff k).coeff z) := by
      have hcoord_eq := congrArg coordLin hbulk_lhs
      have hcoord_lhs : coordLin
          (∑ a ∈ m.support, if 1 ≤ m a then
            mu a m • (((fourierLeftBulkCoefficient degree a
              (m - Finsupp.single a 1) : ℤ) •
              out j l0 ((m - Finsupp.single a 1) + Finsupp.single a 1)
              ((z + 1) - 1))) else 0) =
          ∑ a ∈ m.support, if 1 ≤ m a then
            mu a m * (∑ t ∈ FbigU, TermB a t) else 0 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases hma : 1 ≤ m a
        · rw [if_pos hma, if_pos hma, map_smul, smul_eq_mul,
            hbulk_scalar_a a ha]
        · rw [if_neg hma, if_neg hma, map_zero]
      have hcoord_rhs : coordLin (((Finsupp.degree m : ℕ) : ℂ) • out j l0 m z) =
          ((Finsupp.degree m : ℕ) : ℂ) * (alpha m i *
            ((((M i j).coeff d).coeff m).coeff k).coeff z) := by
        rw [map_smul, smul_eq_mul, hout_l0_i]
      have hswap :
          (∑ a ∈ m.support, if 1 ≤ m a then
            mu a m * (∑ t ∈ FbigU, TermB a t) else 0) =
          ∑ t ∈ FbigU, ∑ a ∈ m.support,
            if 1 ≤ m a then mu a m * TermB a t else 0 := by
        calc
          (∑ a ∈ m.support, if 1 ≤ m a then
              mu a m * (∑ t ∈ FbigU, TermB a t) else 0)
              = ∑ a ∈ m.support, ∑ t ∈ FbigU,
                  (if 1 ≤ m a then mu a m * TermB a t else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases hma : 1 ≤ m a
                · rw [if_pos hma, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [if_pos hma]
                · rw [if_neg hma]
                  symm
                  exact Finset.sum_eq_zero fun t _ => by rw [if_neg hma]
          _ = ∑ t ∈ FbigU, ∑ a ∈ m.support,
                  if 1 ≤ m a then mu a m * TermB a t else 0 :=
                Finset.sum_comm
      rw [← hswap]
      exact hcoord_lhs.symm.trans (hcoord_eq.trans hcoord_rhs)
    have hG_coord_eq :
        (((energy d : ℝ) : ℂ) * (alpha m i *
            ((((M i j).coeff d).coeff m).coeff k).coeff z) +
          alpha m i * Ccup) =
        ∑ t ∈ FbigU, bodyG t := by
      have hCcup_eq : Ccup = ∑ r : J,
          ((((M r j).coeff d).coeff m).coeff k).coeff (z + 1) * cupVal i r := by
        dsimp only [Ccup]
        rw [hcup_M_coeff i j d m k (z + 1)]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      have hxi_coord :
          coordLin (xiClass * out j l0 m (z + 1)) = alpha m i * Ccup := by
        change b.repr (xiClass * out j l0 m (z + 1)) i = _
        rw [hxi_out_coord j l0 m (z + 1) i]
        have hmem : l0.1 ∈ D := d.2
        rw [dif_pos hmem]
        have hsum_c : (∑ r : J,
            c r j ⟨l0.1, hmem⟩ m l0.2 (z + 1) * cupVal i r) =
            ∑ r : J,
              ((((M r j).coeff d).coeff m).coeff k).coeff (z + 1) *
                cupVal i r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsubD : (⟨l0.1, hmem⟩ : D) = d := Subtype.ext rfl
          rw [hsubD, show l0.2 = k from rfl]
          simp only [hc_def]
        rw [hsum_c, ← hCcup_eq]
      have hcoord_eta :
          coordLin (eta l0 • out j l0 m z) =
            ((energy d : ℝ) : ℂ) * (alpha m i *
              ((((M i j).coeff d).coeff m).coeff k).coeff z) := by
        rw [map_smul, smul_eq_mul, hout_l0_i]
        have heta_l0 : eta l0 = ((energy d : ℝ) : ℂ) := by
              simpa only [l0] using hηE d.1 d.2 k
        rw [heta_l0]
      have h1 : coordLin (eta l0 • out j l0 m z +
          xiClass * out j l0 m (z + 1)) =
          ((energy d : ℝ) : ℂ) * (alpha m i *
            ((((M i j).coeff d).coeff m).coeff k).coeff z) +
          alpha m i * Ccup := by
        rw [map_add, hcoord_eta, hxi_coord]
      exact h1.symm.trans hG_scalar
    have hsum_total :
        (∑ t ∈ FbigU,
          ((∑ a ∈ m.support,
            if 1 ≤ m a then mu a m * TermB a t else 0) + bodyG t)) =
        ∑ t ∈ FbigU,
          alpha m i * (TQ t + if t = 0 then Cup else 0) :=
      Finset.sum_congr rfl fun t ht => hpoint t ht
    have hLHS :
        (∑ t ∈ FbigU,
          ((∑ a ∈ m.support,
            if 1 ≤ m a then mu a m * TermB a t else 0) + bodyG t)) =
        euler d m * (alpha m i *
          ((((M i j).coeff d).coeff m).coeff k).coeff z) +
          alpha m i * Ccup := by
      rw [Finset.sum_add_distrib, hbulk_eval_coord, ← hG_coord_eq]
      dsimp only [euler]
      ring
    have hRHS :
        (∑ t ∈ FbigU,
          alpha m i * (TQ t + if t = 0 then Cup else 0)) =
        alpha m i *
          ((((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) + Cup) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hTQsum : (∑ t ∈ FbigU, TQ t) =
          (((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) :=
        hMQ_sum.symm
      have h0sum :
          (∑ t ∈ FbigU, (if t = 0 then Cup else 0)) = Cup := by
        trans (if (0 : L × (K →₀ ℕ)) = 0 then Cup else 0)
        · refine Finset.sum_eq_single (0 : L × (K →₀ ℕ)) ?_ ?_
          · intro b _ hb
            rw [if_neg hb]
          · intro h0not
            exact absurd (Finset.mem_insert_self 0 Fbig) h0not
        · simp
      rw [hTQsum, h0sum]
    have hEq_alpha :
        alpha m i * (euler d m *
          ((((M i j).coeff d).coeff m).coeff k).coeff z + Ccup) =
        alpha m i *
          ((((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) + Cup) := by
      have h := hLHS.symm.trans (hsum_total.trans hRHS)
      calc
        alpha m i * (euler d m *
            ((((M i j).coeff d).coeff m).coeff k).coeff z + Ccup)
            = euler d m * (alpha m i *
                ((((M i j).coeff d).coeff m).coeff k).coeff z) +
                alpha m i * Ccup := by ring
        _ = alpha m i *
              ((((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) + Cup) := h
    have hαne : alpha m i ≠ 0 := by
      rw [halpha_def]
      exact pow_ne_zero _ (by norm_num)
    have hscalar_eq :
        euler d m * ((((M i j).coeff d).coeff m).coeff k).coeff z + Ccup =
        (((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) + Cup := by
      apply mul_left_cancel₀ hαne
      exact hEq_alpha
    have hcoef_target :
        coef ((M * (cup + Q) - cup * M) i j) d m k (z + 1) =
          (((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) +
            Cup - Ccup := by
      have hsub : coef ((M * (cup + Q) - cup * M) i j) d m k (z + 1) =
          coef ((M * (cup + Q)) i j) d m k (z + 1) - Ccup := by
        change coefR d m k (z + 1)
            ((M * (cup + Q) - cup * M) i j) =
          coefR d m k (z + 1) ((M * (cup + Q)) i j) -
            coefR d m k (z + 1) ((cup * M) i j)
        rw [Matrix.sub_apply, map_sub]
      have hdist : coef ((M * (cup + Q)) i j) d m k (z + 1) =
          Cup + (((((M * Q) i j).coeff d).coeff m).coeff k).coeff (z + 1) := by
        have hmul : (M * (cup + Q)) i j = (M * cup) i j + (M * Q) i j := by
          rw [Matrix.mul_add, Matrix.add_apply]
        change coefR d m k (z + 1) ((M * (cup + Q)) i j) =
          coefR d m k (z + 1) ((M * cup) i j) +
            coefR d m k (z + 1) ((M * Q) i j)
        rw [hmul, map_add]
      rw [hsub, hdist]
      ring
    change euler d m * ((((M i j).coeff d).coeff m).coeff k).coeff z =
      coef ((M * (cup + Q) - cup * M) i j) d m k (z + 1)
    rw [hcoef_target, ← hscalar_eq]
    ring
  · have hL : ((((M i j).coeff d).coeff m).coeff k).coeff z = 0 :=
      hzero_nonodd (M i j) d m k z hm
    have hA0 : (((((M * (cup + Q)) i j).coeff d).coeff m).coeff k).coeff (z + 1) = 0 :=
      hzero_nonodd _ d m k (z + 1) hm
    have hB0 : (((((cup * M) i j).coeff d).coeff m).coeff k).coeff (z + 1) = 0 :=
      hzero_nonodd _ d m k (z + 1) hm
    change euler d m * ((((M i j).coeff d).coeff m).coeff k).coeff z =
      (((((M * (cup + Q)) i j).coeff d).coeff m).coeff k).coeff (z + 1) -
        (((((cup * M) i j).coeff d).coeff m).coeff k).coeff (z + 1)
    simp [hL, hA0, hB0]

end HodgeAtoms
