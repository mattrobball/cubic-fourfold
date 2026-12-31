module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import Mathlib.Basic.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_weight
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical DirectSum
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Any cohomology class on a smooth projective complex variety `Y` has zero component in every
degree strictly greater than `2 * dim Y`. -/
theorem ordinaryCohomologyRing_component_eq_zero_of_gt
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ)
    (hk : 2 * TopologicalSpace.dim Y.over.left < k) :
    x k = 0 := by
  have : IsProjective Y.over.hom := Y.projective
  have : IsProper Y.over.hom := inferInstance
  have : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let V : ℕ → Type := fun n =>
    ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  have hzero : B (DirectSum.of V k (x k)) = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply]
    refine DirectSum.induction_on y (map_zero _) (fun r c => ?_)
      (fun y₁ y₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    exact bulkPairing_eq_zero_of_degree_ne Y B cor hIn k r (x k) c (by omega)
  have h1 := B.injective (hzero.trans (map_zero B).symm)
  have h2 := congrFun (congrArg DFunLike.coe h1) k
  rwa [DirectSum.of_eq_same, DirectSum.zero_apply] at h2

/-- For a constant-polynomial input at `(0, 0)` and a primary parameter supported on a
positive-energy submonoid `D` and vanishing at `(0, k, 0)`, fixing `(d, m, z)` confines the
`Λ`-component of the curve exponent of any nonzero raw summand (for any integer `k₀`) to a finite
set, and uniformly bounds `|c₁(T_Y) · β|`. -/
theorem ordinaryFourierSolutionRawTerm_push_and_c1_finite
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) (Y.over.left ↘ Spec (.of ℂ))]
    {Λ K : Type} [AddCommGroup Λ] [LinearOrder K]
    (D : AddSubmonoid Λ) (eD : D →+ ℝ)
    (heD_pos : ∀ x : D, x ≠ 0 → 0 < eD x)
    (heD_fin : ∀ B : ℝ, {x : D | eD x < B}.Finite)
    (bulkDegree : K → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexp_mem : ∀ β, (exponent β).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ a, ∃ c, b a = DirectSum.of _ (deg a) c)
    (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτD : ∀ d k m, d ∉ D → τ (d, k) m = 0)
    (hτ0 : ∀ k, τ (0, k) 0 = 0)
    (a_in : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : Λ) (m : K →₀ ℕ) (z : ℤ) :
    ∃ (S_push : Set Λ) (C_c1 : ℤ), S_push.Finite ∧
      ∀ (k₀ : ℤ) (β : effectiveNumericalCurveClasses Y.structureMap)
        (k : ℕ) (a : Fin N) (vIndex : (Λ × ℤ) × (K →₀ ℕ))
        (factors : List (Fin N × ((Λ × ℤ) × (K →₀ ℕ)))),
        ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
          (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C a_in else 0)
          (d, k₀) m z (β, k, a, vIndex, factors) ≠ 0 →
        (exponent β).1 ∈ S_push ∧
        |numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) β| ≤ C_c1 := by
  have heD_nonneg : ∀ x : D, 0 ≤ eD x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact (heD_pos x hx).le
  by_cases hd : d ∈ D
  · have hD_fin := finite_decompositions_of_energy D eD heD_pos heD_fin
    have hprod := finite_decompositions_prod D (⊤ : AddSubmonoid (K →₀ ℕ)) hD_fin
      (fun n _ => finite_decompositions_finsupp n)
    let S_decomp : Finset (List (Λ × (K →₀ ℕ))) := (hprod (d, m) ⟨hd, trivial⟩).toFinset
    let Lmax : ℕ := S_decomp.sup List.length
    let S_push : Set Λ := Subtype.val '' {y : D | eD y < eD ⟨d, hd⟩ + 1}
    have hS_push : S_push.Finite := (heD_fin (eD ⟨d, hd⟩ + 1)).image Subtype.val
    let M_deg : ℕ := Finset.univ.sup deg
    let C_c1 : ℤ :=
      (M_deg : ℤ) + 2 * ((-z).toNat : ℤ) + (Lmax : ℤ) * (2 + (M_deg : ℤ)) +
        2 * (TopologicalSpace.dim Y.over.left : ℤ)
    refine ⟨S_push, C_c1, hS_push, ?_⟩
    intro k₀ β k a vIndex factors hne
    rcases vIndex with ⟨l₀, m₀⟩
    rw [ordinaryFourierSolutionRawTerm_def] at hne
    dsimp only at hne
    have hguard : ¬ (exponent β + (((l₀, m₀) :: factors.map Prod.snd).map Prod.fst).sum ≠ (d, k₀) ∨
        (((l₀, m₀) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
        ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
      intro hg
      exact hne (ite_eq_left hg)
    rw [ite_eq_right hguard] at hne
    push Not at hguard
    obtain ⟨hexp, hm_sum, hkz, -, -⟩ := hguard
    have hv_ne : ((if l₀ = 0 ∧ m₀ = 0 then Polynomial.C a_in else 0).coeff k) ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    have hl₀ : l₀ = 0 ∧ m₀ = 0 := by
      by_contra hnot
      rw [ite_eq_right hnot, Polynomial.coeff_zero] at hv_ne
      exact hv_ne rfl
    obtain ⟨rfl, rfl⟩ := hl₀
    have hk0 : k = 0 := by
      rw [ite_eq_left ⟨rfl, rfl⟩, Polynomial.coeff_C] at hv_ne
      by_contra hk
      exact hv_ne (ite_eq_right hk)
    subst hk0
    have hfac_ne : ∀ x ∈ factors, τ x.2.1 x.2.2 ≠ 0 := by
      intro x hx h0
      apply hne
      have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [h0]⟩)
      simp [hprod0]
    have hfac_D : ∀ x ∈ factors, x.2.1.1 ∈ D := by
      intro x hx
      by_contra hnot
      exact hfac_ne x hx (hτD x.2.1.1 x.2.1.2 x.2.2 hnot)
    have hfac_nz : ∀ x ∈ factors, (x.2.1.1, x.2.2) ≠ (0, 0) := by
      intro x hx h0
      have h1 : x.2.1.1 = 0 := congrArg Prod.fst h0
      have h2 : x.2.2 = 0 := congrArg Prod.snd h0
      have hx1 : x.2.1 = (0, x.2.1.2) := Prod.ext h1 rfl
      exact hfac_ne x hx (by rw [hx1, h2]; exact hτ0 x.2.1.2)
    have hsum_fst : ∀ fs : List (Fin N × ((Λ × ℤ) × (K →₀ ℕ))),
        (((fs.map Prod.snd).map Prod.fst).sum).1 = (fs.map fun x => x.2.1.1).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Prod.fst_add, ih]
    have hsum_snd : ∀ fs : List (Fin N × ((Λ × ℤ) × (K →₀ ℕ))),
        ((fs.map Prod.snd).map Prod.snd).sum = (fs.map fun x => x.2.2).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]
    have hd_sum : (exponent β).1 + (factors.map fun x => x.2.1.1).sum = d := by
      have h1 := congrArg Prod.fst hexp
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, zero_add] at h1
      rwa [hsum_fst] at h1
    have hm_fac : (factors.map fun x => x.2.2).sum = m := by
      simp only [List.map_cons, List.sum_cons, zero_add] at hm_sum
      rwa [hsum_snd] at hm_sum
    have hfac_sum_D : (factors.map fun x => x.2.1.1).sum ∈ D :=
      D.list_sum_mem fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hfac_D x hx
    have hpush_mem : (exponent β).1 ∈ S_push := by
      refine ⟨⟨(exponent β).1, hexp_mem β⟩, ?_, rfl⟩
      have heq : (⟨(exponent β).1, hexp_mem β⟩ : D) +
          ⟨(factors.map fun x => x.2.1.1).sum, hfac_sum_D⟩ = ⟨d, hd⟩ :=
        Subtype.ext hd_sum
      have headd : eD ⟨(exponent β).1, hexp_mem β⟩ +
          eD ⟨(factors.map fun x => x.2.1.1).sum, hfac_sum_D⟩ = eD ⟨d, hd⟩ := by
        rw [← map_add, heq]
      show eD ⟨(exponent β).1, hexp_mem β⟩ < eD ⟨d, hd⟩ + 1
      linarith [heD_nonneg ⟨(factors.map fun x => x.2.1.1).sum, hfac_sum_D⟩]
    let fs_fac : List (Λ × (K →₀ ℕ)) := factors.map fun x => (x.2.1.1, x.2.2)
    have hfs_fac_sum : fs_fac.sum = ((factors.map fun x => x.2.1.1).sum, m) := by
      have haux : ∀ fs : List (Fin N × ((Λ × ℤ) × (K →₀ ℕ))),
          (fs.map fun x => (x.2.1.1, x.2.2)).sum =
            ((fs.map fun x => x.2.1.1).sum, (fs.map fun x => x.2.2).sum) := by
        intro fs
        induction fs with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [haux factors, hm_fac]
    have hlen_le : factors.length ≤ Lmax := by
      let fs : List (Λ × (K →₀ ℕ)) :=
        if (exponent β).1 = 0 then fs_fac else ((exponent β).1, (0 : K →₀ ℕ)) :: fs_fac
      have hfs_mem : fs ∈ S_decomp := by
        rw [Set.Finite.mem_toFinset]
        by_cases h0 : (exponent β).1 = 0
        · dsimp only [fs]
          rw [ite_eq_left h0]
          refine ⟨fun y hy => ?_, ?_⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact ⟨⟨hfac_D x hx, trivial⟩, hfac_nz x hx⟩
          · rw [hfs_fac_sum, ← hd_sum, h0, zero_add]
        · dsimp only [fs]
          rw [ite_eq_right h0]
          refine ⟨fun y hy => ?_, ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨⟨hexp_mem β, trivial⟩, fun h => h0 (congrArg Prod.fst h)⟩
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy'
              exact ⟨⟨hfac_D x hx, trivial⟩, hfac_nz x hx⟩
          · rw [List.sum_cons, hfs_fac_sum]
            exact Prod.ext hd_sum (zero_add m)
      have hsup : fs.length ≤ Lmax := Finset.le_sup (f := List.length) hfs_mem
      have hfl : factors.length ≤ fs.length := by
        dsimp only [fs, fs_fac]
        split_ifs <;> simp
      exact hfl.trans hsup
    let P : Fin N →₀ ℕ := ((factors.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
    have hsol_ne : basisSolution Y B cor b deg a (β, P) ((0 : ℤ) - z).toNat ≠ 0 := by
      intro h0
      apply hne
      rw [basisSolution_def] at h0
      change _ • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) β P ((0 : ℤ) - z).toNat = 0
      rw [h0, smul_zero]
    have hmem := basisSolution_mem Y B cor hIn b deg hb a β P ((0 : ℤ) - z).toNat
    have hex_n : ∃ n : ℕ, (basisSolution Y B cor b deg a (β, P) ((0 : ℤ) - z).toNat) n ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsol_ne
      ext n
      exact hall n
    obtain ⟨n, hn⟩ := hex_n
    have hnw : (n : ℤ) =
        (deg a : ℤ) + 2 * (((0 : ℤ) - z).toNat : ℤ) -
          2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
            (TopologicalSpace.dim Y.over.left) β -
          P.sum fun i c => (c : ℤ) * (2 - (deg i : ℤ)) :=
      (mem_integerDegreePart.mp hmem) n hn
    have hn_le : n ≤ 2 * TopologicalSpace.dim Y.over.left := by
      by_contra hgt
      exact hn (ordinaryCohomologyRing_component_eq_zero_of_gt Y B cor hIn _ n (by omega))
    have hP_bound : ∀ ls : List (Fin N),
        |((ls : Multiset (Fin N)).toFinsupp).sum (fun i c => (c : ℤ) * (2 - (deg i : ℤ)))| ≤
          (ls.length : ℤ) * (2 + (M_deg : ℤ)) := by
      intro ls
      induction ls with
      | nil => simp
      | cons i is ih =>
          have hcons : ((i :: is : List (Fin N)) : Multiset (Fin N)).toFinsupp =
              Finsupp.single i 1 + (is : Multiset (Fin N)).toFinsupp := by
            have hm1 : ((i :: is : List (Fin N)) : Multiset (Fin N)) =
                {i} + (is : Multiset (Fin N)) := by
              rw [Multiset.singleton_add]
              rfl
            rw [hm1, map_add, Multiset.toFinsupp_singleton]
          rw [hcons, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
            Finsupp.sum_single_index (by simp), List.length_cons, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul]
          have hdeg_le : (deg i : ℤ) ≤ (M_deg : ℤ) := by
            exact_mod_cast Finset.le_sup (f := deg) (Finset.mem_univ i)
          have habs : |2 - (deg i : ℤ)| ≤ 2 + (M_deg : ℤ) := by
            rw [abs_le]
            omega
          calc |2 - (deg i : ℤ) +
                  ((is : Multiset (Fin N)).toFinsupp).sum (fun i c => (c : ℤ) * (2 - (deg i : ℤ)))|
              ≤ |2 - (deg i : ℤ)| +
                  |((is : Multiset (Fin N)).toFinsupp).sum (fun i c => (c : ℤ) * (2 - (deg i : ℤ)))| :=
                abs_add_le _ _
            _ ≤ (2 + (M_deg : ℤ)) + (is.length : ℤ) * (2 + (M_deg : ℤ)) := by linarith
            _ = (is.length : ℤ) * (2 + (M_deg : ℤ)) + 1 * (2 + (M_deg : ℤ)) := by ring
    have hP_le : |P.sum fun i c => (c : ℤ) * (2 - (deg i : ℤ))| ≤
        (Lmax : ℤ) * (2 + (M_deg : ℤ)) := by
      have h1 := hP_bound (factors.map Prod.fst)
      rw [List.length_map] at h1
      have hlenZ : (factors.length : ℤ) ≤ (Lmax : ℤ) := by exact_mod_cast hlen_le
      have hpos : (0 : ℤ) ≤ 2 + (M_deg : ℤ) := by omega
      exact h1.trans (mul_le_mul_of_nonneg_right hlenZ hpos)
    have hda : (deg a : ℤ) ≤ (M_deg : ℤ) := by
      exact_mod_cast Finset.le_sup (f := deg) (Finset.mem_univ a)
    have hzero_sub : ((0 : ℤ) - z).toNat = (-z).toNat := by simp
    rw [hzero_sub] at hnw
    have hP_abs := abs_le.mp hP_le
    refine ⟨hpush_mem, ?_⟩
    rw [abs_le]
    constructor <;> omega
  · refine ⟨∅, 0, Set.finite_empty, ?_⟩
    intro k₀ β k a vIndex factors hne
    exfalso
    rcases vIndex with ⟨l₀, m₀⟩
    rw [ordinaryFourierSolutionRawTerm_def] at hne
    dsimp only at hne
    have hguard : ¬ (exponent β + (((l₀, m₀) :: factors.map Prod.snd).map Prod.fst).sum ≠ (d, k₀) ∨
        (((l₀, m₀) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
        ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (bulkDegree j) ∧ 1 < m j)) := by
      intro hg
      exact hne (ite_eq_left hg)
    rw [ite_eq_right hguard] at hne
    push Not at hguard
    obtain ⟨hexp, -, -, -, -⟩ := hguard
    have hv_ne : ((if l₀ = 0 ∧ m₀ = 0 then Polynomial.C a_in else 0).coeff k) ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    have hl₀ : l₀ = 0 ∧ m₀ = 0 := by
      by_contra hnot
      rw [ite_eq_right hnot, Polynomial.coeff_zero] at hv_ne
      exact hv_ne rfl
    obtain ⟨rfl, rfl⟩ := hl₀
    have hfac_D : ∀ x ∈ factors, x.2.1.1 ∈ D := by
      intro x hx
      by_contra hnot
      apply hne
      have hprod0 : (factors.map fun y => b.repr (τ y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [hτD x.2.1.1 x.2.1.2 x.2.2 hnot]⟩)
      simp [hprod0]
    have hsum_fst : ∀ fs : List (Fin N × ((Λ × ℤ) × (K →₀ ℕ))),
        (((fs.map Prod.snd).map Prod.fst).sum).1 = (fs.map fun x => x.2.1.1).sum := by
      intro fs
      induction fs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Prod.fst_add, ih]
    have hd_sum : (exponent β).1 + (factors.map fun x => x.2.1.1).sum = d := by
      have h1 := congrArg Prod.fst hexp
      simp only [List.map_cons, List.sum_cons, Prod.fst_add, zero_add] at h1
      rwa [hsum_fst] at h1
    apply hd
    rw [← hd_sum]
    refine D.add_mem (hexp_mem β) (D.list_sum_mem fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hfac_D x hx

/-- For the smooth-center blowup `Xt = Bl_Z(X)` (`r ≥ 2`), with a primary parameter `τ` supported
on effective classes of `X` and vanishing at `(0, k, 0)` and a constant-polynomial input at
`(0, 0)`, fixing `(d, m, z)` leaves only finitely many effective curve classes `β` on `Xt` that
can contribute a nonzero raw summand for any `k₀ : ℤ`. -/
theorem blowup_rawTerm_curveClass_finite
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    {K : Type} [LinearOrder K] (bulkDegree : K → ℤ) (s : ℤ) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let H := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let NX := oneCycleGroup X.scheme ⧸
      (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ (character : effectiveNumericalCurveClasses Xt.structureMap → ℂ)
      (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List H → Module.Dual ℂ H)
      (_hIn : OrdinaryFundamentalSolutionInputs Xt B cor)
      {N : ℕ} (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ)
      (_hb : ∀ a, ∃ c, b a = DirectSum.of _ (deg a) c)
      (τ : (NX × ℤ) → (K →₀ ℕ) → H)
      (_hτD : ∀ (d : NX) (k : ℤ) (m : K →₀ ℕ),
        d ∉ effectiveNumericalCurveClasses X.structureMap → τ (d, k) m = 0)
      (_hτ0 : ∀ k : ℤ, τ (0, k) 0 = 0)
      (a_in : H) (d : NX) (m : K →₀ ℕ) (z : ℤ),
      {β : effectiveNumericalCurveClasses Xt.structureMap |
        ∃ (k₀ : ℤ) (k : ℕ) (a : Fin N)
          (vIndex : (NX × ℤ) × (K →₀ ℕ))
          (factors : List (Fin N × ((NX × ℤ) × (K →₀ ℕ)))),
          ordinaryFourierSolutionRawTerm bulkDegree
            (fun β => ((ex.2.1 β).1, s * (ex.2.1 β).2 2))
            character b deg B cor τ
            (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C a_in else 0)
            (d, k₀) m z (β, k, a, vIndex, factors) ≠ 0}.Finite := by
  intro Xt H NX ex character B cor hIn N b deg hb τ hτD hτ0 a_in d m z
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have : IsProjective X.over.hom := X.projective
  have : IsProper X.over.hom := inferInstance
  have : IsProper X.structureMap := inferInstanceAs (IsProper X.over.hom)
  have : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  have : IsProjective Xt.over.hom := Xt.projective
  have : IsProper Xt.over.hom := inferInstance
  have : IsProper (Xt.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Xt.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left)
      (Xt.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom)
  have hE := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  let DX := effectiveNumericalCurveClasses X.structureMap
  let eD : DX →+ ℝ := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
  obtain ⟨S_push, C_c1, hS_push, hbound⟩ :=
    ordinaryFourierSolutionRawTerm_push_and_c1_finite Xt DX eD hE.1 hE.2 bulkDegree
      (fun β => ((ex.2.1 β).1, s * (ex.2.1 β).2 2))
      (fun β => masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr codimension g β)
      character B cor hIn b deg hb τ hτD hτ0 a_in d m z
  have hwt := exponentWeightBlowup X I r hr codimension g
  have hlam := (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).1
  have hfacts := (blowupExponentFacts X I r hr codimension g).2.2.1
  let M_w : ℤ := (hS_push.toFinset.sup fun x => (lat.1.2.2.2 (x, 0)).natAbs : ℕ)
  let B_exc : ℤ := M_w + 2 * C_c1
  let S_img : Set (_ × (Fin 3 → ℤ)) :=
    (fun p : _ × ℤ => (p.1, ![0, -p.2, p.2])) '' (S_push ×ˢ Set.Icc (-B_exc) B_exc)
  have hS_img : S_img.Finite := (hS_push.prod (Set.finite_Icc (-B_exc) B_exc)).image _
  refine (hS_img.biUnion fun x _ => hfacts x).subset ?_
  rintro β ⟨k₀, k, a, vIndex, factors, hne⟩
  obtain ⟨hpush, hc1⟩ := hbound k₀ β k a vIndex factors (by convert hne; rfl)
  have : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  have : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  have hex_eq : ex.2.1 β = ((ex.2.1 β).1, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) := by
    have hba := masterFourierNovikovExponents_blowup_apply X I r hr codimension g β
    dsimp only at hba
    have h1 := congrArg Prod.fst hba
    have h2 : (ex.2.1 β).2 2 =
        degreeOnNumericalQuotient (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
          g.ordinaryCartier.toInvertibleSheaf.dual β.val := by
      have := congrFun (congrArg Prod.snd hba) 2
      simpa using this
    rw [h1, h2]
    exact hba
  have hex_split : ex.2.1 β =
      ((ex.2.1 β).1, (0 : Fin 3 → ℤ)) + (0, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) := by
    conv_lhs => rw [hex_eq]
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hwt_rel :
      2 * numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
          (TopologicalSpace.dim Xt.over.left) β =
        lat.1.2.2.2 ((ex.2.1 β).1, 0) - 2 * ((r : ℤ) - 1) * (ex.2.1 β).2 2 := by
    have h0 : lat.1.2.2.2 (ex.2.1 β) =
        2 * numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
          (TopologicalSpace.dim Xt.over.left) β := hwt β
    have h1 : lat.1.2.2.2 (ex.2.1 β) =
        lat.1.2.2.2 ((ex.2.1 β).1, 0) +
          lat.1.2.2.2 (0, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) := by
      conv_lhs => rw [hex_split]
      exact map_add lat.1.2.2.2 _ _
    have h2 : lat.1.2.2.2 (0, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) =
        -2 * ((r : ℤ) - 1) * (ex.2.1 β).2 2 := by
      have hv0 : (![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2] : Fin 3 → ℤ) 0 = 0 := rfl
      have hv1 : (![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2] : Fin 3 → ℤ) 1 = -((ex.2.1 β).2 2) := rfl
      have hv2 : (![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2] : Fin 3 → ℤ) 2 = (ex.2.1 β).2 2 := rfl
      have hl := hlam (0, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) rfl
      change lat.1.2.2.2 (0, ![0, -((ex.2.1 β).2 2), (ex.2.1 β).2 2]) = _ at hl
      rw [hl]
      dsimp only
      rw [hv0, hv1, hv2]
      ring
    linarith
  have hw_le : |lat.1.2.2.2 ((ex.2.1 β).1, 0)| ≤ M_w := by
    have hmem : (ex.2.1 β).1 ∈ hS_push.toFinset := (Set.Finite.mem_toFinset _).mpr hpush
    have hsup : (lat.1.2.2.2 ((ex.2.1 β).1, 0)).natAbs ≤
        hS_push.toFinset.sup fun x => (lat.1.2.2.2 (x, 0)).natAbs :=
      Finset.le_sup (f := fun x => (lat.1.2.2.2 (x, 0)).natAbs) hmem
    have hsupZ : ((lat.1.2.2.2 ((ex.2.1 β).1, 0)).natAbs : ℤ) ≤
        ((hS_push.toFinset.sup fun x => (lat.1.2.2.2 (x, 0)).natAbs : ℕ) : ℤ) := by
      exact_mod_cast hsup
    simpa [Int.natCast_natAbs, M_w] using hsupZ
  have hexc_mem : (ex.2.1 β).2 2 ∈ Set.Icc (-B_exc) B_exc := by
    rw [Set.mem_Icc]
    have h1 := abs_le.mp hc1
    have h2 := abs_le.mp hw_le
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have hcoeff : (2 : ℤ) ≤ 2 * ((r : ℤ) - 1) := by linarith
    have hprod_le : |2 * ((r : ℤ) - 1) * (ex.2.1 β).2 2| ≤ B_exc := by
      rw [abs_le]
      dsimp only [B_exc]
      constructor <;> linarith
    have hexc_abs : |(ex.2.1 β).2 2| ≤ B_exc := by
      have hmul : 2 * |(ex.2.1 β).2 2| ≤ |2 * ((r : ℤ) - 1) * (ex.2.1 β).2 2| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * ((r : ℤ) - 1))]
        nlinarith [abs_nonneg ((ex.2.1 β).2 2)]
      linarith [abs_nonneg ((ex.2.1 β).2 2)]
    exact abs_le.mp hexc_abs
  refine Set.mem_biUnion (x := ex.2.1 β) ?_ rfl
  exact ⟨((ex.2.1 β).1, (ex.2.1 β).2 2), ⟨hpush, hexc_mem⟩, hex_eq.symm⟩

end HodgeAtoms
