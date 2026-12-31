module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.def.iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.def.iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_constantInput
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_genericBulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_labels
import HodgeAtoms.Nodes.def.iritani.fourier_chamber_scalar_action.piece.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import TauCeti.Algebra.BigOperators.Finprod
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- At generic bulk and a fixed full exponent and label multiset, only the ordered list of single letters contributes to the first descendant coordinate. The resulting curve sum has finite support and gives that coordinate after the output parity sign. -/
theorem firstFiber_genericCoefficient
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (hδ : ∀ k, (δ k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (desc₀ : Matrix K K (𝒮(p,e,PowerSeries (LaurentSeries ℂ))))
    (h₀ : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character
      (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)) desc₀)

    (i j : K) (az : 𝒮(p,e,LaurentSeries ℂ))
    (haz : ∀ d m k, ((az.coeff d).coeff m).coeff k =
      (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hB : OrdinaryFundamentalSolutionInputs Y B cor)
    (q : D × (K →₀ ℕ)) (r : ℤ) :
    let o := Fintype.orderIsoFinOfCardEq K rfl
    let b' := b.reindex o.symm.toEquiv
    let odd (a : Fin (Fintype.card K)) := decide (δ (o a) % 2 = 1)
    let powers := ((q.2.toMultiset.sort.map o.symm : Multiset (Fin (Fintype.card K))).toFinsupp)
    let C (β : effectiveNumericalCurveClasses Y.structureMap) : ℂ :=
      if exponent β = (q.1.val, r) then
        character β * b.repr (genusZeroFundamentalSolution B b' odd cor
          (b j) (odd (o.symm j)) β powers 1) i
      else 0
    (Function.support C).Finite ∧
    (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * (∑ᶠ β, C β) =
      ((az.coeff q.1).coeff q.2).coeff r := by
  classical
  intro o b' odd powers C
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff] at h₀
  obtain ⟨δ', hb', heval⟩ := h₀
  have hδeq : δ = δ' := by
    funext a
    by_contra hn
    obtain ⟨x, hx⟩ := hb' a
    have hzero := gradedBasis_repr_of_ne b δ hb (δ' a) x a hn
    rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  subst δ'
  obtain ⟨B₀, cor₀, hB₀, ht⟩ := (ordinaryFourierSolutionValue_def_rawTerm ..).mp (heval j)
  obtain ⟨hBB, hcc⟩ := ordinaryFundamentalSolutionInputs_unique Y B B₀ cor cor₀ hB hB₀
  rw [← hBB, ← hcc] at ht

  let u (a : K) : 𝒮(p,e,LaurentSeries ℂ) :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)
  let bulk (l : Λ × ℤ) (n : K →₀ ℕ) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    if h : l.1 ∈ D then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a
    else 0
  let v (l : Λ × ℤ) (n : K →₀ ℕ) :
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0
  let out (l : Λ × ℤ) (n : K →₀ ℕ) (z : ℤ) :
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    if h : l.1 ∈ D then
      ∑ k, ((-1 : ℂ) ^ (TauCeti.oddDegree p n * δ k) *
        (if z ≤ 0 then
          (PowerSeries.coeff (-z).toNat (((desc₀ k j).coeff ⟨l.1, h⟩).coeff n)).coeff l.2
        else 0)) • b k
    else 0
  let term := ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor bulk v
    (q.1.val, r) q.2 (-1)
  let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp b.repr.toLinearMap

  have hbo : ∀ a, ∃ x, b' a = DirectSum.of _ ((δ ∘ o) a) x := by
    intro a
    dsimp only [b']
    rw [Module.Basis.reindex_apply]
    exact hb (o a)

  obtain ⟨hfinT, hval⟩ := ht (Fintype.card K) b' (δ ∘ o) hbo (q.1.val, r) q.2 (-1)
  change out (q.1.val, r) q.2 (-1) = ∑ᶠ t, term t at hval

  have hbulk (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card K)) :
      b'.repr (bulk l n) a = if l = 0 ∧ n = Finsupp.single (o a) 1 then (1 : ℂ) else 0 := by
    dsimp only [b', bulk, u]
    simpa only using (firstFiber_genericBulk (M := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      b D e p o a l n)

  have hconst (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card K)) (k : ℕ) :
      b'.repr ((v l n).coeff k) a =
        if l = 0 ∧ n = 0 ∧ k = 0 ∧ o a = j then (1 : ℂ) else 0 := by
    dsimp only [b', v]
    simpa only using firstFiber_constantInput Y b o j a l n k

  have hsum_single : ∀ (l : List (Fin (Fintype.card K))),
      (l.map (fun a => Finsupp.single (o a) (1 : ℕ))).sum =
        ((l.map o : Multiset K)).toFinsupp := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        have hcons : ((((o a) :: l.map o) : List K) : Multiset K) =
            ({o a} : Multiset K) + ((l.map o : List K) : Multiset K) := by
          rw [← Multiset.cons_coe]
          exact (Multiset.singleton_add (o a) ((l.map o : List K) : Multiset K)).symm
        change Finsupp.single (o a) (1 : ℕ) + ((l.map o : Multiset K)).toFinsupp =
          (((((o a) :: l.map o) : List K) : Multiset K)).toFinsupp
        rw [hcons, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

  have hsum_zero_L : ∀ (l : List (Λ × ℤ)), (∀ y ∈ l, y = 0) → l.sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y ys ih =>
        rw [List.sum_cons, hl y List.mem_cons_self, zero_add]
        exact ih (fun z hz => hl z (List.mem_cons_of_mem y hz))

  let sortLabels : List (Fin (Fintype.card K)) :=
    q.2.toMultiset.sort.map o.symm
  let factor (x : Fin (Fintype.card K)) :
      Fin (Fintype.card K) × ((Λ × ℤ) × (K →₀ ℕ)) :=
    (x, ((0 : Λ × ℤ), Finsupp.single (o x) (1 : ℕ)))
  let canonFactors := sortLabels.map factor
  let φ (β : effectiveNumericalCurveClasses Y.structureMap) :
      effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card K) ×
        ((Λ × ℤ) × (K →₀ ℕ)) ×
        List (Fin (Fintype.card K) × ((Λ × ℤ) × (K →₀ ℕ))) :=
    (β, 0, o.symm j, ((0 : Λ × ℤ), (0 : K →₀ ℕ)), canonFactors)

  have hpow_apply : ∀ k : K, powers (o.symm k) = q.2 k := by
    intro k
    dsimp only [powers]
    rw [Multiset.toFinsupp_apply]
    let srt : Multiset K :=
      ((q.2.toMultiset.sort (r := fun a b : K => a ≤ b) : List K) : Multiset K)
    change Multiset.count (o.symm k) (srt.map o.symm) = q.2 k
    have hc : Multiset.count (o.symm k) (srt.map o.symm) = Multiset.count k srt :=
      Multiset.count_map_eq_count' o.symm srt o.symm.injective k
    rw [hc]
    change Multiset.count k
      ((q.2.toMultiset.sort (r := fun a b : K => a ≤ b) : List K) : Multiset K) = q.2 k
    rw [Multiset.sort_eq]
    rw [← Multiset.toFinsupp_apply, Finsupp.toMultiset_toFinsupp]

  have hsort_map : sortLabels.map o = q.2.toMultiset.sort := by
    dsimp only [sortLabels]
    rw [List.map_map]
    have hcomp : o ∘ o.symm = id := by funext x; exact o.apply_symm_apply x
    rw [hcomp, List.map_id]

  have hsort_toFinsupp : ((sortLabels.map o : Multiset K)).toFinsupp = q.2 := by
    rw [hsort_map]
    rw [Multiset.sort_eq]
    exact Finsupp.toMultiset_toFinsupp q.2

  have hcanon : ∀ t, term t ≠ 0 → t = φ t.1 := by
    intro t ht0
    rcases t with ⟨β, k, a, ⟨vL, vM⟩, factors⟩
    change (β, k, a, (vL, vM), factors) = φ β
    dsimp only [term] at ht0
    rw [ordinaryFourierSolutionRawTerm_def] at ht0
    dsimp only at ht0
    split_ifs at ht0 with hguard
    · exact absurd rfl ht0
    · have hcon := hguard
      push Not at hcon
      obtain ⟨hexp_guard, hsum_guard, hk_guard, hpair, hodd_guard⟩ := hcon
      let labels := factors.map Prod.fst
      have hcoeff :
          ((b'.repr ((v vL vM).coeff k)) a) *
            (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 := by
        intro h0
        apply ht0
        simp [h0]
      have hf1 : (b'.repr ((v vL vM).coeff k)) a ≠ 0 := left_ne_zero_of_mul hcoeff
      have hprod : (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 :=
        right_ne_zero_of_mul hcoeff
      have hvcond : vL = 0 ∧ vM = 0 ∧ k = 0 ∧ o a = j := by
        by_contra hnot
        apply hf1
        rw [hconst vL vM a k]
        rw [ite_eq_right hnot]
      obtain ⟨hvL, hvM, hk, hoa⟩ := hvcond
      have hfac : ∀ x ∈ factors, b'.repr (bulk x.2.1 x.2.2) x.1 ≠ 0 := by
        intro x hx hzero
        apply hprod
        exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [hzero]⟩)
      have hfac_cond : ∀ x ∈ factors,
          x.2.1 = 0 ∧ x.2.2 = Finsupp.single (o x.1) (1 : ℕ) := by
        intro x hx
        have hne := hfac x hx
        have hb_eq := hbulk x.2.1 x.2.2 x.1
        by_contra hnot
        apply hne
        rw [hb_eq, ite_eq_right hnot]
      have htail_fst : ((factors.map Prod.snd).map Prod.fst) =
          factors.map (fun x => x.2.1) := by
        rw [List.map_map]; rfl
      have hblocks_fst : ((((vL, vM) :: factors.map Prod.snd).map Prod.fst).sum) = 0 := by
        rw [List.map_cons, List.sum_cons, htail_fst, hvL, zero_add]
        apply hsum_zero_L
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (hfac_cond x hx).1
      have hexpβ : exponent β = (q.1.val, r) := by
        have h := hexp_guard
        rw [hblocks_fst, add_zero] at h
        exact h
      have hlabels_map : labels = sortLabels := by
        have htail_snd : ((factors.map Prod.snd).map Prod.snd) =
            factors.map (fun x => x.2.2) := by
          rw [List.map_map]; rfl
        have hfmap : factors.map (fun x => x.2.2) =
            labels.map (fun a => Finsupp.single (o a) (1 : ℕ)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro x hx
          exact (hfac_cond x hx).2
        have hsum_labels : (labels.map (fun a => Finsupp.single (o a) (1 : ℕ))).sum = q.2 := by
          have h := hsum_guard
          rw [List.map_cons, List.sum_cons, htail_snd, hvM, zero_add, hfmap] at h
          exact h
        have hfin_lab : ((labels.map o : Multiset K)).toFinsupp = q.2 := by
          rw [← hsum_single labels, hsum_labels]
        have hpair_map : (labels.map o = q.2.toMultiset.sort) :=
          (firstFiber_labels o labels q.2).mp ⟨hpair, hfin_lab⟩
        have h := congrArg (List.map o.symm) hpair_map
        have hleft : (labels.map o).map o.symm = labels := by
          rw [List.map_map]
          have hcomp : o.symm ∘ o = id := by funext x; exact o.symm_apply_apply x
          rw [hcomp, List.map_id]
        rw [hleft] at h
        simpa only [sortLabels] using h
      have hfac_eq : factors = canonFactors := by
        have hself : factors = factors.map (fun x => factor x.1) := by
          calc factors = factors.map id := (List.map_id factors).symm
            _ = factors.map (fun x => factor x.1) := by
              apply List.map_congr_left
              intro x hx
              rcases x with ⟨a0, l0, m0⟩
              obtain ⟨h1, h2⟩ := hfac_cond (a0, (l0, m0)) hx
              have h1' : l0 = 0 := by simpa using h1
              have h2' : m0 = Finsupp.single (o a0) 1 := by simpa using h2
              change (a0, (l0, m0)) = factor a0
              dsimp only [factor]
              rw [h1', h2']
        have hmap : factors.map (fun x => factor x.1) =
            (factors.map Prod.fst).map factor := by
          rw [List.map_map]; rfl
        calc factors = factors.map (fun x => factor x.1) := hself
          _ = (factors.map Prod.fst).map factor := hmap
          _ = sortLabels.map factor := by rw [show factors.map Prod.fst = labels from rfl, hlabels_map]
          _ = canonFactors := rfl
      have ha : a = o.symm j := by
        calc a = o.symm (o a) := (o.symm_apply_apply a).symm
          _ = o.symm j := by rw [hoa]
      have ht_eq : (β, k, a, (vL, vM), factors) = φ β := by
        dsimp only [φ]
        rw [hk, ha, hvL, hvM, hfac_eq]
      exact ht_eq

  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 := congrArg Prod.fst hab
    simpa only [φ] using h1

  have hblocks_fst_canon :
      (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.fst).sum) = 0 := by
    rw [List.map_cons, List.sum_cons]
    change (0 : Λ × ℤ) + (((canonFactors.map Prod.snd).map Prod.fst).sum) = 0
    rw [zero_add]
    have htail : ((canonFactors.map Prod.snd).map Prod.fst) =
        canonFactors.map (fun x => x.2.1) := by
      rw [List.map_map]; rfl
    rw [htail]
    apply hsum_zero_L
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rfl

  have hpositions_map : canonFactors.map Prod.snd =
      sortLabels.map (fun a => ((0 : Λ × ℤ), Finsupp.single (o a) (1 : ℕ))) := by
    dsimp only [canonFactors]
    rw [List.map_map]
    rfl

  have hsingle_sort : ∀ x : K, (Finsupp.single x (1 : ℕ)).toMultiset.sort = [x] := by
    intro x
    rw [← Multiset.toFinsupp_singleton (a := x), Multiset.toFinsupp_toMultiset]
    simp

  have hflat : ∀ (l : List (Fin (Fintype.card K))),
      ((l.map (fun a => ((0 : Λ × ℤ), Finsupp.single (o a) (1 : ℕ)))).flatMap
        fun x => x.2.toMultiset.sort) = l.map o := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.map_cons, List.flatMap_cons, ih, hsingle_sort, List.singleton_append]
        rw [List.map_cons]

  have hcanon_blocks_snd :
      (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.snd).sum) = q.2 := by
    rw [List.map_cons, List.sum_cons, zero_add]
    have htail : ((canonFactors.map Prod.snd).map Prod.snd) =
        sortLabels.map (fun a => Finsupp.single (o a) (1 : ℕ)) := by
      rw [hpositions_map]
      rw [List.map_map]
      rfl
    rw [htail, hsum_single, hsort_toFinsupp]

  have hcanon_word :
      (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).flatMap
        fun x => x.2.toMultiset.sort)) = q.2.toMultiset.sort := by
    rw [List.flatMap_cons]
    have hzero : ((0 : K →₀ ℕ).toMultiset.sort) = [] := by simp
    rw [hzero, List.nil_append, hpositions_map, hflat, hsort_map]

  have hcanon_sign :
      bulkKoszulSign degree
        (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).flatMap
          fun x => x.2.toMultiset.sort).get) = 1 := by
    apply bulkKoszulSign_sorted_aux degree q.2 _
    rw [hcanon_word]
    simp

  have hcanon_labels : canonFactors.map Prod.fst = sortLabels := by
    dsimp only [canonFactors]
    rw [List.map_map]
    rw [show (Prod.fst ∘ factor) = id from by funext x; rfl, List.map_id]

  have hcanon_pair : (canonFactors.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [hcanon_labels]
    exact (Multiset.pairwise_sort q.2.toMultiset (r := (· ≤ ·))).map o.symm
      (fun a b hab => o.symm.monotone hab)

  have hcanon_coeff1 :
      b'.repr ((v (0 : Λ × ℤ) (0 : K →₀ ℕ)).coeff 0) (o.symm j) = 1 := by
    rw [hconst (0 : Λ × ℤ) (0 : K →₀ ℕ) (o.symm j) 0]
    simp

  have hcanon_prodfactors :
      (canonFactors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod = 1 := by
    have hmap : (canonFactors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1) =
        canonFactors.map (fun _ => (1 : ℂ)) := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      dsimp only [factor]
      rw [hbulk (0 : Λ × ℤ) (Finsupp.single (o a) (1 : ℕ)) a]
      simp
    rw [hmap]
    simp

  have hb'_a : b' (o.symm j) = b j := by
    dsimp only [b']
    rw [Module.Basis.reindex_apply]
    simp

  have htoNat : (((((0 : ℕ) : ℤ) - (-1)).toNat)) = 1 := by norm_num

  have hG_zero : ∀ β : effectiveNumericalCurveClasses Y.structureMap,
      (∃ j0 : K, Odd (degree j0) ∧ 1 < q.2 j0) →
      genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β powers 1 = 0 := by
    intro β hodd
    obtain ⟨j0, hjodd, hjgt⟩ := hodd
    let i0 := o.symm j0
    have hpow : powers i0 = q.2 j0 := hpow_apply j0
    have hgt : 1 < powers i0 := by rwa [hpow]
    have hmem : i0 ∈ powers.support := by
      rw [Finsupp.mem_support_iff]
      omega
    have hodd_i : odd i0 = true := by
      dsimp only [odd]
      have hoi : o i0 = j0 := o.apply_symm_apply j0
      have hmod : δ (o i0) % 2 = 1 := by
        have hz : (δ (o i0) : ZMod 2) = 1 := by
          rw [hδ (o i0), ← hp (o i0), hoi]
          exact (ZMod.intCast_eq_one_iff_odd).mpr hjodd
        exact Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp hz)
      simp [hmod]
    have hrep : ∃ i1 ∈ powers.support, odd i1 = true ∧ 1 < powers i1 :=
      ⟨i0, hmem, hodd_i, hgt⟩
    have hdesc := descendantBulkCoefficient_of_repeated odd powers
      (fun word => cor β 0 ((b j) :: word.map b')) hrep
    rw [show (1 : ℕ) = 0 + 1 from rfl, genusZeroFundamentalSolution_succ]
    simp [hdesc]

  have hterm_phi : ∀ β : effectiveNumericalCurveClasses Y.structureMap,
      coord (term (φ β)) = C β := by
    intro β
    by_cases hodd0 : ∃ j0 : K, Odd (degree j0) ∧ 1 < q.2 j0
    · have hG0 := hG_zero β hodd0
      have hterm0 : term (φ β) = 0 := by
        dsimp only [term]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only [φ]
        rw [ite_eq_left (by simp [hodd0])]
      rw [hterm0]
      simp [coord, C, hG0]
    · have hlt : ¬ (((0 : ℕ) : ℤ) < -1) := by norm_num
      by_cases hexp : exponent β = (q.1.val, r)
      · have hguard_false : ¬ (
            exponent β +
              (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.fst).sum) ≠
                (q.1.val, r) ∨
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.snd).sum) ≠
                q.2 ∨
            ((0 : ℕ) : ℤ) < -1 ∨
            ¬ (canonFactors.map Prod.fst).Pairwise (· ≤ ·) ∨
            (∃ j0 : K, Odd (degree j0) ∧ 1 < q.2 j0)) := by
          rintro (h1 | h2 | h3 | h4 | h5)
          · exact h1 (by rw [hblocks_fst_canon, add_zero, hexp])
          · exact h2 hcanon_blocks_snd
          · exact hlt h3
          · exact h4 hcanon_pair
          · exact hodd0 h5
        have hmain : term (φ β) =
            character β • genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j))
              β powers 1 := by
          dsimp only [term]
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only [φ]
          rw [ite_eq_right hguard_false]
          rw [hcanon_sign, hcanon_coeff1, hcanon_prodfactors, hb'_a, htoNat]
          have hpow_eq : (((canonFactors.map Prod.fst : List (Fin (Fintype.card K))) :
              Multiset (Fin (Fintype.card K)))).toFinsupp = powers := by
            rw [hcanon_labels]
          rw [hpow_eq]
          simp only [Int.cast_one, one_mul, mul_one, odd, Function.comp_def]
        rw [hmain]
        simp [coord, C, hexp]
      · have hguard_true :
            exponent β +
              (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.fst).sum) ≠
                (q.1.val, r) ∨
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: canonFactors.map Prod.snd).map Prod.snd).sum) ≠
                q.2 ∨
            ((0 : ℕ) : ℤ) < -1 ∨
            ¬ (canonFactors.map Prod.fst).Pairwise (· ≤ ·) ∨
            (∃ j0 : K, Odd (degree j0) ∧ 1 < q.2 j0) := by
          rw [hblocks_fst_canon, add_zero]
          exact Or.inl hexp
        have hterm0 : term (φ β) = 0 := by
          dsimp only [term]
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only [φ]
          rw [ite_eq_left hguard_true]
        rw [hterm0]
        simp [coord, C, hexp]

  have hfinφ : Function.HasFiniteSupport (fun β => term (φ β)) := by
    have hpre : (φ ⁻¹' Function.support term).Finite :=
      hfinT.preimage (fun x _ y _ h => hφinj h)
    have hsub : Function.support (fun β => term (φ β)) ⊆ φ ⁻¹' Function.support term := by
      intro β hβ
      exact hβ
    exact hpre.subset hsub

  have hCfin : (Function.support C).Finite := by
    have hsub : Function.support C ⊆ φ ⁻¹' Function.support term := by
      intro β hβ
      rw [Function.mem_support] at hβ
      rw [Set.mem_preimage, Function.mem_support]
      intro hzero
      apply hβ
      rw [← hterm_phi β, hzero]
      simp
    exact (hfinT.preimage (fun x _ y _ h => hφinj h)).subset hsub

  have hfiber : ∑ᶠ t, term t =
      ∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap, term (φ β) := by
    rw [← TauCeti.finsum_fiberwise
      (Prod.fst : (effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card K) ×
        ((Λ × ℤ) × (K →₀ ℕ)) ×
        List (Fin (Fintype.card K) × ((Λ × ℤ) × (K →₀ ℕ)))) → effectiveNumericalCurveClasses Y.structureMap)
      term hfinT]
    apply finsum_congr
    intro β
    exact finsum_eq_single
      (fun a : {t // Prod.fst t = β} => term a.val)
      ⟨φ β, rfl⟩ (by
        intro a ha
        by_contra hne
        apply ha
        apply Subtype.ext
        rw [hcanon a.val hne]
        rw [show a.val.1 = β from a.property])

  have hraw_coord : coord (∑ᶠ t, term t) = ∑ᶠ β, C β := by
    rw [hfiber, map_finsum coord hfinφ]
    apply finsum_congr
    intro β
    exact hterm_phi β

  let s : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i)
  let azcoeff : ℂ := ((az.coeff q.1).coeff q.2).coeff r
  have hout_coord : coord (out (q.1.val, r) q.2 (-1)) = s * azcoeff := by
    dsimp only [out]
    rw [dite_eq_left q.1.property]
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [map_smul]
      have hib : coord (b i) = 1 := by
        change b.repr (b i) i = 1
        simp
      rw [hib, smul_eq_mul, mul_one]
      simp only [show (-1 : ℤ) ≤ 0 from by norm_num, ite_true,
        show (-(-1 : ℤ)).toNat = 1 from by norm_num]
      change (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) *
          (PowerSeries.coeff 1 (((desc₀ i j).coeff q.1).coeff q.2)).coeff r = s * azcoeff
      rw [← haz q.1 q.2 r]
    · intro a _ ha
      rw [map_smul]
      have hia : coord (b a) = 0 := by
        change b.repr (b a) i = 0
        simp [Ne.symm ha]
      rw [hia, smul_zero]
    · simp

  have hsum_eq : ∑ᶠ β, C β = s * azcoeff := by
    calc ∑ᶠ β, C β = coord (∑ᶠ t, term t) := hraw_coord.symm
      _ = coord (out (q.1.val, r) q.2 (-1)) := by rw [← hval]
      _ = s * azcoeff := hout_coord

  have hs2 : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add]
    have h2 : TauCeti.oddDegree p q.2 * δ i + TauCeti.oddDegree p q.2 * δ i =
        2 * (TauCeti.oddDegree p q.2 * δ i) := by omega
    rw [h2, pow_mul]
    simp

  have hfinal : s * (∑ᶠ β, C β) = azcoeff := by
    rw [hsum_eq, ← mul_assoc, hs2, one_mul]

  exact ⟨hCfin, hfinal⟩

end HodgeAtoms
