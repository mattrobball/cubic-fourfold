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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.monomial_product_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_constantInput
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_parity
import TauCeti.Algebra.BigOperators.Finprod
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- At a single curve, the ordered raw terms in a fixed first descendant fibre give the curve scalar times the signed factor list sum with the two coordinate signs. No summation over curves or identification of the product coefficient is included. -/
theorem firstFiber_rawLists
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (hδ : ∀ k, (δ k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : K → 𝒮(p,e,LaurentSeries ℂ))
    (hu0 : ∀ a, ((u a).coeff 0).coeff 0 = 0)
    (hupar : ∀ a d m, ((u a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (i j : K)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hB : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : D) (m : K →₀ ℕ) (k : ℤ) (q : D × (K →₀ ℕ)) (r : ℤ)
    (β : effectiveNumericalCurveClasses Y.structureMap) :
    let o := Fintype.orderIsoFinOfCardEq K rfl
    let bulk (l : Λ × ℤ) (n : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a else 0
    let term := ordinaryFourierSolutionRawTerm degree exponent character
      (b.reindex o.symm.toEquiv) (δ ∘ o) B cor bulk
      (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0) (d.val, k) m (-1)
    let S := (Λ × ℤ) × (K →₀ ℕ)
    let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card K) ×
      S × List (Fin (Fintype.card K) × S)
    let key (t : T) : D × (K →₀ ℕ) :=
      (⟨(exponent t.1).1, hexpD t.1⟩, ((t.2.2.2.2.map fun x => o x.1) : Multiset K).toFinsupp)
    let b' := b.reindex o.symm.toEquiv
    let odd (a : Fin (Fintype.card K)) := decide (δ (o a) % 2 = 1)
    let powers := ((q.2.toMultiset.sort.map o.symm : Multiset (Fin (Fintype.card K))).toFinsupp)
    let C (β : effectiveNumericalCurveClasses Y.structureMap) : ℂ :=
      if exponent β = (q.1.val, r) then
        character β * b.repr (genusZeroFundamentalSolution B b' odd cor
          (b j) (odd (o.symm j)) β powers 1) i
      else 0
    let exp₂ (t : {t // key t = q}) := (exponent t.val.1).2
    let W (l : List (K × (↥D × (K →₀ ℕ) × ℤ))) : ℂ :=
      if TauCeti.OddSquarefree p m ∧
          l.map Prod.fst = q.2.toMultiset.sort ∧
          q.1 + (l.map fun x => x.2.1).sum = d ∧
          (l.map fun x => x.2.2.1).sum = m ∧
          (l.map fun x => x.2.2.2).sum = k - r ∧
          ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0
      then ((bulkKoszulSign degree (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
      else 0
    let curve (t : {t // exp₂ t = r}) := t.val.val.1
    (Function.support term).Finite →
      (b.repr (∑ᶠ t : {t // curve t = β}, term t.val.val.val)) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C β * (∑ᶠ l, W l)) := by
  intro o bulk term S T key b' odd powers C exp₂ W curve ht
  classical
  let v0 : S := ((0, 0), 0)
  let φ : K × (↥D × (K →₀ ℕ) × ℤ) → Fin (Fintype.card K) × S :=
    fun x => (o.symm x.1, ((x.2.1.val, x.2.2.2), x.2.2.1))
  let rawTuple : List (K × (↥D × (K →₀ ℕ) × ℤ)) → T :=
    fun l => (β, 0, o.symm j, v0, l.map φ)
  let P : List (K × (↥D × (K →₀ ℕ) × ℤ)) → Prop := fun l =>
    TauCeti.OddSquarefree p m ∧
      l.map Prod.fst = q.2.toMultiset.sort ∧
      q.1 + (l.map fun x => x.2.1).sum = d ∧
      (l.map fun x => x.2.2.1).sum = m ∧
      (l.map fun x => x.2.2.2).sum = k - r ∧
      ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0
  let A := {l : List (K × (↥D × (K →₀ ℕ) × ℤ)) // P l}
  let e : A → T := fun a => rawTuple a.val
  let Wβ := {t : {t : {t : T // key t = q} // exp₂ t = r} // curve t = β}
  let point : Wβ → T := fun t => t.val.val.val
  let g : T → ℂ := fun t =>
    if key t = q ∧ (exponent t.1).2 = r ∧ t.1 = β then b.repr (term t) i else 0
  have hbulk_repr : ∀ (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card K)),
      b'.repr (bulk l n) a =
        if h : l.1 ∈ D then
          (((u (o a)).coeff ⟨l.1, h⟩).coeff n).coeff l.2
        else 0 := by
    intro l n a
    have hoa : ((o.symm.toEquiv).symm a) = o a := by simp [OrderIso.toEquiv_symm]
    have hb' : b'.repr (bulk l n) a = b.repr (bulk l n) (o a) := by
      dsimp only [b']
      rw [Module.Basis.repr_reindex_apply, hoa]
    rw [hb']
    by_cases hl : l.1 ∈ D
    · have hbulk : bulk l n = ∑ k : K,
          ((((u k).coeff ⟨l.1, hl⟩).coeff n).coeff l.2) • b k := by
        dsimp only [bulk]
        rw [dif_pos hl]
      have hrepr_sum (f : K → ℂ) : b.repr (∑ k, f k • b k) (o a) = f (o a) := by
        rw [map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      rw [hbulk, dif_pos hl]
      exact hrepr_sum (fun k => (((u k).coeff ⟨l.1, hl⟩).coeff n).coeff l.2)
    · have hbulk : bulk l n = 0 := by
        dsimp only [bulk]
        rw [dif_neg hl]
      rw [hbulk, dif_neg hl]
      simp
  have hsumD_val : ∀ (L : List (K × (↥D × (K →₀ ℕ) × ℤ))),
      ((L.map fun x => x.2.1).sum : D).val = (L.map fun x => x.2.1.val).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [show ((x.2.1 + (List.map (fun x => x.2.1) xs).sum : D).val) =
          x.2.1.val + ((List.map (fun x => x.2.1) xs).sum : D).val from rfl, ih]
  have hsum_prod_list : ∀ (L : List (Λ × ℤ)),
      L.sum = ((L.map Prod.fst).sum, (L.map Prod.snd).sum) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rfl
  have hsum_pair : ∀ (L : List (K × (↥D × (K →₀ ℕ) × ℤ))),
      (L.map fun x => (x.2.1.val, x.2.2.2)).sum =
        (((L.map fun x => x.2.1).sum : D).val, (L.map fun x => x.2.2.2).sum) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rfl
  have hno_odd_over : ∀ {m' : K →₀ ℕ}, TauCeti.OddSquarefree p m' →
      ¬ (∃ j, Odd (degree j) ∧ 1 < m' j) := by
    intro m' hm'
    rintro ⟨j, hjodd, hjgt⟩
    have hpj : p j = 1 := by
      rw [← hp j]
      exact ZMod.intCast_eq_one_iff_odd.mpr hjodd
    have hle := (TauCeti.oddSquarefree_iff.mp hm') j hpj
    omega
  have hsq_of_no_odd_over : ∀ {m' : K →₀ ℕ},
      (¬ (∃ j, Odd (degree j) ∧ 1 < m' j)) → TauCeti.OddSquarefree p m' := by
    intro m' hno
    refine TauCeti.oddSquarefree_iff.mpr ?_
    intro j hpj
    by_contra hgt
    apply hno
    have hcast : (degree j : ZMod 2) = 1 := by rw [hp j]; exact hpj
    exact ⟨j, ZMod.intCast_eq_one_iff_odd.mp hcast, by omega⟩
  have hlabels_pair_of_hlabel : ∀ (l : List (K × (↥D × (K →₀ ℕ) × ℤ))),
      l.map Prod.fst = q.2.toMultiset.sort →
      (l.map fun x => o.symm x.1).Pairwise (· ≤ ·) := by
    intro l hl
    have hpairK : (l.map Prod.fst).Pairwise (· ≤ ·) := by
      rw [hl]
      exact Multiset.pairwise_sort q.2.toMultiset (· ≤ ·)
    have hmapped := hpairK.map o.symm (fun a b hab => (o.symm.le_iff_le).mpr hab)
    have heq : (l.map Prod.fst).map o.symm = l.map fun x => o.symm x.1 := by
      rw [List.map_map]
      rfl
    rwa [heq] at hmapped
  have hlabels_of_raw : ∀ (factors : List (Fin (Fintype.card K) × S)),
      (factors.map Prod.fst).Pairwise (· ≤ ·) →
      (((factors.map fun x => o x.1) : Multiset K).toFinsupp = q.2) →
      (factors.map fun x => o x.1 : List K) = q.2.toMultiset.sort := by
    intro factors hpair hfs
    have hlmap : (factors.map Prod.fst).map o = factors.map (fun x => o x.1) := by
      rw [List.map_map]
      rfl
    have hfs' : (((factors.map Prod.fst).map o : Multiset K).toFinsupp = q.2) := by
      have hcoe : (((factors.map Prod.fst).map o : List K) : Multiset K) =
          ((factors.map fun x => o x.1 : List K) : Multiset K) := by rw [hlmap]
      rw [hcoe]
      exact hfs
    have hres := (firstFiber_labels o (factors.map Prod.fst) q.2).mp ⟨hpair, hfs'⟩
    rwa [hlmap] at hres
  have hW_eq : W = fun l =>
      if P l then
        ((bulkKoszulSign degree (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
          (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
      else 0 := by
    funext l
    rfl
  have hpoint_inj : Function.Injective point := by
    intro a b h
    exact Subtype.ext (Subtype.ext (Subtype.ext h))
  have hL0 : b.repr (∑ᶠ t : Wβ, term (point t)) i =
      ∑ᶠ t : Wβ, b.repr (term (point t)) i := by
    let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
      (Finsupp.lapply i).comp b.repr.toLinearMap
    change coord (∑ᶠ t : Wβ, term (point t)) = ∑ᶠ t : Wβ, coord (term (point t))
    exact map_finsum coord (ht.preimage hpoint_inj.injOn)
  have hg_point : ∀ a : Wβ, g (point a) = b.repr (term (point a)) i := by
    intro a
    have hk : key (point a) = q := a.val.val.property
    have he : (exponent (point a).1).2 = r := a.val.property
    have hc : (point a).1 = β := a.property
    dsimp only [g]
    rw [if_pos ⟨hk, he, hc⟩]
  have hrange_point : ∀ t : T, g t ≠ 0 → ∃ a : Wβ, point a = t := by
    intro t htne
    by_cases hcond : key t = q ∧ (exponent t.1).2 = r ∧ t.1 = β
    · obtain ⟨hk, he, hc⟩ := hcond
      exact ⟨⟨⟨⟨t, hk⟩, he⟩, hc⟩, rfl⟩
    · exact absurd (by dsimp only [g]; rw [if_neg hcond]) htne
  have hL1 : b.repr (∑ᶠ t : Wβ, term (point t)) i = ∑ᶠ t : T, g t := by
    have hzero : ∀ t : T, t ∉ Set.range point → g t = 0 := by
      intro t htnot
      by_contra hne
      exact htnot (hrange_point t hne)
    calc b.repr (∑ᶠ t : Wβ, term (point t)) i
        = ∑ᶠ t : Wβ, b.repr (term (point t)) i := hL0
      _ = ∑ᶠ t : Wβ, g (point t) := by
        refine finsum_congr fun a => (hg_point a).symm
      _ = ∑ᶠ t : T, g t := TauCeti.finsum_comp_eq_of_injective hpoint_inj g hzero
  have he_inj : Function.Injective e := by
    have hφ_inj : Function.Injective φ := by
      intro x y h
      have h1 : o.symm x.1 = o.symm y.1 := congrArg Prod.fst h
      have h2 : ((x.2.1.val, x.2.2.2), x.2.2.1) = ((y.2.1.val, y.2.2.2), y.2.2.1) :=
        congrArg Prod.snd h
      have h2a : (x.2.1.val, x.2.2.2) = (y.2.1.val, y.2.2.2) :=
        (Prod.ext_iff.mp h2).1
      have h2b : x.2.2.1 = y.2.2.1 := (Prod.ext_iff.mp h2).2
      have hx1 : x.1 = y.1 := by
        have := congrArg o h1
        simpa using this
      have hdval : x.2.1.val = y.2.1.val := (Prod.ext_iff.mp h2a).1
      have hk : x.2.2.2 = y.2.2.2 := (Prod.ext_iff.mp h2a).2
      refine Prod.ext hx1 ?_
      refine Prod.ext (Subtype.ext hdval) ?_
      exact Prod.ext h2b hk
    intro a b h
    apply Subtype.ext
    have hmap : a.val.map φ = b.val.map φ := by
      simpa [e, rawTuple] using congrArg (fun t : T => t.2.2.2.2) h
    exact (List.map_injective_iff.mpr hφ_inj) hmap
  have hrange_e : ∀ t : T, g t ≠ 0 → ∃ a : A, e a = t := by
    rintro ⟨βt, kNat, aRaw, ⟨⟨l0Λ, l0ℤ⟩, n0⟩, factors⟩ htne
    have hcond : key (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors) = q ∧
        (exponent βt).2 = r ∧ βt = β := by
      by_contra hnot
      apply htne
      dsimp only [g]
      rw [ite_eq_right hnot]
    obtain ⟨hk, he2, hcurve⟩ := hcond
    have hcoord : b.repr (term (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors)) i ≠ 0 := by
      have hgval : g (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors) =
          b.repr (term (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors)) i := by
        dsimp only [g]
        rw [ite_eq_left ⟨hk, he2, hcurve⟩]
      rw [← hgval]
      exact htne
    have hterm_ne : term (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors) ≠ 0 := by
      intro h0
      apply hcoord
      rw [h0]
      simp
    let v : (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
      fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0
    let first : ℂ := b'.repr ((v (l0Λ, l0ℤ) n0).coeff kNat) aRaw
    let pprod : ℂ := (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod
    let blocks : List S := ((l0Λ, l0ℤ), n0) :: factors.map Prod.snd
    have hguard_false : ¬ (exponent βt + (blocks.map Prod.fst).sum ≠ (d.val, k) ∨
        (blocks.map Prod.snd).sum ≠ m ∨ (kNat : ℤ) < -1 ∨
        ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
        (∃ j, Odd (degree j) ∧ 1 < m j)) := by
      intro hg
      apply hterm_ne
      dsimp only [term]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_left hg]
    have hfirst_ne : first ≠ 0 := by
      intro hfirst
      apply hterm_ne
      dsimp only [term]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right hguard_false]
      have hfz : b'.repr (((fun l n => if l = 0 ∧ n = 0 then
          Polynomial.C (b j) else (0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))
          (l0Λ, l0ℤ) n0).coeff kNat) aRaw = 0 := hfirst
      rw [hfz]
      simp
    have hpprod_ne : pprod ≠ 0 := by
      intro h0
      apply hterm_ne
      dsimp only [term]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right hguard_false]
      have hpz : (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod = 0 := h0
      rw [hpz]
      simp
    have hcond_first : (l0Λ, l0ℤ) = 0 ∧ n0 = 0 ∧ kNat = 0 ∧ o aRaw = j := by
      by_contra hc
      apply hfirst_ne
      have hfirst_eq := firstFiber_constantInput Y b o j aRaw (l0Λ, l0ℤ) n0 kNat
      change b'.repr ((if (l0Λ, l0ℤ) = 0 ∧ n0 = 0 then Polynomial.C (b j) else 0).coeff kNat) aRaw = 0
      rw [hfirst_eq, ite_eq_right hc]
    obtain ⟨hl0, hn0, hkNat, hoa⟩ := hcond_first
    have hl0Λ : l0Λ = 0 := by simpa using congrArg Prod.fst hl0
    have hl0ℤ : l0ℤ = 0 := by simpa using congrArg Prod.snd hl0
    have haeq : aRaw = o.symm j := by
      have := congrArg o.symm hoa
      simpa using this
    have hfactor_ne : ∀ (x : Fin (Fintype.card K) × S), x ∈ factors →
        b'.repr (bulk x.2.1 x.2.2) x.1 ≠ 0 := by
      intro x hx h0
      apply hpprod_ne
      exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, h0⟩)
    push Not at hguard_false
    obtain ⟨hexp_guard, hsum_guard, hnotlt, hpairFin, hno_odd⟩ := hguard_false
    have hmem_factor : ∀ (x : Fin (Fintype.card K) × S), x ∈ factors → x.2.1.1 ∈ D := by
      intro x hx
      by_contra hnot
      apply hfactor_ne x hx
      rw [hbulk_repr]
      exact dite_eq_right hnot
    have hfactor_coeff : ∀ (x : Fin (Fintype.card K) × S), ∀ hx : x ∈ factors,
        (((u (o x.1)).coeff ⟨x.2.1.1, hmem_factor x hx⟩).coeff x.2.2).coeff x.2.1.2 ≠ 0 := by
      intro x hx h0
      apply hfactor_ne x hx
      rw [hbulk_repr, dite_eq_left (hmem_factor x hx)]
      exact h0
    let dOf : Fin (Fintype.card K) × S → D := fun x =>
      if h : x.2.1.1 ∈ D then ⟨x.2.1.1, h⟩ else 0
    let l : List (K × (D × (K →₀ ℕ) × ℤ)) :=
      factors.map fun x => (o x.1, (dOf x, x.2.2, x.2.1.2))
    have hdOf : ∀ (x : Fin (Fintype.card K) × S) (hx : x ∈ factors),
        dOf x = ⟨x.2.1.1, hmem_factor x hx⟩ := by
      intro x hx
      dsimp only [dOf]
      rw [dite_eq_left (hmem_factor x hx)]
    have hlφ : l.map φ = factors := by
      dsimp only [l]
      rw [List.map_map]
      have hcongr : List.map (φ ∘ fun x : Fin (Fintype.card K) × S =>
          (o x.1, (dOf x, x.2.2, x.2.1.2))) factors = List.map id factors := by
        refine List.map_congr_left fun x hx => ?_
        simp only [Function.comp_apply, id_eq]
        have hd := hdOf x hx
        dsimp only [φ]
        rw [hd]
        simp
      rw [hcongr]
      exact List.map_id factors
    have hl_label : l.map Prod.fst = q.2.toMultiset.sort := by
      have hlabels_factors : (factors.map fun x => o x.1) = q.2.toMultiset.sort := by
        refine hlabels_of_raw factors hpairFin ?_
        exact congrArg Prod.snd hk
      dsimp only [l]
      have hmap : (factors.map fun x => (o x.1, (dOf x, x.2.2, x.2.1.2))).map Prod.fst =
          factors.map fun x => o x.1 := by
        rw [List.map_map]
        rfl
      rw [hmap]
      exact hlabels_factors
    have hblocks_fst_factors : (blocks.map Prod.fst).sum =
        ((factors.map fun x => x.2.1.1).sum, (factors.map fun x => x.2.1.2).sum) := by
      dsimp only [blocks]
      change ((l0Λ, l0ℤ) + ((factors.map Prod.snd).map Prod.fst).sum) =
        ((factors.map fun x => x.2.1.1).sum, (factors.map fun x => x.2.1.2).sum)
      rw [hl0, zero_add]
      have hmap : (factors.map Prod.snd).map Prod.fst = factors.map fun x => x.2.1 := by
        rw [List.map_map]
        rfl
      rw [hmap, hsum_prod_list]
      congr 1
      · rw [List.map_map]; rfl
      · rw [List.map_map]; rfl
    have hblocks_snd_factors : (blocks.map Prod.snd).sum =
        n0 + (factors.map fun x => x.2.2).sum := by
      dsimp only [blocks]
      change (n0 + ((factors.map Prod.snd).map Prod.snd).sum) =
        n0 + (factors.map fun x => x.2.2).sum
      congr 1
      rw [List.map_map]
      rfl
    have hsum_m : (factors.map fun x => x.2.2).sum = m := by
      rw [hblocks_snd_factors, hn0, zero_add] at hsum_guard
      exact hsum_guard
    have hexp_guard' := hexp_guard
    rw [hcurve, hblocks_fst_factors] at hexp_guard'
    have hfirst_coord : (exponent β).1 + (factors.map fun x => x.2.1.1).sum = d.val := by
      simpa using congrArg Prod.fst hexp_guard'
    have hsecond_coord : (exponent β).2 + (factors.map fun x => x.2.1.2).sum = k := by
      simpa using congrArg Prod.snd hexp_guard'
    have hk1_t : (exponent βt).1 = q.1.val :=
      congrArg Subtype.val (congrArg Prod.fst hk)
    have hk1 : (exponent β).1 = q.1.val := by
      rwa [hcurve] at hk1_t
    have hβ2 : (exponent β).2 = r := by
      simpa [hcurve] using he2
    have hSQ : TauCeti.OddSquarefree p m := by
      refine TauCeti.oddSquarefree_iff.mpr ?_
      intro j hpj
      have hcast : (degree j : ZMod 2) = 1 := by rw [hp j]; exact hpj
      have hodd : Odd (degree j) := ZMod.intCast_eq_one_iff_odd.mp hcast
      exact hno_odd j hodd
    have hd_l : q.1 + (l.map fun x => x.2.1).sum = d := by
      apply Subtype.ext
      have hlsum : ((l.map fun x => x.2.1).sum : D).val =
          (factors.map fun x => x.2.1.1).sum := by
        rw [hsumD_val l]
        dsimp only [l]
        rw [List.map_map]
        apply congrArg List.sum
        refine List.map_congr_left fun x hx => ?_
        change (dOf x).val = x.2.1.1
        rw [hdOf x hx]
      change q.1.val + ((l.map fun x => x.2.1).sum : D).val = d.val
      rw [hlsum]
      rw [hk1] at hfirst_coord
      exact hfirst_coord
    have hk_l : (l.map fun x => x.2.2.2).sum = k - r := by
      have hlsumk : (l.map fun x => x.2.2.2).sum =
          (factors.map fun x => x.2.1.2).sum := by
        dsimp only [l]
        rw [List.map_map]
        rfl
      rw [hlsumk]
      rw [hβ2] at hsecond_coord
      omega
    have hm_l : (l.map fun x => x.2.2.1).sum = m := by
      have hmap : (l.map fun x => x.2.2.1) = factors.map fun x => x.2.2 := by
        dsimp only [l]
        rw [List.map_map]
        rfl
      rw [hmap]
      exact hsum_m
    have hl_nz : ∀ x ∈ l,
        (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0 := by
      intro y hy
      dsimp only [l] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      dsimp only
      rw [hdOf x hx]
      exact hfactor_coeff x hx
    have hPl : P l := ⟨hSQ, hl_label, hd_l, hm_l, hk_l, hl_nz⟩
    refine ⟨⟨l, hPl⟩, ?_⟩
    change rawTuple l = (βt, kNat, aRaw, ((l0Λ, l0ℤ), n0), factors)
    dsimp only [rawTuple]
    refine Prod.ext hcurve.symm ?_
    refine Prod.ext hkNat.symm ?_
    refine Prod.ext haeq.symm ?_
    refine Prod.ext ?_ ?_
    · dsimp only [v0]
      exact Prod.ext hl0.symm hn0.symm
    · exact hlφ
  have hL2 : ∑ᶠ t : T, g t = ∑ᶠ a : A, g (e a) := by
    have hzero : ∀ t : T, t ∉ Set.range e → g t = 0 := by
      intro t htnot
      by_contra hne
      exact htnot (hrange_e t hne)
    exact (TauCeti.finsum_comp_eq_of_injective he_inj g hzero).symm
  have hterm_at : ∀ a : A, g (e a) = C β * W a.val := by
    rintro ⟨l, hP⟩
    have hP' : P l := hP
    obtain ⟨hSQ, hlabel, hd', hm', hk', hnz⟩ := hP
    change g (rawTuple l) = C β * W l
    by_cases hβ : exponent β = (q.1.val, r)
    · have hβ1 : (exponent β).1 = q.1.val := congrArg Prod.fst hβ
      have hβ2 : (exponent β).2 = r := congrArg Prod.snd hβ
      let sign : ℂ := ((bulkKoszulSign degree
        (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ)
      let prod : ℂ := (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
      let G0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
        genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β powers 1
      have hkey : key (rawTuple l) = q := by
        refine Prod.ext ?_ ?_
        · apply Subtype.ext
          dsimp only [key, rawTuple]
          exact hβ1
        · have hmap_label : (l.map φ).map (fun x => o x.1) = l.map Prod.fst := by
            rw [List.map_map]
            refine List.map_congr_left fun x _ => ?_
            simp [φ]
          dsimp only [key, rawTuple]
          have hcoe : ((((l.map φ).map fun x => o x.1) : List K) : Multiset K) =
              ((q.2.toMultiset.sort : List K) : Multiset K) := by
            rw [hmap_label, hlabel]
          rw [hcoe, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
      have hsecond : (exponent (rawTuple l).1).2 = r := by
        simpa [rawTuple] using hβ2
      have hgval : g (rawTuple l) = b.repr (term (rawTuple l)) i := by
        dsimp only [g]
        rw [ite_eq_left ⟨hkey, hsecond, rfl⟩]
      rw [hgval]
      let blocks : List S := v0 :: (l.map φ).map Prod.snd
      have hblocks_fst : (blocks.map Prod.fst).sum =
          (((l.map fun x => x.2.1).sum : D).val, (l.map fun x => x.2.2.2).sum) := by
        dsimp only [blocks, v0]
        change (0 : Λ × ℤ) + (((l.map φ).map Prod.snd).map Prod.fst).sum =
          (((l.map fun x => x.2.1).sum : D).val, (l.map fun x => x.2.2.2).sum)
        rw [zero_add]
        have hmap : ((l.map φ).map Prod.snd).map Prod.fst =
            l.map fun x => (x.2.1.val, x.2.2.2) := by
          rw [List.map_map, List.map_map]
          rfl
        rw [hmap]
        exact hsum_pair l
      have hblocks_snd : (blocks.map Prod.snd).sum =
          (l.map fun x => x.2.2.1).sum := by
        change ((v0 :: (l.map φ).map Prod.snd).map Prod.snd).sum =
          (l.map fun x => x.2.2.1).sum
        change (0 : K →₀ ℕ) + (((l.map φ).map Prod.snd).map Prod.snd).sum =
          (l.map fun x => x.2.2.1).sum
        rw [zero_add]
        have hmap : ((l.map φ).map Prod.snd).map Prod.snd =
            l.map fun x => x.2.2.1 := by
          rw [List.map_map, List.map_map]
          rfl
        rw [hmap]
      have hraw_labels : (l.map φ).map Prod.fst = l.map fun x => o.symm x.1 := by
        rw [List.map_map]
        rfl
      have hpair_raw : ((l.map φ).map Prod.fst).Pairwise (· ≤ ·) := by
        rw [hraw_labels]
        exact hlabels_pair_of_hlabel l hlabel
      have hfirst_guard : exponent β + (blocks.map Prod.fst).sum = (d.val, k) := by
        rw [hblocks_fst]
        apply Prod.ext
        · change (exponent β).1 + ((l.map fun x => x.2.1).sum : D).val = d.val
          rw [hβ1, hsumD_val l]
          have hdval : ((q.1 + (l.map fun x => x.2.1).sum : D).val) = d.val :=
            congrArg Subtype.val hd'
          simpa [List.map_map, Function.comp_def] using hdval
        · change (exponent β).2 + (l.map fun x => x.2.2.2).sum = k
          rw [hβ2, hk']
          omega
      have hsecond_guard : (blocks.map Prod.snd).sum = m := by
        rw [hblocks_snd]
        exact hm'
      have hno_odd : ¬ ∃ j, Odd (degree j) ∧ 1 < m j := hno_odd_over hSQ
      have hguard_false : ¬ (exponent β + (blocks.map Prod.fst).sum ≠ (d.val, k) ∨
          (blocks.map Prod.snd).sum ≠ m ∨ ((0 : ℕ) : ℤ) < -1 ∨
          ¬ ((l.map φ).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (degree j) ∧ 1 < m j)) := by
        rintro (h | h | h | h | h)
        · exact h hfirst_guard
        · exact h hsecond_guard
        · norm_num at h
        · exact h hpair_raw
        · exact hno_odd h
      have hword : blocks.flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) =
          l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·) := by
        dsimp only [blocks, v0]
        change ((0 : K →₀ ℕ).toMultiset.sort (· ≤ ·)) ++
          ((l.map φ).map Prod.snd).flatMap (fun x : S => x.2.toMultiset.sort (· ≤ ·)) =
          l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)
        have hz : ((0 : K →₀ ℕ).toMultiset.sort (· ≤ ·)) = [] := by simp
        rw [hz, List.nil_append, List.flatMap_map, List.flatMap_map]
      have hprod_eq :
          ((l.map φ).map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod =
            (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod := by
        have hmap : (l.map φ).map (fun x => b'.repr (bulk x.2.1 x.2.2) x.1) =
            l.map fun x => b'.repr (bulk (x.2.1.val, x.2.2.2) x.2.2.1) (o.symm x.1) := by
          rw [List.map_map]
          rfl
        rw [hmap]
        apply congrArg List.prod
        refine List.map_congr_left fun x _ => ?_
        rw [hbulk_repr, dite_eq_left x.2.1.2]
        simp
      have hpowers_eq :
          (((l.map φ).map Prod.fst : List (Fin (Fintype.card K))) :
              Multiset (Fin (Fintype.card K))).toFinsupp = powers := by
        have hraw_labels : (l.map φ).map Prod.fst = l.map fun x => o.symm x.1 := by
          rw [List.map_map]
          rfl
        have hmulti : ((l.map fun x => o.symm x.1 : List (Fin (Fintype.card K))) :
            Multiset (Fin (Fintype.card K))) =
            ((q.2.toMultiset.sort.map o.symm : List (Fin (Fintype.card K))) :
              Multiset (Fin (Fintype.card K))) := by
          have heq : (l.map fun x => o.symm x.1) = (l.map Prod.fst).map o.symm := by
            rw [List.map_map]
            rfl
          rw [heq, hlabel]
        rw [hraw_labels]
        dsimp only [powers]
        rw [hmulti]
      have hfirst_coeff : (b.reindex o.symm.toEquiv).repr
          ((if v0.1 = 0 ∧ v0.2 = 0 then
              Polynomial.C (b j)
            else (0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))).coeff 0)
          (o.symm j) = 1 := by
        have hv01 : v0.1 = 0 := rfl
        have hv02 : v0.2 = 0 := rfl
        rw [hv01, hv02]
        rw [ite_eq_left ⟨rfl, rfl⟩]
        rw [Polynomial.coeff_C, ite_eq_left rfl]
        have hoa : ((o.symm.toEquiv).symm (o.symm j)) = o (o.symm j) := by
          simp [OrderIso.toEquiv_symm]
        rw [Module.Basis.repr_reindex_apply, hoa]
        simp [Module.Basis.repr_self_apply]
      have hG_eq :
          genusZeroFundamentalSolution B (b.reindex o.symm.toEquiv)
            (fun j => decide ((δ ∘ o) j % 2 = 1)) cor
            ((b.reindex o.symm.toEquiv) (o.symm j))
            (decide ((δ ∘ o) (o.symm j) % 2 = 1)) β
            ((((l.map φ).map Prod.fst : List (Fin (Fintype.card K))) :
              Multiset (Fin (Fintype.card K))).toFinsupp)
            ((((0 : ℕ) : ℤ) - (-1)).toNat) = G0 := by
        rw [hpowers_eq]
        have hbj : (b.reindex o.symm.toEquiv) (o.symm j) = b j := by
          rw [Module.Basis.reindex_apply, OrderIso.toEquiv_symm]
          simp
        have hodd : (fun j => decide ((δ ∘ o) j % 2 = 1)) = odd := by
          funext a
          rfl
        have hodd_arg : decide ((δ ∘ o) (o.symm j) % 2 = 1) = odd (o.symm j) := by
          rfl
        rw [hbj, hodd, hodd_arg]
        have hpow : ((((0 : ℕ) : ℤ) - (-1)).toNat) = 1 := by norm_num
        rw [hpow]
      have hterm_coord : b.repr (term (rawTuple l)) i = sign * prod * (character β * b.repr G0 i) := by
        dsimp only [term, rawTuple]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hguard_false]
        rw [hword, hfirst_coeff, hprod_eq, hG_eq]
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [sign, prod]
        ring
      have hWl : W l = sign * prod := by
        rw [hW_eq]
        dsimp only
        rw [ite_eq_left hP']
      have hCβ : C β = character β * b.repr G0 i := by
        dsimp only [C]
        rw [ite_eq_left hβ]
      rw [hterm_coord, hCβ, hWl]
      ring
    · have hC0 : C β = 0 := by
        dsimp only [C]
        rw [ite_eq_right hβ]
      have hg0 : g (rawTuple l) = 0 := by
        dsimp only [g]
        rw [ite_eq_right]
        intro hcond
        obtain ⟨hk, he, hc⟩ := hcond
        apply hβ
        apply Prod.ext
        · have hkD : (⟨(exponent (rawTuple l).1).1, hexpD (rawTuple l).1⟩ : D) = q.1 :=
            congrArg Prod.fst hk
          exact congrArg Subtype.val hkD
        · simpa [rawTuple] using he
      rw [hg0, hC0, zero_mul]
  have hL4 : ∑ᶠ a : A, C β * W a.val = C β * ∑ᶠ l, W l := by
    have hsub : ∑ᶠ a : A, W a.val = ∑ᶠ l, W l := by
      have hval_inj : Function.Injective (fun a : A => a.val) := by
        intro a b h
        exact Subtype.ext h
      have hzero : ∀ x : List (K × (↥D × (K →₀ ℕ) × ℤ)),
          x ∉ Set.range (fun a : A => a.val) → W x = 0 := by
        intro x hx
        have hnotP : ¬ P x := fun hPx => hx ⟨⟨x, hPx⟩, rfl⟩
        rw [hW_eq]
        dsimp only
        rw [ite_eq_right hnotP]
      exact TauCeti.finsum_comp_eq_of_injective hval_inj W hzero
    rw [← hsub]
    exact (mul_finsum (fun a : A => W a.val) (C β)).symm
  have hmain : b.repr (∑ᶠ t : Wβ, term (point t)) i = C β * ∑ᶠ l, W l := by
    rw [hL1, hL2]
    calc ∑ᶠ a : A, g (e a) = ∑ᶠ a : A, C β * W a.val :=
          finsum_congr hterm_at
      _ = C β * ∑ᶠ l, W l := hL4
  have hsign : (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
      ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C β * (∑ᶠ l, W l)) =
      C β * (∑ᶠ l, W l) := by
    by_cases hsum : (∑ᶠ l, W l) = 0
    · rw [hsum]; ring
    · have hex : ∃ l, W l ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hsum (finsum_eq_zero_of_forall_eq_zero hall)
      obtain ⟨l, hl⟩ := hex
      have hP : P l := by
        by_contra hnot
        apply hl
        rw [hW_eq]
        dsimp only
        rw [ite_eq_right hnot]
      obtain ⟨hSQ, hlabel, hd', hm', hk', hnz⟩ := hP
      have hpar := firstFiber_parity p (l.map fun x => (x.1, x.2.2.1)) ?_
      · have hlab_fs : (((l.map Prod.fst : List K) : Multiset K).toFinsupp) = q.2 := by
          rw [hlabel]
          simp
        have hsnd_eq : (List.map Prod.snd (List.map (fun x => (x.1, x.2.2.1)) l)).sum = m := by
          have hmaps : List.map Prod.snd (List.map (fun x => (x.1, x.2.2.1)) l) =
              l.map (fun x => x.2.2.1) := by
            rw [List.map_map]
            rfl
          rw [hmaps, hm']
        have hfst_eq : Multiset.toFinsupp
            (↑(List.map Prod.fst (List.map (fun x => (x.1, x.2.2.1)) l)) : Multiset K) = q.2 := by
          have hmaps : List.map Prod.fst (List.map (fun x => (x.1, x.2.2.1)) l) =
              l.map Prod.fst := by
            rw [List.map_map]
            rfl
          have hms : ((List.map Prod.fst (List.map (fun x => (x.1, x.2.2.1)) l) : List K) : Multiset K)
              = ((l.map Prod.fst : List K) : Multiset K) := by rw [hmaps]
          rw [hms]
          exact hlab_fs
        have hpar' : (TauCeti.oddDegree p m : ZMod 2) = (TauCeti.oddDegree p q.2 : ZMod 2) := by
          rw [hsnd_eq, hfst_eq] at hpar
          exact hpar
        have hmod : (TauCeti.oddDegree p m) % 2 = (TauCeti.oddDegree p q.2) % 2 :=
          (ZMod.natCast_eq_natCast_iff' (TauCeti.oddDegree p m)
            (TauCeti.oddDegree p q.2) 2).mp hpar'
        have heven : Even ((TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) * δ i) := by
          obtain ⟨t, ht⟩ : Even (TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) := by
            rw [Nat.even_iff]
            omega
          exact ⟨t * δ i, by rw [ht]; ring⟩
        have hsign_one : (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) = 1 := by
          rw [← pow_add]
          have hexp : TauCeti.oddDegree p m * δ i + TauCeti.oddDegree p q.2 * δ i =
              (TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) * δ i := by ring
          rw [hexp]
          exact Even.neg_one_pow heven
        calc (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C β * (∑ᶠ l, W l))
            = ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
                (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i)) * (C β * (∑ᶠ l, W l)) := by ring
          _ = 1 * (C β * (∑ᶠ l, W l)) := by rw [hsign_one]
          _ = C β * (∑ᶠ l, W l) := by ring
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hcoeff_m : ((u y.1).coeff y.2.1).coeff y.2.2.1 ≠ 0 := by
          intro h0
          exact hnz y hy (by rw [h0]; simp)
        exact hupar y.1 y.2.1 y.2.2.1 hcoeff_m
  exact hmain.trans hsign.symm

end HodgeAtoms
