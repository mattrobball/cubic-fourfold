module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort

import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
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

/-- At a fixed curve class and constant/variable slot mask `s = (β, mask)`, the ordered raw terms
at the translated substituted bulk point `f (ι a) + emb (c a)` in the `(q, r, s)`-fiber factor as
the generic fiber weight `C s` times the signed variable-factor list sum `∑ᶠ l, W l` (together
with the two cancelling output parity signs). -/
theorem translatedDescendant_firstFiber_rawLists
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (ι : J → K)
    (o : Fin (Fintype.card J) ≃ J) (hιo : ∀ a b, a ≤ b ↔ ι (o a) ≤ ι (o b))
    (c : J → LaurentSeries ℂ)
    (f : K → 𝒮(p,e,LaurentSeries ℂ))
    (hf0 : ∀ a, ((f a).coeff 0).coeff 0 = 0)
    (hfpar : ∀ a d m, ((f a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (i j : J)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (d : D) (m : K →₀ ℕ) (k : ℤ) (q : D × (K →₀ ℕ)) (r : ℤ)
    (s : effectiveNumericalCurveClasses Y.structureMap ×
      List (Fin (Fintype.card J) × Option ℤ)) :
    let b' := b.reindex o.symm
    let odd (a : Fin (Fintype.card J)) := decide (δ (o a) % 2 = 1)
    let u' (a : J) : 𝒮(p,e,LaurentSeries ℂ) :=
      f (ι a) +
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))
    let bulk (l : Λ × ℤ) (n : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ a, ((((u' a).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a else 0
    let term := ordinaryFourierSolutionRawTerm degree exponent character
      b' (δ ∘ o) B cor bulk
      (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0) (d.val, k) m (-1)
    let S := (Λ × ℤ) × (K →₀ ℕ)
    let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card J) ×
      S × List (Fin (Fintype.card J) × S)
    let maskOf (factors : List (Fin (Fintype.card J) × S)) :
        List (Fin (Fintype.card J) × Option ℤ) :=
      factors.map fun x => (x.1, if x.2.1.1 = 0 ∧ x.2.2 = 0 then some x.2.1.2 else none)
    let key (t : T) : D × (K →₀ ℕ) :=
      (⟨(exponent t.1).1, hexpD t.1⟩,
        (((maskOf t.2.2.2.2).filter fun x => x.2.isNone).map fun x => ι (o x.1) :
          Multiset K).toFinsupp)
    let exp₂ (t : {t // key t = q}) : ℤ :=
      (exponent t.val.1).2 + ((maskOf t.val.2.2.2.2).map fun x => x.2.getD 0).sum
    let data (t : {t // exp₂ t = r}) :
        effectiveNumericalCurveClasses Y.structureMap ×
          List (Fin (Fintype.card J) × Option ℤ) :=
      (t.val.val.1, maskOf t.val.val.2.2.2.2)
    let C (s : effectiveNumericalCurveClasses Y.structureMap ×
        List (Fin (Fintype.card J) × Option ℤ)) : ℂ :=
      if (exponent s.1).1 = q.1.val ∧
          (exponent s.1).2 + (s.2.map fun x => x.2.getD 0).sum = r ∧
          (s.2.map Prod.fst).Pairwise (· ≤ ·) ∧
          ((s.2.filter fun x => x.2.isNone).map fun x => ι (o x.1)) = q.2.toMultiset.sort
      then
        character s.1 *
        (s.2.map fun x => match x.2 with
          | some l₂ => (c (o x.1)).coeff l₂
          | none => 1).prod *
        b.repr (genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) s.1
          ((s.2.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1) i
      else 0
    let W (l : List (K × (↥D × (K →₀ ℕ) × ℤ))) : ℂ :=
      if TauCeti.OddSquarefree p m ∧
          l.map Prod.fst = q.2.toMultiset.sort ∧
          q.1 + (l.map fun x => x.2.1).sum = d ∧
          (l.map fun x => x.2.2.1).sum = m ∧
          (l.map fun x => x.2.2.2).sum = k - r ∧
          ∀ x ∈ l, (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0
      then ((bulkKoszulSign degree (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (l.map fun x => (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
      else 0
    (Function.support term).Finite →
      (b.repr (∑ᶠ t : {t // data t = s}, term t.val.val.val)) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C s * (∑ᶠ l, W l)) := by
  classical
  intro b' odd u' bulk term S T maskOf key exp₂ data C W ht
  have hsorted_eq : ∀ (L : List K), L.Pairwise (· ≤ ·) → (L : Multiset K).toFinsupp = q.2 →
      L = q.2.toMultiset.sort := by
    intro L hpw hfs
    have hq' : q.2.toMultiset = (L : Multiset K) := by
      rw [← hfs, Multiset.toFinsupp_toMultiset]
    rw [hq', Multiset.coe_sort]
    exact (List.mergeSort_eq_self (r := fun a b : K => a ≤ b) hpw).symm

  have hmaskOf_fst : ∀ (factors : List (Fin (Fintype.card J) × S)),
      (maskOf factors).map Prod.fst = factors.map Prod.fst := by
    intro factors
    dsimp only [maskOf]
    rw [List.map_map]
    rfl

  by_cases hcond_s : (exponent s.1).1 = q.1.val ∧
      (exponent s.1).2 + (s.2.map fun x => x.2.getD 0).sum = r ∧
      (s.2.map Prod.fst).Pairwise (· ≤ ·) ∧
      ((s.2.filter fun x => x.2.isNone).map fun x => ι (o x.1)) = q.2.toMultiset.sort
  · obtain ⟨hβ1, hβ2, hpw_s, hfilt_s⟩ := hcond_s
    let β := s.1
    let mask := s.2
    have hbulk_repr : ∀ (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card J)),
        b'.repr (bulk l n) a =
          if h : l.1 ∈ D then
            if l.1 = 0 ∧ n = 0 then (c (o a)).coeff l.2
            else (((f (ι (o a))).coeff ⟨l.1, h⟩).coeff n).coeff l.2
          else 0 := by
      intro l n a
      have hb'_repr : b'.repr (bulk l n) a = b.repr (bulk l n) (o a) := by
        dsimp only [b']
        rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
      rw [hb'_repr]
      by_cases hD : l.1 ∈ D
      · dsimp only [bulk]
        rw [dite_eq_left hD, dite_eq_left hD]
        have hrepr_sum (g : J → ℂ) : b.repr (∑ x, g x • b x) (o a) = g (o a) := by
          rw [map_sum]
          simp [Module.Basis.repr_self, Finsupp.single_apply]
        rw [hrepr_sum]
        dsimp only [u']
        rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
          HahnSeries.coeff_add]
        by_cases h0 : l.1 = 0 ∧ n = 0
        · have hd0 : (⟨l.1, hD⟩ : D) = 0 := Subtype.ext h0.1
          rw [ite_eq_left h0, hd0, h0.2, hf0, HahnSeries.coeff_zero, zero_add,
            TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
        · rw [ite_eq_right h0]
          have hC0 : (((TauCeti.NovikovSeries.single (0 : D)
              (TauCeti.SuperMvPowerSeries.C p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c (o a))) :
                𝒮(p,e,LaurentSeries ℂ)).coeff ⟨l.1, hD⟩).coeff n).coeff l.2 = 0 := by
            by_cases hl1 : l.1 = 0
            · have hd0 : (⟨l.1, hD⟩ : D) = 0 := Subtype.ext hl1
              have hn0 : n ≠ 0 := fun hn => h0 ⟨hl1, hn⟩
              rw [hd0, TauCeti.NovikovSeries.coeff_single_same,
                TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hn0, HahnSeries.coeff_zero]
            · have hdne : (⟨l.1, hD⟩ : D) ≠ 0 := fun hd => hl1 (congrArg Subtype.val hd)
              rw [TauCeti.NovikovSeries.coeff_single_of_ne hdne,
                TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
          rw [hC0, add_zero]
      · dsimp only [bulk]
        rw [dite_eq_right hD, dite_eq_right hD, map_zero, Finsupp.zero_apply]

    have hconst (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card J)) (kNat : ℕ) :
        b'.repr (((if l = 0 ∧ n = 0 then Polynomial.C (b j)
            else (0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)))).coeff kNat) a =
          if l = 0 ∧ n = 0 ∧ kNat = 0 ∧ o a = j then (1 : ℂ) else 0 := by
      dsimp only [b']
      by_cases h : l = 0 ∧ n = 0
      · rw [ite_eq_left h, Polynomial.coeff_C]
        by_cases hk : kNat = 0
        · subst hk
          rw [ite_eq_left rfl, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
            Module.Basis.repr_self, Finsupp.single_apply]
          by_cases ha : o a = j
          · rw [ite_eq_left ha.symm, ite_eq_left ⟨h.1, h.2, rfl, ha⟩]
          · rw [ite_eq_right (fun h' => ha h'.symm), ite_eq_right (fun h' => ha h'.2.2.2)]
        · rw [ite_eq_right hk, map_zero, Finsupp.zero_apply, ite_eq_right (fun h' => hk h'.2.2.1)]
      · rw [ite_eq_right h, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply,
          ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

    let mergeMask : List (Fin (Fintype.card J) × Option ℤ) →
        List (K × (↥D × (K →₀ ℕ) × ℤ)) → List (Fin (Fintype.card J) × S) :=
      List.rec (fun _ => []) fun m0 _ ih ls =>
        match m0.2 with
        | some l₂ => (m0.1, ((0, l₂), 0)) :: ih ls
        | none => match ls with
          | [] => []
          | x :: ls' => (m0.1, ((x.2.1.val, x.2.2.2), x.2.2.1)) :: ih ls'

    have hmerge_fst : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (mergeMask ms ls).map Prod.fst = ms.map Prod.fst := by
      intro ms
      induction ms with
      | nil => intro ls _; rfl
      | cons m0 ms ih =>
        intro ls hls
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, List.map_cons]
          exact congrArg (List.cons a) (ih ls hls)
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            simp only [mergeMask, List.map_cons]
            exact congrArg (List.cons a) (ih ls' hls.2)

    have hmerge_fst_sum : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (((mergeMask ms ls).map Prod.snd).map Prod.fst).sum =
          (((ls.map fun x => x.2.1).sum : D).val,
            (ms.map fun x => x.2.getD 0).sum + (ls.map fun x => x.2.2.2).sum) := by
      intro ms
      induction ms with
      | nil =>
        intro ls hls
        have hnil : ls = [] := List.map_eq_nil_iff.mp hls
        subst hnil; rfl
      | cons m0 ms ih =>
        intro ls hls
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, List.map_cons, List.sum_cons, Option.getD_some]
          change ((0 : Λ), l₂) + (((mergeMask ms ls).map Prod.snd).map Prod.fst).sum = _
          rw [ih ls hls]
          exact Prod.ext (zero_add _) (by
            change l₂ + ((ms.map fun x => x.2.getD 0).sum + (ls.map fun x => x.2.2.2).sum) = _
            ring)
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            simp only [mergeMask, List.map_cons, List.sum_cons, Option.getD_none, zero_add]
            change (x.2.1.val, x.2.2.2) + (((mergeMask ms ls').map Prod.snd).map Prod.fst).sum = _
            rw [ih ls' hls.2]
            exact Prod.ext rfl (by
              change x.2.2.2 + ((ms.map fun x => x.2.getD 0).sum + (ls'.map fun x => x.2.2.2).sum) = _
              ring)

    have hmerge_snd_sum : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (((mergeMask ms ls).map Prod.snd).map Prod.snd).sum = (ls.map fun x => x.2.2.1).sum := by
      intro ms
      induction ms with
      | nil =>
        intro ls hls
        have hnil : ls = [] := List.map_eq_nil_iff.mp hls
        subst hnil; rfl
      | cons m0 ms ih =>
        intro ls hls
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, List.map_cons, List.sum_cons]
          change (0 : K →₀ ℕ) + (((mergeMask ms ls).map Prod.snd).map Prod.snd).sum = _
          rw [zero_add, ih ls hls]
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            simp only [mergeMask, List.map_cons, List.sum_cons]
            exact congrArg (x.2.2.1 + ·) (ih ls' hls.2)

    have hmerge_word : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (((mergeMask ms ls).map Prod.snd).flatMap fun x => x.2.toMultiset.sort) =
          ls.flatMap fun x => x.2.2.1.toMultiset.sort := by
      intro ms
      induction ms with
      | nil =>
        intro ls hls
        have hnil : ls = [] := List.map_eq_nil_iff.mp hls
        subst hnil; rfl
      | cons m0 ms ih =>
        intro ls hls
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, List.map_cons, List.flatMap_cons]
          change (0 : K →₀ ℕ).toMultiset.sort ++ _ = _
          have hz : (0 : K →₀ ℕ).toMultiset.sort = [] := by simp
          rw [hz, List.nil_append, ih ls hls]
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            simp only [mergeMask, List.map_cons, List.flatMap_cons]
            exact congrArg (x.2.2.1.toMultiset.sort ++ ·) (ih ls' hls.2)

    have hmerge_maskOf : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (∀ x ∈ ls, ¬ (x.2.1.val = 0 ∧ x.2.2.1 = 0)) →
        maskOf (mergeMask ms ls) = ms := by
      intro ms
      induction ms with
      | nil => intro ls _ _; rfl
      | cons m0 ms ih =>
        intro ls hls hne
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, maskOf, List.map_cons, true_and, ite_true]
          exact congrArg (List.cons (a, some l₂)) (ih ls hls hne)
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            have hx := hne x List.mem_cons_self
            simp only [mergeMask, maskOf, List.map_cons]
            rw [ite_eq_right hx]
            exact congrArg (List.cons (a, none))
              (ih ls' hls.2 (fun y hy => hne y (List.mem_cons_of_mem x hy)))

    have hmerge_prod : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        (∀ x ∈ ls, ¬ (x.2.1.val = 0 ∧ x.2.2.1 = 0)) →
        ((mergeMask ms ls).map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod =
          (ms.map fun x => match x.2 with
            | some l₂ => (c (o x.1)).coeff l₂
            | none => 1).prod *
          (ls.map fun x => (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod := by
      intro ms
      induction ms with
      | nil =>
        intro ls hls _
        have hnil : ls = [] := List.map_eq_nil_iff.mp hls
        subst hnil; simp [mergeMask]
      | cons m0 ms ih =>
        intro ls hls hne
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at hls
          simp only [mergeMask, List.map_cons, List.prod_cons]
          rw [hbulk_repr (0, l₂) 0 a, dite_eq_left D.zero_mem, ite_eq_left ⟨rfl, rfl⟩, ih ls hls hne]
          ring
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at hls
          cases ls with
          | nil => simp at hls
          | cons x ls' =>
            simp only [List.map_cons, List.cons.injEq] at hls
            have hx := hne x List.mem_cons_self
            simp only [mergeMask, List.map_cons, List.prod_cons]
            rw [hbulk_repr (x.2.1.val, x.2.2.2) x.2.2.1 a, dite_eq_left x.2.1.property, ite_eq_right hx,
              ← hls.1, ih ls' hls.2 (fun y hy => hne y (List.mem_cons_of_mem x hy))]
            ring

    have hmerge_inj : ∀ (ms : List (Fin (Fintype.card J) × Option ℤ))
        (ls₁ ls₂ : List (K × (↥D × (K →₀ ℕ) × ℤ))),
        ls₁.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        ls₂.map Prod.fst = (ms.filter fun x => x.2.isNone).map (fun x => ι (o x.1)) →
        mergeMask ms ls₁ = mergeMask ms ls₂ → ls₁ = ls₂ := by
      intro ms
      induction ms with
      | nil =>
        intro ls₁ ls₂ h₁ h₂ _
        rw [List.map_eq_nil_iff.mp h₁, List.map_eq_nil_iff.mp h₂]
      | cons m0 ms ih =>
        intro ls₁ ls₂ h₁ h₂ heq
        rcases m0 with ⟨a, o0⟩
        cases o0 with
        | some l₂ =>
          simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ite_false] at h₁ h₂
          simp only [mergeMask, List.cons.injEq] at heq
          exact ih ls₁ ls₂ h₁ h₂ heq.2
        | none =>
          simp only [List.filter_cons, Option.isNone_none, ite_true, List.map_cons] at h₁ h₂
          cases ls₁ with
          | nil => simp at h₁
          | cons x₁ ls₁' =>
            cases ls₂ with
            | nil => simp at h₂
            | cons x₂ ls₂' =>
              simp only [List.map_cons, List.cons.injEq] at h₁ h₂
              simp only [mergeMask, List.cons.injEq, Prod.mk.injEq] at heq
              have hx : x₁ = x₂ := by
                rcases x₁ with ⟨k₁, d₁, m₁, z₁⟩
                rcases x₂ with ⟨k₂, d₂, m₂, z₂⟩
                dsimp only at h₁ h₂ heq
                have hk : k₁ = k₂ := h₁.1.trans h₂.1.symm
                have hd : d₁ = d₂ := Subtype.ext (congrArg (fun p : S => p.1.1) heq.1.2)
                have hz : z₁ = z₂ := congrArg (fun p : S => p.1.2) heq.1.2
                have hm : m₁ = m₂ := congrArg (fun p : S => p.2) heq.1.2
                subst hk hd hz hm; rfl
              rw [hx, ih ls₁' ls₂' h₁.2 h₂.2 heq.2]

    have hmerge_roundtrip : ∀ (factors : List (Fin (Fintype.card J) × S))
        (hmem : ∀ x ∈ factors, x.2.1.1 ∈ D),
        let dOf : Fin (Fintype.card J) × S → D := fun x =>
          if h : x.2.1.1 ∈ D then ⟨x.2.1.1, h⟩ else 0
        let varList := (factors.filter fun x => !(decide (x.2.1.1 = 0 ∧ x.2.2 = 0))).map
          fun x => (ι (o x.1), (dOf x, x.2.2, x.2.1.2))
        mergeMask (maskOf factors) varList = factors := by
      intro factors
      induction factors with
      | nil =>
        intro _ dOf varList
        simp only [maskOf, varList, List.map_nil, List.filter_nil, mergeMask]
      | cons x xs ih =>
        intro hmem dOf varList
        have hxD : x.2.1.1 ∈ D := hmem x List.mem_cons_self
        have hxsD : ∀ y ∈ xs, y.2.1.1 ∈ D := fun y hy => hmem y (List.mem_cons_of_mem x hy)
        by_cases hx0 : x.2.1.1 = 0 ∧ x.2.2 = 0
        · dsimp only [maskOf, varList]
          simp only [List.map_cons, List.filter_cons, decide_eq_true hx0, Bool.not_true,
            Bool.false_eq_true, ite_false]
          rw [ite_eq_left hx0]
          simp only [mergeMask]
          have hx_eq : (x.1, ((0, x.2.1.2), (0 : K →₀ ℕ))) = x := by
            rcases x with ⟨xa, ⟨xl1, xl2⟩, xm⟩
            dsimp only at hx0
            rw [hx0.1, hx0.2]
          rw [hx_eq]
          exact congrArg (List.cons x) (ih hxsD)
        · dsimp only [maskOf, varList]
          simp only [List.map_cons, List.filter_cons, decide_eq_false hx0, Bool.not_false,
            ite_true]
          rw [ite_eq_right hx0]
          simp only [mergeMask]
          have hdOfx : (dOf x).val = x.2.1.1 := by
            dsimp only [dOf]
            rw [dite_eq_left hxD]
          rw [hdOfx]
          exact congrArg (List.cons x) (ih hxsD)

    have hno_odd_over : ∀ {m' : K →₀ ℕ}, TauCeti.OddSquarefree p m' →
        ¬ (∃ k0, Odd (degree k0) ∧ 1 < m' k0) := by
      intro m' hm'
      rintro ⟨k0, hkodd, hkgt⟩
      have hpk : p k0 = 1 := (hp k0).mp hkodd
      have hle := (TauCeti.oddSquarefree_iff.mp hm') k0 hpk
      omega

    let v0 : S := ((0, 0), 0)
    let rawTuple : List (K × (↥D × (K →₀ ℕ) × ℤ)) → T :=
      fun l => (β, 0, o.symm j, v0, mergeMask mask l)
    let P : List (K × (↥D × (K →₀ ℕ) × ℤ)) → Prop := fun l =>
      TauCeti.OddSquarefree p m ∧
        l.map Prod.fst = q.2.toMultiset.sort ∧
        q.1 + (l.map fun x => x.2.1).sum = d ∧
        (l.map fun x => x.2.2.1).sum = m ∧
        (l.map fun x => x.2.2.2).sum = k - r ∧
        ∀ x ∈ l, (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0
    let A := {l : List (K × (↥D × (K →₀ ℕ) × ℤ)) // P l}
    let embA : A → T := fun a => rawTuple a.val
    let Wβ := {t : {t : {t : T // key t = q} // exp₂ t = r} // data t = s}
    let point : Wβ → T := fun t => t.val.val.val
    let g : T → ℂ := fun t =>
      if key t = q ∧
          (exponent t.1).2 + ((maskOf t.2.2.2.2).map fun x => x.2.getD 0).sum = r ∧
          (t.1, maskOf t.2.2.2.2) = s
      then b.repr (term t) i else 0

    have hpoint_inj : Function.Injective point := fun _ _ h =>
      Subtype.ext (Subtype.ext (Subtype.ext h))

    have hL0 : b.repr (∑ᶠ t : Wβ, term (point t)) i = ∑ᶠ t : Wβ, b.repr (term (point t)) i := by
      let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
        (Finsupp.lapply i).comp b.repr.toLinearMap
      change coord (∑ᶠ t : Wβ, term (point t)) = ∑ᶠ t : Wβ, coord (term (point t))
      exact map_finsum coord (ht.preimage hpoint_inj.injOn)

    have hL1 : b.repr (∑ᶠ t : Wβ, term (point t)) i = ∑ᶠ t : T, g t := by
      have hg_point : ∀ a : Wβ, g (point a) = b.repr (term (point a)) i := by
        intro a
        dsimp only [g]
        rw [ite_eq_left ⟨a.val.val.property, a.val.property, a.property⟩]
      have hzero : ∀ t : T, t ∉ Set.range point → g t = 0 := by
        intro t htnot
        by_contra hne
        by_cases hcond : key t = q ∧
            (exponent t.1).2 + ((maskOf t.2.2.2.2).map fun x => x.2.getD 0).sum = r ∧
            (t.1, maskOf t.2.2.2.2) = s
        · exact htnot ⟨⟨⟨⟨t, hcond.1⟩, hcond.2.1⟩, hcond.2.2⟩, rfl⟩
        · exact hne (by dsimp only [g]; rw [ite_eq_right hcond])
      calc b.repr (∑ᶠ t : Wβ, term (point t)) i
          = ∑ᶠ t : Wβ, b.repr (term (point t)) i := hL0
        _ = ∑ᶠ t : Wβ, g (point t) := finsum_congr fun a => (hg_point a).symm
        _ = ∑ᶠ t : T, g t := TauCeti.finsum_comp_eq_of_injective hpoint_inj g hzero

    have he_inj : Function.Injective embA := by
      intro a₁ a₂ heq
      apply Subtype.ext
      have hfac : mergeMask mask a₁.val = mergeMask mask a₂.val :=
        congrArg (fun t : T => t.2.2.2.2) heq
      exact hmerge_inj mask a₁.val a₂.val
        (a₁.property.2.1.trans hfilt_s.symm) (a₂.property.2.1.trans hfilt_s.symm) hfac

    have hrange_e : ∀ t : T, g t ≠ 0 → ∃ a : A, embA a = t := by
      rintro ⟨βt, kNat, aRaw, ⟨vL, vM⟩, factors⟩ htne
      have hcond : key (βt, kNat, aRaw, (vL, vM), factors) = q ∧
          (exponent βt).2 + ((maskOf factors).map fun x => x.2.getD 0).sum = r ∧
          (βt, maskOf factors) = s := by
        by_contra hnot
        apply htne
        dsimp only [g]; rw [ite_eq_right hnot]
      obtain ⟨hk, he2, hdata⟩ := hcond
      have hβt : βt = β := congrArg Prod.fst hdata
      have hmask_eq : maskOf factors = mask := congrArg Prod.snd hdata
      have hterm_ne : term (βt, kNat, aRaw, (vL, vM), factors) ≠ 0 := by
        intro h0
        apply htne
        dsimp only [g]
        rw [ite_eq_left ⟨hk, he2, hdata⟩, h0, map_zero, Finsupp.zero_apply]
      let blocks : List S := (vL, vM) :: factors.map Prod.snd
      have hguard_false : ¬ (exponent βt + (blocks.map Prod.fst).sum ≠ (d.val, k) ∨
          (blocks.map Prod.snd).sum ≠ m ∨ (kNat : ℤ) < -1 ∨
          ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ k0, Odd (degree k0) ∧ 1 < m k0)) := by
        intro hg
        apply hterm_ne
        dsimp only [term]; rw [ordinaryFourierSolutionRawTerm_def]; dsimp only; rw [ite_eq_left hg]
      have hcoeff :
          b'.repr (((if vL = 0 ∧ vM = 0 then Polynomial.C (b j) else 0)).coeff kNat) aRaw *
            (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 := by
        intro h0
        apply hterm_ne
        dsimp only [term]; rw [ordinaryFourierSolutionRawTerm_def]; dsimp only
        rw [ite_eq_right hguard_false, h0, mul_zero, zero_smul]
      have hf1 := left_ne_zero_of_mul hcoeff
      have hprod := right_ne_zero_of_mul hcoeff
      have hvcond : vL = 0 ∧ vM = 0 ∧ kNat = 0 ∧ o aRaw = j := by
        by_contra hnot
        apply hf1
        rw [hconst vL vM aRaw kNat, ite_eq_right hnot]
      obtain ⟨hvL, hvM, hkNat, hoa⟩ := hvcond
      have haeq : aRaw = o.symm j := by
        calc aRaw = o.symm (o aRaw) := (o.symm_apply_apply aRaw).symm
          _ = o.symm j := by rw [hoa]
      push Not at hguard_false
      obtain ⟨hexp_guard, hsum_guard, -, hpairFin, hno_odd⟩ := hguard_false
      have hfac_ne : ∀ x ∈ factors, b'.repr (bulk x.2.1 x.2.2) x.1 ≠ 0 := by
        intro x hx h0
        apply hprod
        exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, h0⟩)
      have hmemD : ∀ x ∈ factors, x.2.1.1 ∈ D := by
        intro x hx
        by_contra hnot
        apply hfac_ne x hx
        rw [hbulk_repr, dite_eq_right hnot]
      let dOf : Fin (Fintype.card J) × S → D := fun x =>
        if h : x.2.1.1 ∈ D then ⟨x.2.1.1, h⟩ else 0
      let l : List (K × (↥D × (K →₀ ℕ) × ℤ)) :=
        (factors.filter fun x => !(decide (x.2.1.1 = 0 ∧ x.2.2 = 0))).map
          fun x => (ι (o x.1), (dOf x, x.2.2, x.2.1.2))
      have hround : mergeMask mask l = factors := by
        rw [← hmask_eq]
        exact hmerge_roundtrip factors hmemD
      have hl_label : l.map Prod.fst = q.2.toMultiset.sort := by
        have hfilt_gen : ∀ (facs : List (Fin (Fintype.card J) × S)),
            ((facs.filter fun x => !(decide (x.2.1.1 = 0 ∧ x.2.2 = 0))).map
              fun x => (ι (o x.1), (dOf x, x.2.2, x.2.1.2))).map Prod.fst =
            ((maskOf facs).filter fun x => x.2.isNone).map fun x => ι (o x.1) := by
          intro facs
          induction facs with
          | nil => rfl
          | cons x xs ih =>
            dsimp only [maskOf]
            by_cases hx0 : x.2.1.1 = 0 ∧ x.2.2 = 0
            · simp only [List.filter_cons, decide_eq_true hx0, Bool.not_true,
                Bool.false_eq_true, ite_false, List.map_cons, ite_eq_left hx0, Option.isNone_some]
              exact ih
            · simp only [List.filter_cons, decide_eq_false hx0, Bool.not_false,
                ite_true, List.map_cons, ite_eq_right hx0, Option.isNone_none]
              exact congrArg (List.cons (ι (o x.1))) ih
        rw [hfilt_gen factors, hmask_eq, hfilt_s]
      have hl_label_ms : l.map Prod.fst =
          (mask.filter fun x => x.2.isNone).map fun x => ι (o x.1) :=
        hl_label.trans hfilt_s.symm
      have hSQ : TauCeti.OddSquarefree p m :=
        TauCeti.oddSquarefree_iff.mpr fun k0 hpk => hno_odd k0 ((hp k0).mpr hpk)
      have hblocks_fst : (blocks.map Prod.fst).sum =
          (((l.map fun x => x.2.1).sum : D).val,
            (mask.map fun x => x.2.getD 0).sum + (l.map fun x => x.2.2.2).sum) := by
        dsimp only [blocks]
        rw [List.map_cons, List.sum_cons, hvL, zero_add, ← hround]
        exact hmerge_fst_sum mask l hl_label_ms
      have hblocks_snd : (blocks.map Prod.snd).sum = (l.map fun x => x.2.2.1).sum := by
        dsimp only [blocks]
        rw [List.map_cons, List.sum_cons, hvM, zero_add, ← hround]
        exact hmerge_snd_sum mask l hl_label_ms
      rw [hβt, hblocks_fst] at hexp_guard
      have hd_l : q.1 + (l.map fun x => x.2.1).sum = d := by
        apply Subtype.ext
        have h1 := congrArg Prod.fst hexp_guard
        change q.1.val + ((l.map fun x => x.2.1).sum : D).val = d.val
        rw [← hβ1]
        exact h1
      have hk_l : (l.map fun x => x.2.2.2).sum = k - r := by
        have h2 : (exponent β).2 + ((mask.map fun x => x.2.getD 0).sum +
            (l.map fun x => x.2.2.2).sum) = k := congrArg Prod.snd hexp_guard
        dsimp only [β, mask] at h2
        omega
      have hm_l : (l.map fun x => x.2.2.1).sum = m := by
        rw [← hblocks_snd]
        exact hsum_guard
      have hl_nz : ∀ y ∈ l, (((f y.1).coeff y.2.1).coeff y.2.2.1).coeff y.2.2.2 ≠ 0 := by
        intro y hy
        obtain ⟨x, hx_filt, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hx_mem, hx_not0⟩ := List.mem_filter.mp hx_filt
        have hnot0 : ¬ (x.2.1.1 = 0 ∧ x.2.2 = 0) := by
          intro hc
          simp [hc] at hx_not0
        have hne := hfac_ne x hx_mem
        rw [hbulk_repr, dite_eq_left (hmemD x hx_mem), ite_eq_right hnot0] at hne
        have hdOfx : dOf x = ⟨x.2.1.1, hmemD x hx_mem⟩ := by
          dsimp only [dOf]; rw [dite_eq_left (hmemD x hx_mem)]
        dsimp only
        rw [hdOfx]
        exact hne
      have hPl : P l := ⟨hSQ, hl_label, hd_l, hm_l, hk_l, hl_nz⟩
      refine ⟨⟨l, hPl⟩, ?_⟩
      dsimp only [embA, rawTuple, v0]
      rw [hβt, hkNat, haeq, hvL, hvM, hround]
      rfl

    have hL2 : ∑ᶠ t : T, g t = ∑ᶠ a : A, g (embA a) := by
      have hzero : ∀ t : T, t ∉ Set.range embA → g t = 0 := by
        intro t htnot
        by_contra hne
        exact htnot (hrange_e t hne)
      exact (TauCeti.finsum_comp_eq_of_injective he_inj g hzero).symm

    have hterm_at : ∀ a : A, g (embA a) = C s * W a.val := by
      rintro ⟨l, hPl⟩
      obtain ⟨hSQ, hlabel, hd', hm', hk', hnz⟩ := hPl
      have hlabel_ms : l.map Prod.fst =
          (mask.filter fun x => x.2.isNone).map fun x => ι (o x.1) :=
        hlabel.trans hfilt_s.symm
      have hne0 : ∀ x ∈ l, ¬ (x.2.1.val = 0 ∧ x.2.2.1 = 0) := by
        intro x hx ⟨hd0, hm0⟩
        apply hnz x hx
        have hd0' : x.2.1 = 0 := Subtype.ext hd0
        rw [hd0', hm0, hf0, HahnSeries.coeff_zero]
      have hmask_merge : maskOf (mergeMask mask l) = mask :=
        hmerge_maskOf mask l hlabel_ms hne0
      have hkey_t : key (rawTuple l) = q := by
        refine Prod.ext (Subtype.ext hβ1) ?_
        dsimp only [key, rawTuple]
        rw [hmask_merge, hfilt_s, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
      have hexp2_t : (exponent (rawTuple l).1).2 +
          ((maskOf (rawTuple l).2.2.2.2).map fun x => x.2.getD 0).sum = r := by
        dsimp only [rawTuple]
        rw [hmask_merge]
        exact hβ2
      have hdata_t : ((rawTuple l).1, maskOf (rawTuple l).2.2.2.2) = s := by
        dsimp only [rawTuple]
        rw [hmask_merge]
      have hgval : g (rawTuple l) = b.repr (term (rawTuple l)) i := by
        dsimp only [g]
        rw [ite_eq_left ⟨hkey_t, hexp2_t, hdata_t⟩]
      rw [show embA ⟨l, ⟨hSQ, hlabel, hd', hm', hk', hnz⟩⟩ = rawTuple l from rfl, hgval]
      let blocks : List S := v0 :: (mergeMask mask l).map Prod.snd
      have hblocks_fst : (blocks.map Prod.fst).sum =
          (((l.map fun x => x.2.1).sum : D).val,
            (mask.map fun x => x.2.getD 0).sum + (l.map fun x => x.2.2.2).sum) := by
        dsimp only [blocks, v0]
        rw [List.map_cons, List.sum_cons]
        change (0 : Λ × ℤ) + (((mergeMask mask l).map Prod.snd).map Prod.fst).sum = _
        rw [zero_add]
        exact hmerge_fst_sum mask l hlabel_ms
      have hblocks_snd : (blocks.map Prod.snd).sum = m := by
        dsimp only [blocks, v0]
        rw [List.map_cons, List.sum_cons, zero_add, hmerge_snd_sum mask l hlabel_ms, hm']
      have hfirst_guard : exponent β + (blocks.map Prod.fst).sum = (d.val, k) := by
        rw [hblocks_fst]
        apply Prod.ext
        · change (exponent β).1 + ((l.map fun x => x.2.1).sum : D).val = d.val
          rw [hβ1]
          exact congrArg Subtype.val hd'
        · change (exponent β).2 + ((mask.map fun x => x.2.getD 0).sum +
            (l.map fun x => x.2.2.2).sum) = k
          dsimp only [β, mask]
          omega
      have hpair_raw : ((mergeMask mask l).map Prod.fst).Pairwise (· ≤ ·) := by
        rw [hmerge_fst mask l hlabel_ms]
        exact hpw_s
      have hguard_false : ¬ (exponent β + (blocks.map Prod.fst).sum ≠ (d.val, k) ∨
          (blocks.map Prod.snd).sum ≠ m ∨ ((0 : ℕ) : ℤ) < -1 ∨
          ¬ ((mergeMask mask l).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ k0, Odd (degree k0) ∧ 1 < m k0)) := by
        rintro (h1 | h2 | h3 | h4 | h5)
        · exact h1 hfirst_guard
        · exact h2 hblocks_snd
        · norm_num at h3
        · exact h4 hpair_raw
        · exact hno_odd_over hSQ h5
      have hword : blocks.flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) =
          l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·) := by
        dsimp only [blocks, v0]
        rw [List.flatMap_cons]
        have hz : (0 : K →₀ ℕ).toMultiset.sort = [] := by simp
        rw [hz, List.nil_append]
        exact hmerge_word mask l hlabel_ms
      have hfirst_coeff : b'.repr (((if v0.1 = 0 ∧ v0.2 = 0 then Polynomial.C (b j) else 0)).coeff 0)
          (o.symm j) = 1 := by
        rw [hconst, ite_eq_left ⟨rfl, rfl, rfl, o.apply_symm_apply j⟩]
      have hbj : b' (o.symm j) = b j := by
        dsimp only [b']
        rw [Module.Basis.reindex_apply, Equiv.symm_symm, o.apply_symm_apply]
      have hterm_coord : b.repr (term (rawTuple l)) i =
          ((bulkKoszulSign degree (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
          character β *
          ((mask.map fun x => match x.2 with
            | some l₂ => (c (o x.1)).coeff l₂
            | none => 1).prod *
          (l.map fun x => (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod) *
          b.repr (genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β
            ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1) i := by
        dsimp only [term, rawTuple]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_right hguard_false, hword, hfirst_coeff, one_mul,
          hmerge_prod mask l hlabel_ms hne0, hmerge_fst mask l hlabel_ms, hbj]
        have htoNat : (((0 : ℕ) : ℤ) - (-1)).toNat = 1 := by norm_num
        rw [htoNat, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rfl
      have hCs : C s = character β *
          (mask.map fun x => match x.2 with
            | some l₂ => (c (o x.1)).coeff l₂
            | none => 1).prod *
          b.repr (genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β
            ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1) i := by
        dsimp only [C]
        rw [ite_eq_left ⟨hβ1, hβ2, hpw_s, hfilt_s⟩]
      have hWl : W l = ((bulkKoszulSign degree
          (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
          (l.map fun x => (((f x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod := by
        dsimp only [W]
        rw [ite_eq_left ⟨hSQ, hlabel, hd', hm', hk', hnz⟩]
      rw [hterm_coord, hCs, hWl]
      ring

    have hL4 : ∑ᶠ a : A, C s * W a.val = C s * ∑ᶠ l, W l := by
      have hsub : ∑ᶠ a : A, W a.val = ∑ᶠ l, W l := by
        have hval_inj : Function.Injective (fun a : A => a.val) := fun _ _ h => Subtype.ext h
        have hzero : ∀ x : List (K × (↥D × (K →₀ ℕ) × ℤ)),
            x ∉ Set.range (fun a : A => a.val) → W x = 0 := by
          intro x hx
          have hnotP : ¬ P x := fun hPx => hx ⟨⟨x, hPx⟩, rfl⟩
          dsimp only [W]; rw [ite_eq_right hnotP]
        exact TauCeti.finsum_comp_eq_of_injective hval_inj W hzero
      rw [← hsub]
      exact (mul_finsum (fun a : A => W a.val) (C s)).symm

    have hmain : b.repr (∑ᶠ t : Wβ, term (point t)) i = C s * ∑ᶠ l, W l := by
      rw [hL1, hL2]
      calc ∑ᶠ a : A, g (embA a) = ∑ᶠ a : A, C s * W a.val := finsum_congr hterm_at
        _ = C s * ∑ᶠ l, W l := hL4

    have hsign : (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C s * (∑ᶠ l, W l)) =
        C s * (∑ᶠ l, W l) := by
      by_cases hsum : (∑ᶠ l, W l) = 0
      · rw [hsum]; ring
      · have hex : ∃ l, W l ≠ 0 := by
          by_contra hall; push Not at hall
          exact hsum (finsum_eq_zero_of_forall_eq_zero hall)
        obtain ⟨l, hl⟩ := hex
        have hPl : P l := by
          by_contra hnot; apply hl; dsimp only [W]; rw [ite_eq_right hnot]
        obtain ⟨-, hlabel, -, hm', -, hnz⟩ := hPl
        have hpar := firstFiber_parity p (l.map fun x => (x.1, x.2.2.1)) (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hcm : ((f y.1).coeff y.2.1).coeff y.2.2.1 ≠ 0 :=
            fun h0 => hnz y hy (by rw [h0]; simp)
          exact hfpar y.1 y.2.1 y.2.2.1 hcm)
        have hlab_fs : (((l.map Prod.fst : List K) : Multiset K).toFinsupp) = q.2 := by
          rw [hlabel]; simp
        have hsnd_eq : (List.map Prod.snd (List.map (fun x => (x.1, x.2.2.1)) l)).sum = m := by
          rw [List.map_map]; exact hm'
        have hfst_eq : Multiset.toFinsupp
            (↑(List.map Prod.fst (List.map (fun x => (x.1, x.2.2.1)) l)) : Multiset K) = q.2 := by
          have hmaps : List.map Prod.fst (List.map (fun x => (x.1, x.2.2.1)) l) =
              l.map Prod.fst := by rw [List.map_map]; rfl
          rw [hmaps]; exact hlab_fs
        rw [hsnd_eq, hfst_eq] at hpar
        have hmod : (TauCeti.oddDegree p m) % 2 = (TauCeti.oddDegree p q.2) % 2 :=
          (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hpar
        have heven : Even ((TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) * δ i) := by
          obtain ⟨t, ht⟩ : Even (TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) := by
            rw [Nat.even_iff]; omega
          exact ⟨t * δ i, by rw [ht]; ring⟩
        have hsign_one : (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) = 1 := by
          rw [← pow_add, show TauCeti.oddDegree p m * δ i + TauCeti.oddDegree p q.2 * δ i =
            (TauCeti.oddDegree p m + TauCeti.oddDegree p q.2) * δ i by ring]
          exact Even.neg_one_pow heven
        calc (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * C s * (∑ᶠ l, W l))
            = ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
                (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i)) * (C s * (∑ᶠ l, W l)) := by ring
          _ = 1 * (C s * (∑ᶠ l, W l)) := by rw [hsign_one]
          _ = C s * (∑ᶠ l, W l) := by ring
    exact hmain.trans hsign.symm
  · have hC0 : C s = 0 := by dsimp only [C]; rw [ite_eq_right hcond_s]
    have hall0 : ∀ t : {t // data t = s}, term t.val.val.val = 0 := by
      intro t
      by_contra hne
      apply hcond_s
      have hdata_t : (t.val.val.val.1, maskOf t.val.val.val.2.2.2.2) = s := t.property
      have hβ_eq : t.val.val.val.1 = s.1 := congrArg Prod.fst hdata_t
      have hm_eq : maskOf t.val.val.val.2.2.2.2 = s.2 := congrArg Prod.snd hdata_t
      have hk_t : key t.val.val.val = q := t.val.val.property
      have hβ1 : (exponent s.1).1 = q.1.val := by
        rw [← hβ_eq]
        exact congrArg Subtype.val (congrArg Prod.fst hk_t)
      have hβ2 : (exponent s.1).2 + (s.2.map fun x => x.2.getD 0).sum = r := by
        rw [← hβ_eq, ← hm_eq]
        exact t.val.property
      have hpw_fac : (t.val.val.val.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) := by
        by_contra hnpw
        apply hne
        dsimp only [term]; rw [ordinaryFourierSolutionRawTerm_def]; dsimp only
        rw [ite_eq_left (by right; right; right; left; exact hnpw)]
      have hpw_s : (s.2.map Prod.fst).Pairwise (· ≤ ·) := by
        rw [← hm_eq, hmaskOf_fst]; exact hpw_fac
      have hpw_filt : ((s.2.filter fun x => x.2.isNone).map fun x => ι (o x.1)).Pairwise (· ≤ ·) := by
        have hf_pw : (s.2.filter fun x => x.2.isNone).Pairwise (fun x y => x.1 ≤ y.1) :=
          (List.pairwise_map.mp hpw_s).filter _
        rw [List.pairwise_map]
        exact hf_pw.imp (fun h => (hιo _ _).mp h)
      have hfs_s : (((s.2.filter fun x => x.2.isNone).map fun x => ι (o x.1) :
          Multiset K).toFinsupp) = q.2 := by
        rw [← hm_eq]
        exact congrArg Prod.snd hk_t
      exact ⟨hβ1, hβ2, hpw_s, hsorted_eq _ hpw_filt hfs_s⟩
    rw [finsum_eq_zero_of_forall_eq_zero hall0, map_zero, Finsupp.zero_apply, hC0]
    ring

end HodgeAtoms
