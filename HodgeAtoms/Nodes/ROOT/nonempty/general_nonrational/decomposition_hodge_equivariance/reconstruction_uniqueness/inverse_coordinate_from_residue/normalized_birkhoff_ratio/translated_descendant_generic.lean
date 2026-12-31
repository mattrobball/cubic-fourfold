module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort

import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.piece.api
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

/-- At a translated generic bulk point `gen (ι a) + emb (c a)` and a fixed curve class, bulk
monomial, and Laurent exponent, the `z⁻¹` matrix entry of the descendant fundamental solution is
given (up to the output parity sign) by a finitely supported sum over pairs `(β, mask)` recording
the curve class and the ordered mask of constant shifts (`some l₂`) and variable slots (`none`). -/
theorem translatedDescendant_firstFiber_generic
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (ι : J → K) (hι : Function.Injective ι)
    (hδ : ∀ a, (δ a : ZMod 2) = p (ι a))
    (o : Fin (Fintype.card J) ≃ J) (hιo : ∀ a b, a ≤ b ↔ ι (o a) ≤ ι (o b))
    (c : J → LaurentSeries ℂ)
    (M : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (ι a)) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M)
    (i j : J)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hB : OrdinaryFundamentalSolutionInputs Y B cor)
    (q : D × (K →₀ ℕ)) (r : ℤ) :
    let b' := b.reindex o.symm
    let odd (a : Fin (Fintype.card J)) := decide (δ (o a) % 2 = 1)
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
    (Function.support C).Finite ∧
    (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * (∑ᶠ s, C s) =
      ((((M i j).coeff q.1).coeff q.2).coeff r).coeff (-1) := by
  classical
  intro b' odd C
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM
  obtain ⟨δ', hb', heval⟩ := hM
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

  let u (a : J) : 𝒮(p,e,LaurentSeries ℂ) :=
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (ι a)) +
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p
        (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))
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
        ((((M k j).coeff ⟨l.1, h⟩).coeff n).coeff l.2).coeff z) • b k
    else 0
  let term := ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor bulk v
    (q.1.val, r) q.2 (-1)
  let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp b.repr.toLinearMap

  have hbo : ∀ a, ∃ x, b' a = DirectSum.of _ ((δ ∘ o) a) x := by
    intro a
    dsimp only [b']
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hb (o a)

  obtain ⟨hfinT, hval⟩ := ht (Fintype.card J) b' (δ ∘ o) hbo (q.1.val, r) q.2 (-1)
  change out (q.1.val, r) q.2 (-1) = ∑ᶠ t, term t at hval

  have hbulk (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card J)) :
      b'.repr (bulk l n) a =
        if l = 0 ∧ n = Finsupp.single (ι (o a)) 1 then (1 : ℂ)
        else if l.1 = 0 ∧ n = 0 then (c (o a)).coeff l.2
        else 0 := by
    have hb'_repr : b'.repr (bulk l n) a = b.repr (bulk l n) (o a) := by
      dsimp only [b']
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    rw [hb'_repr]
    by_cases hD : l.1 ∈ D
    · dsimp only [bulk]
      rw [dite_eq_left hD]
      have hrepr_sum (g : J → ℂ) : b.repr (∑ x, g x • b x) (o a) = g (o a) := by
        rw [map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      rw [hrepr_sum]
      dsimp only [u]
      by_cases hl1 : l.1 = 0
      · have hd0 : (⟨l.1, hD⟩ : D) = 0 := Subtype.ext hl1
        rw [hd0, TauCeti.NovikovSeries.coeff_add, TauCeti.NovikovSeries.coeff_single_same,
          TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_add,
          HahnSeries.coeff_add]
        by_cases hn1 : n = Finsupp.single (ι (o a)) 1
        · have hn0 : n ≠ 0 := by rw [hn1]; exact Finsupp.single_ne_zero.mpr one_ne_zero
          rw [hn1, TauCeti.SuperMvPowerSeries.coeff_X_same,
            TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
            HahnSeries.coeff_zero, add_zero, HahnSeries.coeff_one]
          by_cases hl2 : l.2 = 0
          · have hl0 : l = 0 := Prod.ext hl1 hl2
            rw [ite_eq_left hl2, ite_eq_left ⟨hl0, rfl⟩]
          · have hl0 : l ≠ 0 := fun h => hl2 (congrArg Prod.snd h)
            rw [ite_eq_right hl2, ite_eq_right (fun h => hl0 h.1),
              ite_eq_right (fun h => hn0 (hn1.trans h.2))]
        · rw [TauCeti.SuperMvPowerSeries.coeff_X_ne hn1, HahnSeries.coeff_zero, zero_add]
          by_cases hn0 : n = 0
          · subst hn0
            rw [TauCeti.SuperMvPowerSeries.coeff_zero_C, ite_eq_right (fun h => hn1 h.2),
              ite_eq_left ⟨hl1, rfl⟩]
          · rw [TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hn0, HahnSeries.coeff_zero,
              ite_eq_right (fun h => hn1 h.2), ite_eq_right (fun h => hn0 h.2)]
      · have hdne : (⟨l.1, hD⟩ : D) ≠ 0 := fun h => hl1 (congrArg Subtype.val h)
        rw [TauCeti.NovikovSeries.coeff_add, TauCeti.NovikovSeries.coeff_single_of_ne hdne,
          TauCeti.NovikovSeries.coeff_single_of_ne hdne, add_zero,
          TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
          ite_eq_right (fun h => hl1 (congrArg Prod.fst h.1)), ite_eq_right (fun h => hl1 h.1)]
    · dsimp only [bulk]
      rw [dite_eq_right hD, map_zero]
      have hl1 : l.1 ≠ 0 := fun h => hD (h ▸ D.zero_mem)
      rw [ite_eq_right (fun h => hl1 (congrArg Prod.fst h.1)), ite_eq_right (fun h => hl1 h.1)]
      rfl

  have hconst (l : Λ × ℤ) (n : K →₀ ℕ) (a : Fin (Fintype.card J)) (k : ℕ) :
      b'.repr ((v l n).coeff k) a =
        if l = 0 ∧ n = 0 ∧ k = 0 ∧ o a = j then (1 : ℂ) else 0 := by
    dsimp only [b', v]
    by_cases h : l = 0 ∧ n = 0
    · rw [ite_eq_left h, Polynomial.coeff_C]
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left rfl, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases ha : o a = j
        · rw [ite_eq_left ha.symm, ite_eq_left ⟨h.1, h.2, rfl, ha⟩]
        · rw [ite_eq_right (fun h' => ha h'.symm), ite_eq_right (fun h' => ha h'.2.2.2)]
      · rw [ite_eq_right hk, map_zero, Finsupp.zero_apply, ite_eq_right (fun h' => hk h'.2.2.1)]
    · rw [ite_eq_right h, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply,
        ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

  let S := (Λ × ℤ) × (K →₀ ℕ)
  let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card J) ×
    S × List (Fin (Fintype.card J) × S)
  let MData := effectiveNumericalCurveClasses Y.structureMap ×
    List (Fin (Fintype.card J) × Option ℤ)
  let mkFactor (x : Fin (Fintype.card J) × Option ℤ) : Fin (Fintype.card J) × S :=
    match x.2 with
    | some l₂ => (x.1, ((0, l₂), 0))
    | none => (x.1, ((0, 0), Finsupp.single (ι (o x.1)) 1))
  let φ (s : MData) : T := (s.1, 0, o.symm j, ((0 : Λ × ℤ), (0 : K →₀ ℕ)), s.2.map mkFactor)

  have hmkFactor_inj : Function.Injective mkFactor := by
    rintro ⟨a₁, o₁⟩ ⟨a₂, o₂⟩ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        have ha : a₁ = a₂ := congrArg Prod.fst h
        subst ha; rfl
      | some l₂ =>
        have hn : Finsupp.single (ι (o a₁)) (1 : ℕ) = 0 :=
          congrArg (fun x : Fin (Fintype.card J) × S => x.2.2) h
        exact absurd hn (Finsupp.single_ne_zero.mpr one_ne_zero)
    | some l₁ =>
      cases o₂ with
      | none =>
        have hn : (0 : K →₀ ℕ) = Finsupp.single (ι (o a₂)) (1 : ℕ) :=
          congrArg (fun x : Fin (Fintype.card J) × S => x.2.2) h
        exact absurd hn.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      | some l₂ =>
        have ha : a₁ = a₂ := congrArg Prod.fst h
        have hl : l₁ = l₂ := congrArg (fun x : Fin (Fintype.card J) × S => x.2.1.2) h
        subst ha hl; rfl

  have hφ_inj : Function.Injective φ := by
    rintro ⟨β₁, m₁⟩ ⟨β₂, m₂⟩ h
    have hβ : β₁ = β₂ := congrArg Prod.fst h
    have hm : m₁.map mkFactor = m₂.map mkFactor := congrArg (fun t : T => t.2.2.2.2) h
    exact Prod.ext hβ ((List.map_injective_iff.mpr hmkFactor_inj) hm)

  have hmk_fst_sum : ∀ (mask : List (Fin (Fintype.card J) × Option ℤ)),
      (((mask.map mkFactor).map Prod.snd).map Prod.fst).sum =
        (0, (mask.map fun x => x.2.getD 0).sum) := by
    intro mask
    induction mask with
    | nil => rfl
    | cons x ms ih =>
      rcases x with ⟨a, o_x⟩
      cases o_x with
      | none =>
        simp only [List.map_cons, List.sum_cons, Option.getD_none, zero_add] at ih ⊢
        change ((0 : Λ), (0 : ℤ)) + (((ms.map mkFactor).map Prod.snd).map Prod.fst).sum = _
        rw [ih]; exact Prod.ext (zero_add 0) (zero_add _)
      | some l₂ =>
        simp only [List.map_cons, List.sum_cons, Option.getD_some] at ih ⊢
        change ((0 : Λ), l₂) + (((ms.map mkFactor).map Prod.snd).map Prod.fst).sum = _
        rw [ih]; exact Prod.ext (zero_add 0) rfl

  have hmk_snd_sum : ∀ (mask : List (Fin (Fintype.card J) × Option ℤ)),
      (((mask.map mkFactor).map Prod.snd).map Prod.snd).sum =
        (((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)) : Multiset K).toFinsupp := by
    intro mask
    induction mask with
    | nil => simp
    | cons x ms ih =>
      rcases x with ⟨a, o_x⟩
      cases o_x with
      | none =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Option.isNone_none, ite_true] at ih ⊢
        change Finsupp.single (ι (o a)) 1 + (((ms.map mkFactor).map Prod.snd).map Prod.snd).sum = _
        rw [ih]
        have hcons : ((((ι (o a)) :: (ms.filter fun x => x.2.isNone).map fun x => ι (o x.1)) :
            List K) : Multiset K) =
            {ι (o a)} + (((ms.filter fun x => x.2.isNone).map fun x => ι (o x.1)) : Multiset K) := by
          rw [← Multiset.cons_coe, ← Multiset.singleton_add]
        rw [hcons, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      | some l₂ =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, Option.isNone_some,
          Bool.false_eq_true, ite_false] at ih ⊢
        change (0 : K →₀ ℕ) + (((ms.map mkFactor).map Prod.snd).map Prod.snd).sum = _
        rw [zero_add, ih]

  have hsingle_sort : ∀ x : K, (Finsupp.single x (1 : ℕ)).toMultiset.sort = [x] := by
    intro x
    rw [← Multiset.toFinsupp_singleton (a := x), Multiset.toFinsupp_toMultiset]
    simp

  have hmk_word : ∀ (mask : List (Fin (Fintype.card J) × Option ℤ)),
      (((mask.map mkFactor).map Prod.snd).flatMap fun x => x.2.toMultiset.sort) =
        (mask.filter fun x => x.2.isNone).map fun x => ι (o x.1) := by
    intro mask
    induction mask with
    | nil => simp
    | cons x ms ih =>
      rcases x with ⟨a, o_x⟩
      cases o_x with
      | none =>
        simp only [List.map_cons, List.flatMap_cons, List.filter_cons, Option.isNone_none, ite_true]
        change (Finsupp.single (ι (o a)) 1).toMultiset.sort ++ _ = _
        rw [hsingle_sort, ih, List.singleton_append]
      | some l₂ =>
        simp only [List.map_cons, List.flatMap_cons, List.filter_cons, Option.isNone_some,
          Bool.false_eq_true, ite_false]
        change (0 : K →₀ ℕ).toMultiset.sort ++ _ = _
        have hz : (0 : K →₀ ℕ).toMultiset.sort = [] := by simp
        rw [hz, List.nil_append, ih]

  have hmk_labels : ∀ (mask : List (Fin (Fintype.card J) × Option ℤ)),
      (mask.map mkFactor).map Prod.fst = mask.map Prod.fst := by
    intro mask
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨a, o_x⟩
    cases o_x <;> rfl

  have hmk_prod : ∀ (mask : List (Fin (Fintype.card J) × Option ℤ)),
      ((mask.map mkFactor).map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod =
        (mask.map fun x => match x.2 with
          | some l₂ => (c (o x.1)).coeff l₂
          | none => 1).prod := by
    intro mask
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨a, o_x⟩
    cases o_x with
    | none =>
      change b'.repr (bulk (0, 0) (Finsupp.single (ι (o a)) 1)) a = 1
      rw [hbulk, ite_eq_left ⟨rfl, rfl⟩]
    | some l₂ =>
      change b'.repr (bulk (0, l₂) 0) a = (c (o a)).coeff l₂
      rw [hbulk, ite_eq_right (fun h => (Finsupp.single_ne_zero.mpr one_ne_zero) h.2.symm),
        ite_eq_left ⟨rfl, rfl⟩]

  have hsorted_eq : ∀ (L : List K), L.Pairwise (· ≤ ·) → (L : Multiset K).toFinsupp = q.2 →
      L = q.2.toMultiset.sort := by
    intro L hpw hfs
    have hq' : q.2.toMultiset = (L : Multiset K) := by
      rw [← hfs, Multiset.toFinsupp_toMultiset]
    rw [hq', Multiset.coe_sort]
    exact (List.mergeSort_eq_self (r := fun a b : K => a ≤ b) hpw).symm

  have hG_zero : ∀ (β : effectiveNumericalCurveClasses Y.structureMap)
      (mask : List (Fin (Fintype.card J) × Option ℤ)),
      ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)) = q.2.toMultiset.sort →
      (∃ k0 : K, Odd (degree k0) ∧ 1 < q.2 k0) →
      genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β
        ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1 = 0 := by
    intro β mask hfilt ⟨k0, hkodd, hkgt⟩
    let powers : Fin (Fintype.card J) →₀ ℕ :=
      ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp)
    have hcount_q : ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)).count k0 = q.2 k0 := by
      rw [hfilt, ← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    have hmem_k0 : k0 ∈ (mask.filter fun x => x.2.isNone).map fun x => ι (o x.1) := by
      rw [← List.count_pos_iff]
      omega
    obtain ⟨x0, hx0, hιx0⟩ := List.mem_map.mp hmem_k0
    let a0 := x0.1
    have hcount_le : ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)).count (ι (o a0)) ≤
        (mask.map Prod.fst).count a0 := by
      have h1 : ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)).count (ι (o a0)) =
          ((mask.filter fun x => x.2.isNone).map Prod.fst).count a0 := by
        rw [show ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)) =
            ((mask.filter fun x => x.2.isNone).map Prod.fst).map (fun a => ι (o a)) from by
              rw [List.map_map]; rfl]
        exact List.count_map_of_injective _ (fun a => ι (o a)) (hι.comp o.injective) a0
      rw [h1]
      exact (List.Sublist.map Prod.fst (List.filter_sublist)).count_le a0
    have hpow_ge : 1 < powers a0 := by
      have hp_eq : powers a0 = (mask.map Prod.fst).count a0 := by
        dsimp only [powers]
        rw [Multiset.toFinsupp_apply, Multiset.coe_count]
      rw [hp_eq]
      rw [hιx0] at hcount_le
      omega
    have hmem_a0 : a0 ∈ powers.support := by
      rw [Finsupp.mem_support_iff]
      omega
    have hodd_a0 : odd a0 = true := by
      dsimp only [odd]
      have hp1 : p (ι (o a0)) = 1 := by
        rw [hιx0]
        exact (hp k0).mp hkodd
      have hδ1 : (δ (o a0) : ZMod 2) = 1 := (hδ (o a0)).trans hp1
      have hmod : δ (o a0) % 2 = 1 :=
        Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp hδ1)
      simp [hmod]
    have hdesc := descendantBulkCoefficient_of_repeated odd powers
      (fun word => cor β 0 ((b j) :: word.map b')) ⟨a0, hmem_a0, hodd_a0, hpow_ge⟩
    change genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β powers 1 = 0
    rw [show (1 : ℕ) = 0 + 1 from rfl, genusZeroFundamentalSolution_succ, hdesc, map_zero,
      smul_zero, ite_self]

  have hcanon : ∀ t : T, term t ≠ 0 → ∃ s : MData, t = φ s := by
    rintro ⟨β, kNat, aRaw, ⟨vL, vM⟩, factors⟩ ht0
    dsimp only [term] at ht0
    rw [ordinaryFourierSolutionRawTerm_def] at ht0
    dsimp only at ht0
    split_ifs at ht0 with hguard
    · exact absurd rfl ht0
    · have hcoeff :
          ((b'.repr ((v vL vM).coeff kNat)) aRaw) *
            (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 := by
        intro h0
        apply ht0
        rw [h0, mul_zero, zero_smul]
      have hf1 : (b'.repr ((v vL vM).coeff kNat)) aRaw ≠ 0 := left_ne_zero_of_mul hcoeff
      have hprod : (factors.map fun x => b'.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 :=
        right_ne_zero_of_mul hcoeff
      have hvcond : vL = 0 ∧ vM = 0 ∧ kNat = 0 ∧ o aRaw = j := by
        by_contra hnot
        apply hf1
        rw [hconst vL vM aRaw kNat, ite_eq_right hnot]
      obtain ⟨hvL, hvM, hkNat, hoa⟩ := hvcond
      have hfac_ne : ∀ x ∈ factors, b'.repr (bulk x.2.1 x.2.2) x.1 ≠ 0 := by
        intro x hx h0
        apply hprod
        exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by simp [h0]⟩)
      let mask : List (Fin (Fintype.card J) × Option ℤ) :=
        factors.map fun x => (x.1, if x.2.1.1 = 0 ∧ x.2.2 = 0 then some x.2.1.2 else none)
      have hfac_eq : mask.map mkFactor = factors := by
        dsimp only [mask]
        rw [List.map_map]
        have hcongr : List.map (mkFactor ∘ fun x : Fin (Fintype.card J) × S =>
            (x.1, if x.2.1.1 = 0 ∧ x.2.2 = 0 then some x.2.1.2 else none)) factors =
            List.map id factors := by
          refine List.map_congr_left fun x hx => ?_
          simp only [Function.comp_apply, id_eq]
          have hne := hfac_ne x hx
          rw [hbulk x.2.1 x.2.2 x.1] at hne
          by_cases h1 : x.2.1 = 0 ∧ x.2.2 = Finsupp.single (ι (o x.1)) 1
          · have hnot0 : ¬ (x.2.1.1 = 0 ∧ x.2.2 = 0) :=
              fun hc => (Finsupp.single_ne_zero.mpr one_ne_zero) (h1.2.symm.trans hc.2)
            rw [ite_eq_right hnot0]
            rcases x with ⟨xa, ⟨xl1, xl2⟩, xm⟩
            have hxl1 : xl1 = 0 := congrArg Prod.fst h1.1
            have hxl2 : xl2 = 0 := congrArg Prod.snd h1.1
            have hxm : xm = Finsupp.single (ι (o xa)) 1 := h1.2
            dsimp only [mkFactor]
            rw [hxl1, hxl2, hxm]
          · rw [ite_eq_right h1] at hne
            have h2 : x.2.1.1 = 0 ∧ x.2.2 = 0 := by
              by_contra hc
              rw [ite_eq_right hc] at hne
              exact hne rfl
            rw [ite_eq_left h2]
            rcases x with ⟨xa, ⟨xl1, xl2⟩, xm⟩
            dsimp only [mkFactor] at h2 ⊢
            rw [h2.1, h2.2]
        rw [hcongr, List.map_id]
      have ha : aRaw = o.symm j := by
        calc aRaw = o.symm (o aRaw) := (o.symm_apply_apply aRaw).symm
          _ = o.symm j := by rw [hoa]
      refine ⟨(β, mask), ?_⟩
      dsimp only [φ]
      rw [hkNat, ha, hvL, hvM, hfac_eq]

  have hb'_j : b' (o.symm j) = b j := by
    dsimp only [b']
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, o.apply_symm_apply]

  have hterm_phi : ∀ s : MData, coord (term (φ s)) = C s := by
    rintro ⟨β, mask⟩
    by_cases hcond : (exponent β).1 = q.1.val ∧
        (exponent β).2 + (mask.map fun x => x.2.getD 0).sum = r ∧
        (mask.map Prod.fst).Pairwise (· ≤ ·) ∧
        ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)) = q.2.toMultiset.sort
    · obtain ⟨hβ1, hβ2, hpw, hfilt⟩ := hcond
      by_cases hodd0 : ∃ k0 : K, Odd (degree k0) ∧ 1 < q.2 k0
      · have hG0 := hG_zero β mask hfilt hodd0
        have hterm0 : term (φ (β, mask)) = 0 := by
          dsimp only [term]
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only [φ]
          rw [ite_eq_left (by simp [hodd0])]
        rw [hterm0, map_zero]
        dsimp only [C]
        rw [ite_eq_left ⟨hβ1, hβ2, hpw, hfilt⟩, hG0, map_zero, Finsupp.zero_apply, mul_zero]
      · have hblocks_fst :
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.fst).sum) =
              (0, (mask.map fun x => x.2.getD 0).sum) := by
          rw [List.map_cons, List.sum_cons, zero_add]
          exact hmk_fst_sum mask
        have hblocks_snd :
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.snd).sum) =
              q.2 := by
          rw [List.map_cons, List.sum_cons, zero_add, hmk_snd_sum, hfilt, Multiset.sort_eq,
            Finsupp.toMultiset_toFinsupp]
        have hguard_false : ¬ (
            exponent β +
              (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.fst).sum) ≠
                (q.1.val, r) ∨
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.snd).sum) ≠
                q.2 ∨
            ((0 : ℕ) : ℤ) < -1 ∨
            ¬ ((mask.map mkFactor).map Prod.fst).Pairwise (· ≤ ·) ∨
            (∃ k0 : K, Odd (degree k0) ∧ 1 < q.2 k0)) := by
          rintro (h1 | h2 | h3 | h4 | h5)
          · apply h1
            rw [hblocks_fst]
            exact Prod.ext (by change (exponent β).1 + 0 = q.1.val; rw [add_zero, hβ1]) hβ2
          · exact h2 hblocks_snd
          · norm_num at h3
          · rw [hmk_labels] at h4; exact h4 hpw
          · exact hodd0 h5
        have hword :
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).flatMap
              fun x => x.2.toMultiset.sort)) =
              (0 : K →₀ ℕ).toMultiset.sort ++ q.2.toMultiset.sort := by
          rw [List.flatMap_cons, hmk_word, hfilt]
        have hsign : bulkKoszulSign degree
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).flatMap
              fun x => x.2.toMultiset.sort).get) = 1 :=
          bulkKoszulSign_sorted_aux degree q.2 _ hword
        have hcoeff1 : b'.repr ((v (0 : Λ × ℤ) (0 : K →₀ ℕ)).coeff 0) (o.symm j) = 1 := by
          rw [hconst, ite_eq_left ⟨rfl, rfl, rfl, o.apply_symm_apply j⟩]
        have hmain : term (φ (β, mask)) =
            (character β * (mask.map fun x => match x.2 with
              | some l₂ => (c (o x.1)).coeff l₂
              | none => 1).prod) •
            genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β
              ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1 := by
          dsimp only [term]
          rw [ordinaryFourierSolutionRawTerm_def]
          dsimp only [φ]
          rw [ite_eq_right hguard_false, hsign, hcoeff1, hmk_prod, hmk_labels, hb'_j]
          have htoNat : (((0 : ℕ) : ℤ) - (-1)).toNat = 1 := by norm_num
          rw [htoNat]
          simp only [Int.cast_one, one_mul, odd, Function.comp_def]
        rw [hmain, map_smul, smul_eq_mul]
        dsimp only [coord, C]
        rw [ite_eq_left ⟨hβ1, hβ2, hpw, hfilt⟩]
        change (character β * (mask.map fun x => match x.2 with
            | some l₂ => (c (o x.1)).coeff l₂
            | none => 1).prod) *
          b.repr (genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) β
            ((mask.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1) i = _
        rfl
    · have hguard_true :
          exponent β +
            (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.fst).sum) ≠
              (q.1.val, r) ∨
          (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) :: (mask.map mkFactor).map Prod.snd).map Prod.snd).sum) ≠
              q.2 ∨
          ((0 : ℕ) : ℤ) < -1 ∨
          ¬ ((mask.map mkFactor).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ k0 : K, Odd (degree k0) ∧ 1 < q.2 k0) := by
        by_contra hng
        push Not at hng
        obtain ⟨h1, h2, -, h4, -⟩ := hng
        rw [List.map_cons, List.sum_cons, zero_add, hmk_fst_sum] at h1
        rw [List.map_cons, List.sum_cons, zero_add, hmk_snd_sum] at h2
        rw [hmk_labels] at h4
        have hβ1 : (exponent β).1 = q.1.val := by
          have := congrArg Prod.fst h1
          simpa using this
        have hβ2 : (exponent β).2 + (mask.map fun x => x.2.getD 0).sum = r := by
          have := congrArg Prod.snd h1
          simpa using this
        have hpw_filt : ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)).Pairwise (· ≤ ·) := by
          have hf_pw : (mask.filter fun x => x.2.isNone).Pairwise (fun x y => x.1 ≤ y.1) :=
            (List.pairwise_map.mp h4).filter _
          rw [List.pairwise_map]
          exact hf_pw.imp (fun h => (hιo _ _).mp h)
        have hfilt : ((mask.filter fun x => x.2.isNone).map fun x => ι (o x.1)) =
            q.2.toMultiset.sort :=
          hsorted_eq _ hpw_filt h2
        exact hcond ⟨hβ1, hβ2, h4, hfilt⟩
      have hterm0 : term (φ (β, mask)) = 0 := by
        dsimp only [term]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only [φ]
        rw [ite_eq_left hguard_true]
      rw [hterm0, map_zero]
      dsimp only [C]
      rw [ite_eq_right hcond]

  have hfinφ : Function.HasFiniteSupport (fun s => term (φ s)) :=
    (hfinT.preimage (fun x _ y _ h => hφ_inj h)).subset (fun _ hs => hs)

  have hCfin : (Function.support C).Finite := by
    have hsub : Function.support C ⊆ φ ⁻¹' Function.support term := by
      intro s hs
      rw [Function.mem_support] at hs
      rw [Set.mem_preimage, Function.mem_support]
      intro h0
      apply hs
      rw [← hterm_phi s, h0, map_zero]
    exact (hfinT.preimage (fun x _ y _ h => hφ_inj h)).subset hsub

  have hrange : ∀ t : T, t ∉ Set.range φ → term t = 0 := by
    intro t htnot
    by_contra hne
    obtain ⟨s, hs⟩ := hcanon t hne
    exact htnot ⟨s, hs.symm⟩

  have hraw_coord : coord (∑ᶠ t, term t) = ∑ᶠ s, C s := by
    rw [← TauCeti.finsum_comp_eq_of_injective hφ_inj term hrange, map_finsum coord hfinφ]
    exact finsum_congr hterm_phi

  let sign : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i)
  have hout_coord : coord (out (q.1.val, r) q.2 (-1)) =
      sign * ((((M i j).coeff q.1).coeff q.2).coeff r).coeff (-1) := by
    dsimp only [out]
    rw [dite_eq_left q.1.property, map_sum, Finset.sum_eq_single i]
    · rw [map_smul]
      have hib : coord (b i) = 1 := by
        change b.repr (b i) i = 1
        simp
      rw [hib, smul_eq_mul, mul_one]
    · intro a _ ha
      rw [map_smul]
      have hia : coord (b a) = 0 := by
        change b.repr (b a) i = 0
        simp [Ne.symm ha]
      rw [hia, smul_zero]
    · simp

  have hsum_eq : ∑ᶠ s, C s = sign * ((((M i j).coeff q.1).coeff q.2).coeff r).coeff (-1) := by
    calc ∑ᶠ s, C s = coord (∑ᶠ t, term t) := hraw_coord.symm
      _ = coord (out (q.1.val, r) q.2 (-1)) := by rw [← hval]
      _ = sign * ((((M i j).coeff q.1).coeff q.2).coeff r).coeff (-1) := hout_coord

  have hsign2 : sign * sign = 1 := by
    dsimp only [sign]
    rw [← pow_add]
    have h2 : TauCeti.oddDegree p q.2 * δ i + TauCeti.oddDegree p q.2 * δ i =
        2 * (TauCeti.oddDegree p q.2 * δ i) := by omega
    rw [h2, pow_mul]
    simp

  refine ⟨hCfin, ?_⟩
  change sign * (∑ᶠ s, C s) = _
  rw [hsum_eq, ← mul_assoc, hsign2, one_mul]

end HodgeAtoms
