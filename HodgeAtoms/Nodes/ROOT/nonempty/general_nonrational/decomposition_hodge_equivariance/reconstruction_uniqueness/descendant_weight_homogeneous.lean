module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.HahnSeries.Multiplication

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

/-- The coefficient family of a normalized descendant matrix is homogeneous when the bulk point
is supported at curve exponent zero with the prescribed variable weights, and the curve exponent
carries the actual Novikov grading. -/
theorem isDescendantCoefficientFamily_weight
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hδ : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ)
    (G : Λ → ℤ) (du : ℤ)
    (hcol : IsDescendantCoefficientFamily Y b degree p D energy exponent character u c)
    (hu : ∀ (a : J) (d : D) (m : K →₀ ℕ) (k : ℤ),
      ((((u a).coeff d).coeff m).coeff k) ≠ 0 →
        d = 0 ∧ m.sum (fun i n => (n : ℤ) * (2 - degree i)) + du * k = 2 - (δ a : ℤ))
    (hcurve : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d =
        G (exponent d).1 + du * (exponent d).2) :
    ∀ i j d m k z, c i j d m k z ≠ 0 →
      G d.val + m.sum (fun i a => (a : ℤ) * (2 - degree i)) + du * k + 2 * z =
        (δ j : ℤ) - (δ i : ℤ) := by
  classical
  intro i j d m k z hc
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let bulk : (Λ × ℤ) → (K →₀ ℕ) → H := fun l m =>
    if h : l.1 ∈ D then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
    else 0
  let out : J → (Λ × ℤ) → (K →₀ ℕ) → ℤ → H := fun j l m z =>
    if h : l.1 ∈ D then
      ∑ a, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ a) * c a j ⟨l.1, h⟩ m l.2 z) • b a
    else 0
  obtain ⟨δ', hδ', hout⟩ :=
    (isDescendantCoefficientFamily_iff Y b degree p D energy exponent character u c).mp hcol
  have hδε : δ' = δ := by
    funext a
    by_contra hne
    obtain ⟨x, hx⟩ := hδ a
    have hzero := gradedBasis_repr_of_ne b δ' hδ' (δ a) x a hne
    rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  subst δ'
  have hout' : ∀ j : J, OrdinaryFourierSolutionValue Y degree exponent character bulk
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) (out j) := by
    intro j
    simpa only [bulk, out] using hout j
  have hrepr_sum : ∀ (w : J → ℂ) (a : J),
      b.repr (∑ x : J, w x • b x) a = w a := by
    intro w a
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single a]
    · simp [map_smul, Module.Basis.repr_self]
    · intro x _ hxa
      simp [map_smul, Module.Basis.repr_self, hxa]
    · intro ha
      simp at ha
  have hbulk_w : ∀ (l : Λ × ℤ) (m : K →₀ ℕ) (a : J),
      b.repr (bulk l m) a ≠ 0 → l.1 = 0 ∧
        m.sum (fun i n => (n : ℤ) * (2 - degree i)) + du * l.2 = 2 - (δ a : ℤ) := by
    intro l m a hrepr
    by_cases hmem : l.1 ∈ D
    · have hbulk_eq : bulk l m =
          ∑ x : J, ((((u x).coeff ⟨l.1, hmem⟩).coeff m).coeff l.2) • b x := by
        dsimp only [bulk]
        exact dif_pos hmem
      rw [hbulk_eq, hrepr_sum] at hrepr
      obtain ⟨hd0, hw⟩ := hu a ⟨l.1, hmem⟩ m l.2 hrepr
      have hl1 : l.1 = 0 := by
        have hv := congrArg Subtype.val hd0
        simpa using hv
      exact ⟨hl1, hw⟩
    · have hzero : bulk l m = 0 := by
        dsimp only [bulk]
        exact dif_neg hmem
      rw [hzero] at hrepr
      simp at hrepr
  have hweighted : ∀ (j i0 : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ),
      b.repr (out j l m z) i0 ≠ 0 →
        G l.1 + m.sum (fun i a => (a : ℤ) * (2 - degree i)) + du * l.2 + 2 * z =
          (δ j : ℤ) - (δ i0 : ℤ) := by
    intro j i0 l m z hne
    obtain ⟨B, cor, hin, hall⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Y degree exponent character bulk
        (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) (out j)).mp (hout' j)
    let e := Fintype.equivFin J
    let cfin : Module.Basis (Fin (Fintype.card J)) ℂ H := b.reindex e
    let δfin : Fin (Fintype.card J) → ℕ := fun q => δ (e.symm q)
    have hδfin : ∀ q : Fin (Fintype.card J),
        ∃ x, cfin q = DirectSum.of _ (δfin q) x := by
      intro q
      obtain ⟨x, hx⟩ := hδ (e.symm q)
      refine ⟨x, ?_⟩
      simpa [cfin, δfin, Module.Basis.reindex_apply] using hx
    have hcfin_repr : ∀ (x : H) (q : Fin (Fintype.card J)),
        cfin.repr x q = b.repr x (e.symm q) := by
      intro x q
      rw [Module.Basis.repr_reindex]
      rfl
    have hrawfin := hall (Fintype.card J) cfin δfin hδfin l m z
    let vfun : (Λ × ℤ) → (K →₀ ℕ) → Polynomial H :=
      fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0
    let term : effectiveNumericalCurveClasses Y.structureMap × ℕ ×
        Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)) ×
        List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ))) → H :=
      fun t => ordinaryFourierSolutionRawTerm degree exponent character cfin δfin B cor
        bulk vfun l m z t
    have hne_fin : cfin.repr (out j l m z) (e i0) ≠ 0 := by
      rw [hcfin_repr]
      simpa using hne
    have hex : ∃ t, cfin.repr (term t) (e i0) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hne_fin
      rw [hrawfin.2]
      refine finsum_induction (fun y : H => cfin.repr y (e i0) = 0) ?_ ?_ hcon
      · simp
      · intro x0 y0 hx0 hy0
        rw [map_add]
        simp [Finsupp.add_apply, hx0, hy0]
    obtain ⟨t, ht⟩ := hex
    rcases t with ⟨d0, kp, a0, vIndex, factors⟩
    let labels : List (Fin (Fintype.card J)) := factors.map Prod.fst
    let positions : List ((Λ × ℤ) × (K →₀ ℕ)) := factors.map Prod.snd
    let blocks : List ((Λ × ℤ) × (K →₀ ℕ)) := vIndex :: positions
    let Cguard : Prop := exponent d0 + (blocks.map Prod.fst).sum ≠ l ∨
      (blocks.map Prod.snd).sum ≠ m ∨ (kp : ℤ) < z ∨ ¬ labels.Pairwise (· ≤ ·) ∨
      (∃ q, Odd (degree q) ∧ 1 < m q)
    have hguard : ¬ Cguard := by
      intro hg
      dsimp only [term] at ht
      rw [ordinaryFourierSolutionRawTerm_def] at ht
      dsimp only at ht
      split at ht
      · simp at ht
      · rename_i hng
        exact hng (by simpa only [Cguard, blocks, positions, labels] using hg)
    dsimp only [term] at ht
    rw [ordinaryFourierSolutionRawTerm_def] at ht
    dsimp only at ht
    have hnotguard : ¬ (exponent d0 + (List.map Prod.fst (vIndex :: List.map Prod.snd factors)).sum ≠ l ∨
      (List.map Prod.snd (vIndex :: List.map Prod.snd factors)).sum ≠ m ∨ (kp : ℤ) < z ∨
      ¬ List.Pairwise (· ≤ ·) (List.map Prod.fst factors) ∨
      ∃ q, Odd (degree q) ∧ 1 < m q) := by
      simpa only [Cguard, blocks, positions, labels] using hguard
    rw [if_neg hnotguard] at ht
    let word : List K := (vIndex :: positions).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)
    let sign : ℂ := (bulkKoszulSign degree word.get : ℂ)
    let coeff : ℂ :=
      (cfin.repr ((vfun vIndex.1 vIndex.2).coeff kp) a0) *
        (factors.map fun x => cfin.repr (bulk x.2.1 x.2.2) x.1).prod
    let powers : Fin (Fintype.card J) →₀ ℕ := (labels : Multiset (Fin (Fintype.card J))).toFinsupp
    let vvec : H := genusZeroFundamentalSolution B cfin
      (fun q : Fin (Fintype.card J) => decide (δfin q % 2 = 1)) cor
      (cfin a0) (decide (δfin a0 % 2 = 1)) d0 powers ((kp : ℤ) - z).toNat
    change cfin.repr ((sign * character d0 * coeff) • vvec) (e i0) ≠ 0 at ht
    have hscalar : sign * character d0 * coeff ≠ 0 := by
      have hsmul : cfin.repr ((sign * character d0 * coeff) • vvec) (e i0) =
          (sign * character d0 * coeff) * cfin.repr vvec (e i0) := by
        simp [map_smul]
      rw [hsmul] at ht
      exact (mul_ne_zero_iff.mp ht).1
    have hv : cfin.repr vvec (e i0) ≠ 0 := by
      have hsmul : cfin.repr ((sign * character d0 * coeff) • vvec) (e i0) =
          (sign * character d0 * coeff) * cfin.repr vvec (e i0) := by
        simp [map_smul]
      rw [hsmul] at ht
      exact (mul_ne_zero_iff.mp ht).2
    have hcoeff : coeff ≠ 0 := by
      intro h0
      apply hscalar
      simp [mul_assoc, h0]
    have hfactor1 : cfin.repr ((vfun vIndex.1 vIndex.2).coeff kp) a0 ≠ 0 :=
      (mul_ne_zero_iff.mp hcoeff).1
    have hprod : (factors.map fun x => cfin.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 :=
      (mul_ne_zero_iff.mp hcoeff).2
    have hvind : vIndex.1 = 0 ∧ vIndex.2 = 0 := by
      by_contra hvne
      have h0 : vfun vIndex.1 vIndex.2 = 0 := by
        simp [vfun, hvne]
      rw [h0] at hfactor1
      simp at hfactor1
    have hkp0 : kp = 0 := by
      by_contra hk
      have h0 : (vfun vIndex.1 vIndex.2).coeff kp = 0 := by
        simp [vfun, hvind, Polynomial.coeff_C, hk]
      rw [h0] at hfactor1
      simp at hfactor1
    have hfactor_repr : cfin.repr (b j) a0 ≠ 0 := by
      dsimp only [vfun] at hfactor1
      rw [if_pos hvind, Polynomial.coeff_C, if_pos hkp0] at hfactor1
      exact hfactor1
    have ha0 : a0 = e j := by
      have hbj : b j = cfin (e j) := by
        simp [cfin, Module.Basis.reindex_apply]
      rw [hbj, Module.Basis.repr_self] at hfactor_repr
      by_contra ha
      simp [Finsupp.single_eq_of_ne, ha] at hfactor_repr
    have hfac : ∀ x ∈ factors, cfin.repr (bulk x.2.1 x.2.2) x.1 ≠ 0 := by
      intro x hx h0
      have hprod0 : (factors.map fun y => cfin.repr (bulk y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, h0⟩)
      exact hprod hprod0
    have hfacw : ∀ x ∈ factors,
        (x.2.1).1 = 0 ∧
          (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i)) + du * (x.2.1).2 =
            2 - (δ (e.symm x.1) : ℤ) := by
      intro x hx
      have hrepr_b : b.repr (bulk x.2.1 x.2.2) (e.symm x.1) ≠ 0 := by
        rw [← hcfin_repr]
        exact hfac x hx
      exact hbulk_w x.2.1 x.2.2 (e.symm x.1) hrepr_b
    have hsumL : exponent d0 +
        (List.map Prod.fst (vIndex :: List.map Prod.snd factors)).sum = l := by
      have h := hnotguard
      push_neg at h
      exact h.1
    have hsumM : (List.map Prod.snd (vIndex :: List.map Prod.snd factors)).sum = m := by
      have h := hnotguard
      push_neg at h
      exact h.2.1
    have hkz : z ≤ (kp : ℤ) := by
      have h := hnotguard
      push_neg at h
      exact h.2.2.1
    have hvpair : vIndex = ((0 : Λ × ℤ), (0 : K →₀ ℕ)) := Prod.ext hvind.1 hvind.2
    rw [hvpair] at hsumL hsumM
    have hsumL' : exponent d0 + (factors.map fun x => x.2.1).sum = l := by
      simpa [List.map_map, Function.comp_def] using hsumL
    have hsumM' : (factors.map fun x => x.2.2).sum = m := by
      simpa [List.map_map, Function.comp_def] using hsumM
    have list_sum_prod : ∀ (L : List (Λ × ℤ)),
        L.sum = ((L.map Prod.fst).sum, (L.map Prod.snd).sum) := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        apply Prod.ext
        · rw [List.sum_cons, List.map_cons, List.sum_cons]
          have hsum : xs.sum = ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum) := ih
          rw [hsum]
          rfl
        · rw [List.sum_cons, List.map_cons, List.sum_cons]
          have hsum : xs.sum = ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum) := ih
          rw [hsum]
          rfl
    have hl1 : (exponent d0).1 + (factors.map fun x => (x.2.1).1).sum = l.1 := by
      have h := congrArg Prod.fst hsumL'
      rw [list_sum_prod] at h
      have hmap : List.map Prod.fst
          (List.map (fun x : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)) => x.2.1) factors) =
          factors.map fun x => (x.2.1).1 := by
        rw [List.map_map]
        rfl
      rw [hmap] at h
      exact h
    have hl2 : (exponent d0).2 + (factors.map fun x => (x.2.1).2).sum = l.2 := by
      have h := congrArg Prod.snd hsumL'
      rw [list_sum_prod] at h
      have hmap : List.map Prod.snd
          (List.map (fun x : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)) => x.2.1) factors) =
          factors.map fun x => (x.2.1).2 := by
        rw [List.map_map]
        rfl
      rw [hmap] at h
      exact h
    have hsum_l1_zero : (factors.map fun x => (x.2.1).1).sum = 0 := by
      have aux : ∀ (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
          (∀ x ∈ fs, (x.2.1).1 = 0) → (fs.map fun x => (x.2.1).1).sum = 0 := by
        intro fs hfs
        induction fs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hfs x (by simp)]
          have hxs : (xs.map fun x => (x.2.1).1).sum = 0 :=
            ih (fun y hy => hfs y (by simp [hy]))
          rw [hxs, add_zero]
      exact aux factors (fun x hx => (hfacw x hx).1)
    have he1 : (exponent d0).1 = l.1 := by
      have h := hl1
      rw [hsum_l1_zero, add_zero] at h
      exact h
    have hPsum : ∀ (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
        ((fs.map Prod.fst : List (Fin (Fintype.card J))) : Multiset (Fin (Fintype.card J))).toFinsupp.sum
            (fun q n => (n : ℤ) * (2 - (δfin q : ℤ))) =
          (fs.map fun x => (2 - (δ (e.symm x.1) : ℤ))).sum := by
      intro fs
      induction fs with
      | nil => simp
      | cons x xs ih =>
        have hcons : (((x.1 :: xs.map Prod.fst : List (Fin (Fintype.card J))) :
              Multiset (Fin (Fintype.card J))).toFinsupp) =
            Finsupp.single x.1 1 +
              (((xs.map Prod.fst : List (Fin (Fintype.card J))) :
                Multiset (Fin (Fintype.card J))).toFinsupp) := by
          rw [show ((x.1 :: xs.map Prod.fst : List (Fin (Fintype.card J))) :
              Multiset (Fin (Fintype.card J))) =
            {x.1} + (xs.map Prod.fst : Multiset (Fin (Fintype.card J))) by
              rw [Multiset.singleton_add]; rfl,
            map_add, Multiset.toFinsupp_singleton]
        rw [List.map_cons, hcons, Finsupp.sum_add_index']
        · rw [Finsupp.sum_single_index, ih]
          · simp [δfin]
          · simp
        · intro a
          simp
        · intro a b c
          push_cast
          ring
    have hPsum_apply := hPsum factors
    have hmsum_weight : ∀ (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
        ((fs.map fun (x : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ))) => x.2.2).sum).sum
            (fun i n => (n : ℤ) * (2 - degree i)) =
          (fs.map fun (x : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ))) =>
            (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i))).sum := by
      intro fs
      induction fs with
      | nil => simp only [List.map_nil, List.sum_nil, Finsupp.sum_zero_index]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Finsupp.sum_add_index']
        · rw [ih]
        · intro a
          simp
        · intro a b c
          push_cast
          ring
    have hmsum_weight_apply := hmsum_weight factors
    rw [hsumM'] at hmsum_weight_apply
    have hdu_sum : (factors.map fun x => du * (x.2.1).2).sum =
        du * (factors.map fun x => (x.2.1).2).sum := by
      have aux : ∀ (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
          (fs.map fun x => du * (x.2.1).2).sum =
            du * (fs.map fun x => (x.2.1).2).sum := by
        intro fs
        induction fs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih, ← mul_add]
      exact aux factors
    have hsplit_list : ∀ (f g : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)) → ℤ)
        (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
        (fs.map fun x => f x + g x).sum = (fs.map f).sum + (fs.map g).sum := by
      intro f g fs
      induction fs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        omega
    have hfacsum : (factors.map fun x =>
          (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i)) + du * (x.2.1).2).sum =
        (factors.map fun x => (2 - (δ (e.symm x.1) : ℤ))).sum := by
      have aux : ∀ (fs : List (Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)))),
          (∀ x ∈ fs, (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i)) + du * (x.2.1).2 =
            2 - (δ (e.symm x.1) : ℤ)) →
          (fs.map fun x => (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i)) +
              du * (x.2.1).2).sum =
            (fs.map fun x => (2 - (δ (e.symm x.1) : ℤ))).sum := by
        intro fs hfs
        induction fs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [hfs x (by simp), ih (fun y hy => hfs y (by simp [hy]))]
      exact aux factors (fun x hx => (hfacw x hx).2)
    have hPsum_comb : powers.sum (fun q n => (n : ℤ) * (2 - (δfin q : ℤ))) =
        m.sum (fun i n => (n : ℤ) * (2 - degree i)) +
          du * (factors.map fun x => (x.2.1).2).sum := by
      rw [show powers = ((labels : List (Fin (Fintype.card J))) :
            Multiset (Fin (Fintype.card J))).toFinsupp from rfl]
      have hlabels : labels = factors.map Prod.fst := rfl
      rw [hlabels, hPsum_apply]
      have hsplit := hsplit_list
        (fun x : Fin (Fintype.card J) × ((Λ × ℤ) × (K →₀ ℕ)) =>
          (x.2.2).sum (fun i n => (n : ℤ) * (2 - degree i)))
        (fun x => du * (x.2.1).2) factors
      rw [hmsum_weight_apply, ← hdu_sum, ← hsplit]
      exact hfacsum.symm
    let hbase := basisSolution_mem Y B cor hin cfin δfin hδfin a0 d0 powers
      ((0 : ℤ) - z).toNat
    have htoNat : ((((0 : ℤ) - z).toNat : ℕ) : ℤ) = -z := by
      rw [Int.toNat_of_nonneg]
      · ring
      · have hz : z ≤ 0 := by
          simpa [hkp0] using hkz
        omega
    have hsol : cfin.repr (basisSolution Y B cor cfin δfin a0 (d0, powers)
        ((0 : ℤ) - z).toNat) (e i0) ≠ 0 := by
      rw [basisSolution_def]
      simpa [vvec, hkp0] using hv
    have deg_eq_of_mem : ∀ {v : H} {w : ℤ},
        v ∈ integerDegreePart ℂ (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) w →
        cfin.repr v (e i0) ≠ 0 → (δfin (e i0) : ℤ) = w := by
      intro v w hv hrepr
      have hvne : v ≠ 0 := by
        intro h0
        apply hrepr
        rw [h0, map_zero]
        simp
      have hexn : ∃ n : ℕ, v n ≠ 0 := by
        by_contra h
        push_neg at h
        exact hvne (DirectSum.ext h)
      obtain ⟨n, hn⟩ := hexn
      have hwn : (n : ℤ) = w := (mem_integerDegreePart.mp hv) n hn
      have hv_eq : v = DirectSum.of _ n (v n) := by
        apply DirectSum.ext
        intro kk
        by_cases hk : kk = n
        · subst hk
          simp
        · have hzv : v kk = 0 := by
            by_contra hkk
            have hwk := (mem_integerDegreePart.mp hv) kk hkk
            have : kk = n := by
              have : (kk : ℤ) = (n : ℤ) := hwk.trans hwn.symm
              exact_mod_cast this
            exact hk this
          rw [hzv]
          exact (DirectSum.of_eq_of_ne (β := fun i : ℕ =>
            ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) n kk (v n) hk).symm
      by_contra hdeg
      have hdeg' : δfin (e i0) ≠ n := by
        intro h
        apply hdeg
        rw [h]
        exact_mod_cast hwn
      have hzero := gradedBasis_repr_of_ne cfin δfin hδfin n (v n) (e i0) hdeg'
      rw [← hv_eq] at hzero
      exact hrepr hzero
    have hdeg_i : (δ i0 : ℤ) =
        (δfin a0 : ℤ) + 2 * (((0 : ℤ) - z).toNat : ℤ) -
          2 * numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left)
            (TopologicalSpace.dim Y.over.left) d0 -
          powers.sum (fun i n => (n : ℤ) * (2 - (δfin i : ℤ))) := by
      have h := deg_eq_of_mem hbase hsol
      simpa [δfin] using h
    have hδa0 : (δfin a0 : ℤ) = (δ j : ℤ) := by
      simp [δfin, ha0]
    have hcurve0 := hcurve d0
    have hgoal : (δ j : ℤ) - (δ i0 : ℤ) =
        G l.1 + m.sum (fun i a => (a : ℤ) * (2 - degree i)) + du * l.2 + 2 * z := by
      rw [hdeg_i, htoNat, hδa0, hcurve0, hPsum_comb, ← he1]
      have hl2' : (exponent d0).2 + (factors.map fun x => (x.2.1).2).sum = l.2 := hl2
      rw [← hl2']
      ring
    exact hgoal.symm
  exact hweighted j i (d.val, k) m z (by
    have hmem0 : d.val ∈ D := d.property
    have hsubD : (⟨d.val, hmem0⟩ : D) = d := Subtype.ext rfl
    have hsum : out j (d.val, k) m z =
        ∑ a : J, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ a) * c a j d m k z) • b a := by
      dsimp only [out]
      rw [dif_pos hmem0]
    rw [hsum, hrepr_sum]
    refine mul_ne_zero ?_ hc
    exact pow_ne_zero _ (by norm_num))

end HodgeAtoms
