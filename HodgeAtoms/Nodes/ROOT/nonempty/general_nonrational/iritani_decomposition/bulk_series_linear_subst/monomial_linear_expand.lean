module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.sorted_products
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import Mathlib.Data.Fin.Tuple.Basic

public section

namespace HodgeAtoms

open TauCeti

/-- An ordered monomial in linear combinations `∑ j, U i j • β j` of supercommuting elements `β`
whose odd members square to zero expands as a finite sum over monomials `m` of the same total
degree `n.degree`, with coefficients identical to the coefficients of the corresponding expansion
in the formal super-power-series ring `TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)`. -/
theorem orderedMonomial_linear_expand
    {T : Type*} [Ring T] [Algebra ℂ T] {K : Type} [Fintype K] [LinearOrder K]
    (p : K → ZMod 2) (β : K → T)
    (hcomm : ∀ i j, β i * β j = (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (β j * β i))
    (hsq : ∀ i, p i = 1 → β i * β i = 0)
    (U : Matrix K K ℂ) (n : K →₀ ℕ) :
    ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod =
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree n),
        ((((n.support.sort).map fun i =>
            (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) •
          ((m.support.sort).map fun j => β j ^ m j).prod := by
  classical
  let listCount : List K → (K →₀ ℕ) := fun l => (l.map fun i => Finsupp.single i 1).sum
  have hcount_nil : listCount [] = 0 := rfl
  have hcount_cons : ∀ a l, listCount (a :: l) = Finsupp.single a 1 + listCount l :=
    fun _ _ => rfl
  have hdeg_count : ∀ l : List K, (listCount l).degree = l.length := by
    intro l
    induction l with
    | nil => simp [hcount_nil]
    | cons a l ih =>
      rw [hcount_cons, map_add, ih, Finsupp.degree_single, List.length_cons, add_comm]
  let listKoszul : List K → ℤˣ :=
    List.rec 1 fun a l ih =>
      (-1 : ℤˣ) ^ TauCeti.koszulExponent p (Finsupp.single a 1) (listCount l) * ih
  have hsort_T : ∀ (hs : ∀ a b, β a * β b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (β b * β a)) (l : List K),
      (l.map β).prod =
        ((listKoszul l).val : ℂ) •
          (((listCount l).support.sort).map fun i => β i ^ (listCount l) i).prod := by
    intro hs l
    have hsmul : ∀ (u : ℤˣ) (x : T), u • x = (u.val : ℂ) • x := by
      intro u x
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [← hsmul]
    induction l with
    | nil =>
      change (1 : T) = (1 : ℤˣ) • ((0 : K →₀ ℕ).support.sort.map fun i => β i ^ (0 : K →₀ ℕ) i).prod
      simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_smul_comm,
        mul_sortedProd_of_supercommute hs a (listCount l), smul_smul, mul_comm (listKoszul l)]
      rfl
  let Xc : K → TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ)
  have hsX : ∀ a b, Xc a * Xc b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (Xc b * Xc a) := by
    intro a b
    rw [TauCeti.SuperMvPowerSeries.X_mul_X]
    congr 1
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (p a) with ha | ha <;> rcases h01 (p b) with hb | hb <;> simp [ha, hb]
  have hsort_X : ∀ l : List K,
      (l.map Xc).prod =
        ((listKoszul l).val : ℂ) •
          (((listCount l).support.sort).map fun i => Xc i ^ (listCount l) i).prod := by
    intro l
    have hsmul : ∀ (u : ℤˣ) (x : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)),
        u • x = (u.val : ℂ) • x := by
      intro u x
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [← hsmul]
    induction l with
    | nil =>
      change (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) =
        (1 : ℤˣ) • ((0 : K →₀ ℕ).support.sort.map fun i => Xc i ^ (0 : K →₀ ℕ) i).prod
      simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_smul_comm,
        mul_sortedProd_of_supercommute hsX a (listCount l), smul_smul, mul_comm (listKoszul l)]
      rfl
  have hsT : ∀ a b, β a * β b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (β b * β a) := by
    intro a b
    rw [hcomm a b]
    split_ifs <;> simp
  have hexpand_T : ∀ l : List K,
      (l.map fun i => ∑ j, U i j • β j).prod =
        ∑ f : Fin l.length → K,
          (∏ k : Fin l.length, U (l.get k) (f k)) • ((List.ofFn f).map β).prod := by
    intro l
    induction l with
    | nil =>
      simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, Finset.sum_mul]
      have hstep :
          (∑ j : K, (U a j • β j) *
            ∑ f : Fin l.length → K, (∏ k : Fin l.length, U (l.get k) (f k)) •
              ((List.ofFn f).map β).prod) =
          ∑ p : K × (Fin l.length → K),
            (U a p.1 * ∏ k : Fin l.length, U (l.get k) (p.2 k)) •
              (β p.1 * ((List.ofFn p.2).map β).prod) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Algebra.mul_smul_comm, smul_smul]
      rw [hstep]
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 1) => K) _ _ ?_
      intro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, List.ofFn_succ, List.map_cons, List.prod_cons]
      congr 1
      exact (Fin.prod_univ_succ (fun k : Fin (l.length + 1) =>
        U ((a :: l).get k) (Fin.cons (α := fun _ => K) j f k))).symm
  have hexpand_X : ∀ l : List K,
      (l.map fun i => ∑ j, U i j • Xc j).prod =
        ∑ f : Fin l.length → K,
          (∏ k : Fin l.length, U (l.get k) (f k)) • ((List.ofFn f).map Xc).prod := by
    intro l
    induction l with
    | nil =>
      simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, Finset.sum_mul]
      have hstep :
          (∑ j : K, (U a j • Xc j) *
            ∑ f : Fin l.length → K, (∏ k : Fin l.length, U (l.get k) (f k)) •
              ((List.ofFn f).map Xc).prod) =
          ∑ p : K × (Fin l.length → K),
            (U a p.1 * ∏ k : Fin l.length, U (l.get k) (p.2 k)) •
              (Xc p.1 * ((List.ofFn p.2).map Xc).prod) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Algebra.mul_smul_comm, smul_smul]
      rw [hstep]
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 1) => K) _ _ ?_
      intro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, List.ofFn_succ, List.map_cons, List.prod_cons]
      congr 1
      exact (Fin.prod_univ_succ (fun k : Fin (l.length + 1) =>
        U ((a :: l).get k) (Fin.cons (α := fun _ => K) j f k))).symm
  let l : List K := (n.support.sort).flatMap fun i => List.replicate (n i) i
  have hl : l.length = n.degree := by
    have hlen : ∀ s : List K,
        (s.flatMap fun i => List.replicate (n i) i).length = (s.map n).sum := by
      intro s
      induction s with
      | nil => rfl
      | cons a s ih =>
        rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.map_cons,
          List.sum_cons]
    rw [hlen, ← List.sum_toFinset n (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rfl
  have hprod_T : ((n.support.sort).map fun i => (∑ j, U i j • β j) ^ n i).prod =
      (l.map fun i => ∑ j, U i j • β j).prod := by
    dsimp only [l]
    induction n.support.sort with
    | nil => rfl
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_replicate, List.prod_replicate]
  have hprod_X : ((n.support.sort).map fun i => (∑ j, U i j • Xc j) ^ n i).prod =
      (l.map fun i => ∑ j, U i j • Xc j).prod := by
    dsimp only [l]
    induction n.support.sort with
    | nil => rfl
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_replicate, List.prod_replicate]
  rw [hprod_T]
  change _ = ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) (Finsupp.degree n),
    (((n.support.sort).map fun i => (∑ j, U i j • Xc j) ^ n i).prod.coeff m) •
      ((m.support.sort).map fun j => β j ^ m j).prod
  rw [hprod_X]
  rw [hexpand_T l]
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin l.length → K)),
      listCount (List.ofFn f) ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) n.degree := by
    intro f _
    rw [Finset.mem_finsuppAntidiag']
    exact ⟨(hdeg_count (List.ofFn f)).trans (by rw [List.length_ofFn, hl]), Finset.subset_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hLHS :
      (∑ f ∈ Finset.univ.filter (fun f : Fin l.length → K => listCount (List.ofFn f) = m),
        (∏ k : Fin l.length, U (l.get k) (f k)) • ((List.ofFn f).map β).prod) =
      (∑ f ∈ Finset.univ.filter (fun f : Fin l.length → K => listCount (List.ofFn f) = m),
        (∏ k : Fin l.length, U (l.get k) (f k)) * ((listKoszul (List.ofFn f)).val : ℂ)) •
        ((m.support.sort).map fun j => β j ^ m j).prod := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfm : listCount (List.ofFn f) = m := (Finset.mem_filter.mp hf).2
    rw [hsort_T hsT (List.ofFn f), smul_smul, hfm]
  rw [hLHS]
  by_cases hodd : OddSquarefree p m
  · congr 1
    rw [hexpand_X l, superCoeff_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have hfm : listCount (List.ofFn f) = m := (Finset.mem_filter.mp hf).2
      rw [TauCeti.SuperMvPowerSeries.coeff_smul, hsort_X (List.ofFn f), hfm,
        sortedProd_X, TauCeti.SuperMvPowerSeries.coeff_smul,
        TauCeti.SuperMvPowerSeries.coeff_monomial_same hodd, smul_eq_mul, smul_eq_mul, mul_one]
    · intro m' _ hne
      refine Finset.sum_eq_zero fun f hf => ?_
      have hfm' : listCount (List.ofFn f) = m' := (Finset.mem_filter.mp hf).2
      rw [TauCeti.SuperMvPowerSeries.coeff_smul, hsort_X (List.ofFn f), hfm',
        sortedProd_X, TauCeti.SuperMvPowerSeries.coeff_smul,
        TauCeti.SuperMvPowerSeries.coeff_monomial_ne (Ne.symm hne), smul_zero, smul_zero]
    · intro hnot
      exact absurd hm hnot
  · rw [sortedProd_eq_zero_of_not_oddSquarefree hsq m hodd, smul_zero, smul_zero]

/-- In `SuperMvPowerSeries p (AlgHom.id ℂ ℂ)`, an ordered monomial in homogeneous linear
combinations of the coordinate generators is homogeneous of degree `n.degree`: every coefficient
at a monomial `m` with `m.degree ≠ n.degree` vanishes. -/
theorem orderedMonomial_linear_X_coeff_eq_zero_of_degree_ne
    {K : Type} [Fintype K] [LinearOrder K]
    (p : K → ZMod 2) (U : Matrix K K ℂ) (n m : K →₀ ℕ) (hdeg : m.degree ≠ n.degree) :
    ((((n.support.sort).map fun i =>
        (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) = 0 := by
  classical
  let Xc : K → TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ)
  have hcomm : ∀ i j, Xc i * Xc j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (Xc j * Xc i) := by
    intro i j
    rw [TauCeti.SuperMvPowerSeries.X_mul_X]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (p i) with hi | hi <;> rcases h01 (p j) with hj | hj <;> simp [Xc, hi, hj]
  have hsq : ∀ i, p i = 1 → Xc i * Xc i = 0 :=
    fun i hi => TauCeti.SuperMvPowerSeries.X_mul_self hi
  rw [orderedMonomial_linear_expand p Xc hcomm hsq U n, superCoeff_sum]
  refine Finset.sum_eq_zero fun m' hm' => ?_
  rw [sortedProd_X, TauCeti.SuperMvPowerSeries.coeff_smul]
  have hne : m ≠ m' := by
    rintro rfl
    rw [Finset.mem_finsuppAntidiag'] at hm'
    exact hdeg hm'.1
  rw [TauCeti.SuperMvPowerSeries.coeff_monomial_ne hne, smul_zero]

end HodgeAtoms
