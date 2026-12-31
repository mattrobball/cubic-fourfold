module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Order.Antidiag.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_unitarity
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
public import Mathlib.Logic.Equiv.Fin.Basic

public section
open scoped BigOperators Classical
open Polynomial
namespace HodgeAtoms

/-- An additive injection whose image is closed under summands preserves antidiagonal sums. -/
theorem fsUnit_stage_sum_antidiagonal {A B M : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Finset.HasAntidiagonal A] [Finset.HasAntidiagonal B] [AddCommMonoid M]
    (f : A → B) (hf : Function.Injective f) (ha : ∀ x y, f (x + y) = f x + f y)
    (hd : ∀ x y d, x + y = f d → ∃ u v, x = f u ∧ y = f v)
    (d : A) (g : B × B → M) :
    ∑ p ∈ Finset.antidiagonal (f d), g p =
      ∑ p ∈ Finset.antidiagonal d, g (f p.1, f p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact Finset.mem_antidiagonal.mpr ((ha _ _).symm.trans
      (congrArg f (Finset.mem_antidiagonal.mp hp)))
  · intro p _ q _ h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    have hxy : x + y = f d := Finset.mem_antidiagonal.mp h
    obtain ⟨u,v,rfl,rfl⟩ := hd x y d hxy
    exact ⟨(u,v), Finset.mem_antidiagonal.mpr (hf ((ha u v).trans hxy)), rfl⟩

/-- The signed basis pairing after shifting the first input computes the chosen coefficient. -/
theorem fsUnit_stage_inner {HW Hs : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW] [AddCommGroup Hs] [Module ℂ Hs]
    {L s : ℕ} (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs) (res : HW →+ Hs)
    (hresC : ∀ (z : ℂ) (v : HW), res ((C z) • v) = z • res v)
    (hnil : ∀ v : HW, res ((X ^ (s + 1) : Polynomial ℂ) • v) = 0)
    (c : ℂ) (hP : ∀ v w : HW, Bs (res v) (res w) = c * (BW v w).coeff s)
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
    (degreeW : Fin (L + 1) → ℕ)
    (bS : Module.Basis (Fin ((s + 1) * (L + 1))) ℂ Hs)
    (degS : Fin ((s + 1) * (L + 1)) → ℕ)
    (bas : ∀ (k : Fin (s + 1)) (o : Fin (L + 1)),
      bS (finProdFinEquiv (k,o)) = res ((X ^ k.val : Polynomial ℂ) • bW o))
    (par : ∀ (k : Fin (s + 1)) (o : Fin (L + 1)),
      degS (finProdFinEquiv (k,o)) % 2 = degreeW o % 2)
    (r : ℕ) (hr : r ≤ s) (x y : HW) (occ : ℕ) :
    c * (∑ o, bW.repr x o * (-1 : Polynomial ℂ) ^ ((degreeW o % 2) * occ) *
      BW (bW o) y).coeff r =
    ∑ t, bS.repr (res ((X ^ (s-r) : Polynomial ℂ) • x)) t *
      (-1 : ℂ) ^ ((degS t % 2) * occ) * Bs (bS t) (res y) := by
  let readCoeff : Polynomial ℂ →+ ℂ :=
    { toFun := fun P => c * P.coeff r
      map_zero' := by simp
      map_add' := by intros; rw [coeff_add, mul_add] }
  change readCoeff _ = _
  let F : Hs →+ ℂ :=
    { toFun := fun v => ∑ t, bS.repr v t *
        (-1 : ℂ) ^ ((degS t % 2) * occ) * Bs (bS t) (res y)
      map_zero' := by simp
      map_add' := by
        intros
        simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib] }
  have line (o : Fin (L + 1)) (p : Polynomial ℂ) :
      F (res (p • bW o)) =
        (-1 : ℂ) ^ ((degreeW o % 2) * occ) * Bs (res (p • bW o)) (res y) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add, map_add, hp, hq, map_add, LinearMap.add_apply, mul_add]
    | monomial n z =>
      rw [← C_mul_X_pow_eq_monomial, mul_smul, hresC]
      by_cases h : n ≤ s
      · let k : Fin (s + 1) := ⟨n, by omega⟩
        rw [← show bS (finProdFinEquiv (k,o)) = res ((X ^ n : Polynomial ℂ) • bW o)
            from bas k o]
        dsimp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single (finProdFinEquiv (k,o))]
        · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl,
            smul_eq_mul, mul_one, par, map_smul, LinearMap.smul_apply, smul_eq_mul,
            mul_assoc, mul_left_comm]
        · intro t _ ht
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right (Ne.symm ht),
            smul_zero, zero_mul, zero_mul]
        · simp
      · have hn : (X ^ n : Polynomial ℂ) = X ^ (s+1) * X ^ (n-(s+1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hn, mul_smul, hnil]
        simp
  change _ = F (res ((X ^ (s-r) : Polynomial ℂ) • x))
  conv_rhs => rw [← bW.sum_repr x, Finset.smul_sum, map_sum, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← mul_smul, line, hP, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc (X ^ (s-r) : Polynomial ℂ)]
  have shift := coeff_X_pow_mul (bW.repr x o * BW (bW o) y) (s-r) r
  rw [Nat.add_sub_of_le hr] at shift
  rw [shift]
  let u := (degreeW o % 2) * occ
  have sign : bW.repr x o * (-1 : Polynomial ℂ) ^ u * BW (bW o) y =
      C ((-1 : ℂ) ^ u) * (bW.repr x o * BW (bW o) y) := by
    rw [map_pow, map_neg, map_one]
    rw [mul_assoc, mul_left_comm]
  rw [sign]
  change c * (C _ * _).coeff r = _
  rw [coeff_C_mul, mul_left_comm]

/-- Unitarity on the finite stage reads the requested polynomial coefficient after shifting
the first insertion by the complementary power of lambda. -/
theorem fsUnit_stage_coeff_eq
    {HW Hs DW Ds : Type*}
    [AddCommGroup HW] [Module (Polynomial ℂ) HW]
    [AddCommGroup Hs] [Module ℂ Hs]
    [AddCommMonoid DW] [DecidableEq DW] [Finset.HasAntidiagonal DW]
    [AddCommMonoid Ds] [DecidableEq Ds] [Finset.HasAntidiagonal Ds]
    {L s : ℕ}
    (e : Fin ((s + 1) * (L + 1)) ↪o {a : ℕ // 0 < a})
    (he : ∀ x, (e x).1 = x.1 + 1)
    (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
    (Bs : Hs ≃ₗ[ℂ] Module.Dual ℂ Hs)
    (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
    (corS : Ds → ℕ → List Hs → Module.Dual ℂ Hs)
    (res : HW →+ Hs)
    (hresC : ∀ (r : ℂ) (x : HW), res ((Polynomial.C r) • x) = r • res x)
    (hnil : ∀ x : HW, res ((Polynomial.X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (c : ℂ)
    (hP : ∀ x y : HW, Bs (res x) (res y) = c * (BW x y).coeff s)
    (ι : DW →+ Ds) (hι : Function.Injective ι)
    (hdown : ∀ d₁ d₂ d, d₁ + d₂ = ι d → ∃ d₁' d₂', d₁ = ι d₁' ∧ d₂ = ι d₂')
    (hsmul : ∀ d k (p : Polynomial ℂ) (x : HW) (xs : List HW),
      corW d k ((p • x) :: xs) = p • corW d k (x :: xs))
    (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
    (degreeW : Fin (L + 1) → ℕ)
    (bulkW : {a : ℕ // 0 < a} → HW)
    (hbulk : ∀ a, bulkW a =
      (Polynomial.X ^ (HodgeAtoms.equivariantBulkIndex L a).2 : Polynomial ℂ) •
        bW (HodgeAtoms.equivariantBulkIndex L a).1)
    (bS : Module.Basis (Fin ((s + 1) * (L + 1))) ℂ Hs)
    (hbS : ∀ x, bS x = res (bulkW (e x)))
    (hGFS : ∀ (x : HW) (xOdd : Bool) (d' : DW) (q : Fin ((s + 1) * (L + 1)) →₀ ℕ) (j : ℕ),
      res (HodgeAtoms.genusZeroFundamentalSolution BW bulkW (HodgeAtoms.equivariantBulkOdd degreeW)
        corW x xOdd d' (q.mapDomain e) j) =
      HodgeAtoms.genusZeroFundamentalSolution Bs (fun i => bS i)
        (fun i => decide (HodgeAtoms.equivariantBulkDegree degreeW (e i) % 2 = 1))
        corS (res x) xOdd (ι d') q j)
    (hKoszul : ∀ (q₁ q₂ : Fin ((s + 1) * (L + 1)) →₀ ℕ),
      HodgeAtoms.bulkKoszulSign
        (fun i => if HodgeAtoms.equivariantBulkOdd degreeW i then 1 else 0)
        ((q₁.mapDomain e).toMultiset.sort ++ (q₂.mapDomain e).toMultiset.sort).get =
      HodgeAtoms.bulkKoszulSign
        (fun i => if decide (HodgeAtoms.equivariantBulkDegree degreeW (e i) % 2 = 1) then 1 else 0)
        (q₁.toMultiset.sort ++ q₂.toMultiset.sort).get)
    (a b : Fin (L + 1)) (d : DW) (mS : Fin ((s + 1) * (L + 1)) →₀ ℕ)
    (r : ℕ) (hr : r ≤ s) (N : ℕ) :
    let oddW := HodgeAtoms.equivariantBulkOdd degreeW
    let degS (x : Fin ((s + 1) * (L + 1))) : ℕ := HodgeAtoms.equivariantBulkDegree degreeW (e x)
    let oddS (x : Fin ((s + 1) * (L + 1))) : Bool := decide (degS x % 2 = 1)
    let aS : Fin ((s + 1) * (L + 1)) := ⟨(s - r) * (L + 1) + a.1, by
      calc (s - r) * (L + 1) + a.1
          < (s - r) * (L + 1) + (L + 1) := Nat.add_lt_add_left a.isLt _
        _ = (s - r + 1) * (L + 1) := by rw [Nat.succ_mul]
        _ ≤ (s + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)⟩
    let bS_idx : Fin ((s + 1) * (L + 1)) := ⟨b.1, by
      calc b.1 < L + 1 := b.isLt
        _ = 1 * (L + 1) := (Nat.one_mul _).symm
        _ ≤ (s + 1) * (L + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos s)⟩
    c * (∑ p ∈ Finset.antidiagonal d,
         ∑ q ∈ Finset.antidiagonal (mS.mapDomain e),
         ∑ j₁ ∈ Finset.range (N + 1),
           let c₁ := HodgeAtoms.genusZeroFundamentalSolution BW bulkW oddW corW
             (bW a) (decide (degreeW a % 2 = 1)) p.1 q.1 j₁
           let c₂ := HodgeAtoms.genusZeroFundamentalSolution BW bulkW oddW corW
             (bW b) (decide (degreeW b % 2 = 1)) p.2 q.2 (N - j₁)
           let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
           let mulSign : ℤ := HodgeAtoms.bulkKoszulSign (fun i => if oddW i then 1 else 0) word.get
           let oddCount₂ := q.2.toMultiset.toList.countP oddW
           (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
             ∑ t : Fin (L + 1), (bW.repr c₁ t) *
               (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
               BW (bW t) c₂).coeff r =
      ∑ p ∈ Finset.antidiagonal (ι d),
      ∑ q ∈ Finset.antidiagonal mS,
      ∑ j₁ ∈ Finset.range (N + 1),
        let c₁ := HodgeAtoms.genusZeroFundamentalSolution Bs (fun i => bS i) oddS corS
          (bS aS) (oddS aS) p.1 q.1 j₁
        let c₂ := HodgeAtoms.genusZeroFundamentalSolution Bs (fun i => bS i) oddS corS
          (bS bS_idx) (oddS bS_idx) p.2 q.2 (N - j₁)
        let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
        let mulSign : ℤ := HodgeAtoms.bulkKoszulSign (fun i => if oddS i then 1 else 0) word.get
        let oddCount₂ := q.2.toMultiset.toList.countP oddS
        (-1 : ℂ) ^ j₁ * (mulSign : ℂ) *
          ∑ t : Fin ((s + 1) * (L + 1)), (bS.repr c₁ t) *
            (-1 : ℂ) ^ ((degS t % 2) * oddCount₂) *
            Bs (bS t) c₂ := by
  intro oddW degS oddS aS bS_idx
  have idx (k : Fin (s + 1)) (o : Fin (L + 1)) :
      equivariantBulkIndex L (e (finProdFinEquiv (k,o))) = (o,k.val) := by
    rw [equivariantBulkIndex_def, he, Nat.add_sub_cancel, finProdFinEquiv_apply_val]
    apply Prod.ext
    · apply Fin.ext
      change (o.val + (L + 1) * k.val) % (L + 1) = o.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt o.isLt]
    · change (o.val + (L + 1) * k.val) / (L + 1) = k.val
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos L), Nat.div_eq_of_lt o.isLt, zero_add]
  have bas (k : Fin (s + 1)) (o : Fin (L + 1)) :
      bS (finProdFinEquiv (k,o)) = res ((X ^ k.val : Polynomial ℂ) • bW o) := by
    rw [hbS, hbulk, idx]
  have par (k : Fin (s + 1)) (o : Fin (L + 1)) :
      degS (finProdFinEquiv (k,o)) % 2 = degreeW o % 2 := by
    simp only [degS, equivariantBulkDegree, idx, Nat.add_mul_mod_self_left]
  let readCoeff : Polynomial ℂ →+ ℂ :=
    { toFun := fun P => c * P.coeff r
      map_zero' := by simp
      map_add' := by intros; rw [coeff_add, mul_add] }
  have inner (x y : HW) (occ : ℕ) :
      readCoeff (∑ o, bW.repr x o * (-1 : Polynomial ℂ) ^ ((degreeW o % 2) * occ) *
        BW (bW o) y) =
      ∑ t, bS.repr (res ((X ^ (s-r) : Polynomial ℂ) • x)) t *
        (-1 : ℂ) ^ ((degS t % 2) * occ) * Bs (bS t) (res y) := by
    exact fsUnit_stage_inner BW Bs res hresC hnil c hP bW degreeW bS degS bas par r hr x y occ
  have down (x y : {a : ℕ // 0 < a} →₀ ℕ) (m : Fin ((s+1)*(L+1)) →₀ ℕ)
      (h : x + y = m.mapDomain e) :
      ∃ u v : Fin ((s+1)*(L+1)) →₀ ℕ, x = u.mapDomain e ∧ y = v.mapDomain e := by
    have hz (i) (hi : i ∉ Set.range e) : x i + y i = 0 := by
      change (x + y) i = 0
      rw [h, Finsupp.mapDomain_of_notMem_range m i hi]
    refine ⟨_, _, (Finsupp.mapDomain_comapDomain e e.injective x ?_).symm,
      (Finsupp.mapDomain_comapDomain e e.injective y ?_).symm⟩
    all_goals
      intro i hi
      have hne := Finsupp.mem_support_iff.mp hi
      by_contra hn
      have := hz i hn
      omega
  have hcount (q : Fin ((s+1)*(L+1)) →₀ ℕ) :
      (q.mapDomain e).toMultiset.toList.countP oddW = q.toMultiset.toList.countP oddS := by
    have ho : (fun i => oddW (e i)) = oddS := by
      funext i
      simp [oddW, oddS, degS, equivariantBulkOdd_apply, Nat.odd_iff]
    rw [toMultiset_toList_countP_eq, toMultiset_toList_countP_eq, toMultiset_countP_mapDomain,
      ← ho]
  have ha : aS = finProdFinEquiv (⟨s-r, by omega⟩,a) := by
    apply Fin.ext
    simp only [aS, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  have hb : bS_idx = finProdFinEquiv (⟨0, Nat.succ_pos s⟩,b) := by
    apply Fin.ext
    simp [bS_idx, finProdFinEquiv_apply_val]
  have pull (j : ℕ) (z : ℤ) (P : Polynomial ℂ) :
      readCoeff ((-1 : Polynomial ℂ)^j * (z : Polynomial ℂ) * P) =
        (-1 : ℂ)^j * (z : ℂ) * readCoeff P := by
    have hz : (-1 : Polynomial ℂ)^j * (z : Polynomial ℂ) = C ((-1 : ℂ)^j * (z : ℂ)) := by
      simp
    rw [hz]
    change c * (C _ * P).coeff r = _ * (c * P.coeff r)
    rw [coeff_C_mul, mul_left_comm]
  change readCoeff _ = _
  rw [fsUnit_stage_sum_antidiagonal ι hι (map_add ι) hdown, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fsUnit_stage_sum_antidiagonal (Finsupp.mapDomain e)
    (Finsupp.mapDomain_injective e.injective) (fun _ _ => Finsupp.mapDomain_add) down, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pull, inner, hcount, hKoszul, ha, hb]
  simp only [oddS, par, bas, pow_zero, one_smul]
  rw [← hGFS, ← hGFS, gfs_smul_input BW bulkW _ corW hsmul]

end HodgeAtoms
