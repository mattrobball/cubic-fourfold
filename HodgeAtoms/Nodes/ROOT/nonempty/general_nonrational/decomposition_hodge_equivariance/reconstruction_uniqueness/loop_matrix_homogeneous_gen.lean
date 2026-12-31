module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.constant_vector

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "LoopSeries[" parity "," energy "]" =>
  NovikovSeries (SuperMvPowerSeries parity (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ energy

local notation "𝒮(" p "," e ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- Two matrices over the completed loop ring with the same coefficients are equal. -/
theorem loopMatrix_ext_gen
    {D : Type} [AddCommMonoid D] {I : Type} {K : Type} [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) {A B : Matrix I I (𝒮(p,e))}
    (h : ∀ i j d m k z, ((((A i j).coeff d).coeff m).coeff k).coeff z =
      ((((B i j).coeff d).coeff m).coeff k).coeff z) : A = B :=
  Matrix.ext fun i j => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
    HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => h i j d m k z))

/-- Matrix multiplication preserves weighted homogeneity for weights of the form
`gr d + du * k + sum m_j wK_j + wz * z` when the source weight of the left factor equals the
target weight of the right factor. -/
theorem loopSeries_homogeneous_matrix_mul_gen
    {D : Type} [AddCommMonoid D] {I : Type} [Fintype I] {K : Type} [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    {sX tX sY tY : I → ℤ} (hst : sX = tY)
    (X Y : Matrix I I (LoopSeries[p, e]))
    (hX : ∀ i j d m k z,
      ((((X i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sX j - tX i)
    (hY : ∀ i j d m k z,
      ((((Y i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tY i) :
    ∀ i j d m k z,
      (((((X * Y) i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tX i := by
  classical
  subst hst
  let A0 := LaurentSeries (LaurentPolynomial ℂ)
  let G : ℤ → AddSubgroup A0 := fun m =>
    { carrier := {x | ∀ k z, (x.coeff k).coeff z ≠ 0 → du * k + wz * z = m}
      zero_mem' := fun k z hk => absurd rfl hk
      add_mem' := fun {x y} hx hy k z hk => by
        by_cases h : (x.coeff k).coeff z = 0
        · apply hy
          intro hy0
          apply hk
          rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, hy0,
            add_zero]
        · exact hx k z h
      neg_mem' := fun {x} hx k z hk => by
        apply hx
        intro h0
        apply hk
        rw [HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h0, neg_zero] }
  have hcoeff_sum (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → LaurentPolynomial ℂ) (z : ℤ) :
      (∑ q ∈ s, g q).coeff z = ∑ q ∈ s, (g q).coeff z := by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  have hGmul : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j) := by
    intro i j a b ha hb k z hk
    rw [HahnSeries.coeff_mul] at hk
    rw [hcoeff_sum] at hk
    obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hqsum : q.1 + q.2 = k := (Finset.mem_antidiagonal.mp hq).2.2
    have hsupp := AddMonoidAlgebra.support_coeff_mul_subset (a.coeff q.1) (b.coeff q.2)
      (Finsupp.mem_support_iff.2 hqne)
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.mem_add.1 hsupp
    have ha1 := ha q.1 z1 (Finsupp.mem_support_iff.1 hz1)
    have hb2 := hb q.2 z2 (Finsupp.mem_support_iff.1 hz2)
    calc
      du * k + wz * z = du * (q.1 + q.2) + wz * (z1 + z2) := by rw [hqsum, hz12]
      _ = (du * q.1 + wz * z1) + (du * q.2 + wz * z2) := by ring
      _ = i + j := by rw [ha1, hb2]
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let deg : D × (K →₀ ℕ) →+ ℤ := gr.coprod bulk
  have hdeg : ∀ (d : D) (m : K →₀ ℕ),
      deg (d, m) = gr d + m.sum (fun j a => (a : ℤ) * wK j) := fun _ _ => rfl
  have hmul : ∀ (x y : LoopSeries[p, e]) (δ δ' : ℤ),
      (∀ d m k z, ((((x.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ) →
      (∀ d m k z, ((((y.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ') →
      ∀ d m k z, (((((x * y).coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun j a => (a : ℤ) * wK j) + wz * z = δ + δ' := by
    intro x y δ δ' hx hy d m k z hk
    have hxmem : ∀ (d' : D) (m' : K →₀ ℕ),
        (x.coeff d').coeff m' ∈ G (δ - deg (d', m')) := by
      intro d' m' k' z' hk'
      have hw := hx d' m' k' z' (by intro h0; exact hk' h0)
      have hd := hdeg d' m'
      linarith
    have hymem : ∀ (d' : D) (m' : K →₀ ℕ),
        (y.coeff d').coeff m' ∈ G (δ' - deg (d', m')) := by
      intro d' m' k' z' hk'
      have hw := hy d' m' k' z' (by intro h0; exact hk' h0)
      have hd := hdeg d' m'
      linarith
    have hmem := novikovSuper_homogeneous_mul (G := G) hGmul deg hxmem hymem d m
    have hv := hmem k z hk
    have hd := hdeg d m
    linarith
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _
    (fun w : LoopSeries[p, e] =>
      ∀ d m k z, ((((w.coeff d).coeff m).coeff k).coeff z ≠ 0) →
        gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = sY j - tX i)
    ?_ ?_ ?_
  · intro a b ha hb d m k z hk
    by_cases ha0 : ((((a.coeff d).coeff m).coeff k).coeff z) = 0
    · apply hb
      intro hb0
      apply hk
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha0, hb0, add_zero]
    · exact ha d m k z ha0
  · intro d m k z hk
    exfalso
    apply hk
    rw [NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro l _ d m k z hk
    have h := hmul (X i l) (Y l j) (sX l - tX i) (sY j - sX l)
      (fun d' m' k' z' hk' => hX i l d' m' k' z' hk')
      (fun d' m' k' z' hk' => hY l j d' m' k' z' hk') d m k z hk
    linarith

/-- A homogeneous invertible loop matrix has homogeneous inverse with source and
target weights exchanged. Project its inverse onto the required weight in each entry.
Multiplication by the original matrix carries the omitted part off the identity weight. -/
theorem loopSeries_homogeneous_matrix_inverse_gen
    {D : Type} [AddCommMonoid D] {I : Type} [Fintype I] {K : Type} [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (gr : D →+ ℤ) (du wz : ℤ) (wK : K → ℤ)
    {s t : I → ℤ} (A : Matrix I I 𝒮(p,e)) (hu : IsUnit A)
    (hA : ∀ i j d m k z,
      ((((A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = s j - t i) :
    ∀ i j d m k z, ((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z ≠ 0 →
      gr d + du * k + m.sum (fun a b => (b : ℤ) * wK a) + wz * z = t j - s i := by
  classical
  let R := 𝒮(p,e)
  let L := LaurentSeries (LaurentPolynomial ℂ)
  let S := SuperMvPowerSeries p (AlgHom.id L L)
  let bulk : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * wK j
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let w (d : D) (m : K →₀ ℕ) (k z : ℤ) := gr d + du * k + bulk m + wz * z
  let cz (z : ℤ) : LaurentPolynomial ℂ →+ ℂ :=
    { toFun := fun x => x.coeff z
      map_zero' := rfl
      map_add' := fun x y => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
  let ck (k z : ℤ) : L →+ ℂ :=
    { toFun := fun x => cz z (x.coeff k)
      map_zero' := rfl
      map_add' := fun x y => by rw [HahnSeries.coeff_add, map_add] }
  let cm (m : K →₀ ℕ) (k z : ℤ) : S →+ ℂ :=
    { toFun := fun x => ck k z (x.coeff m)
      map_zero' := rfl
      map_add' := fun x y => by rw [SuperMvPowerSeries.coeff_add, map_add] }
  let c (d : D) (m : K →₀ ℕ) (k z : ℤ) : R →+ ℂ :=
    { toFun := fun x => cm m k z (x.coeff d)
      map_zero' := by rw [NovikovSeries.coeff_zero, map_zero]
      map_add' := fun x y => by rw [NovikovSeries.coeff_add, map_add] }
  let B := Ring.inverse A
  let cut (δ : ℤ) (x : R) (d : D) (m : K →₀ ℕ) : L :=
    { coeff := fun k => AddMonoidAlgebra.ofCoeff
        ((((x.coeff d).coeff m).coeff k).coeff.filter (fun z => w d m k z = δ))
      isPWO_support' := ((x.coeff d).coeff m).isPWO_support'.mono fun k hk h0 =>
        hk (by simp [h0, Finsupp.filter_zero]) }
  have cut_zero (δ : ℤ) (x : R) (d : D) (m : K →₀ ℕ)
      (hx : (x.coeff d).coeff m = 0) : cut δ x d m = 0 := by
    apply HahnSeries.ext
    funext k
    simp [cut, hx, Finsupp.filter_zero]
  let proj (δ : ℤ) (x : R) : R :=
    { coeff := fun d =>
        { coeff := cut δ x d
          coeff_eq_zero_of_not_oddSquarefree := fun hm =>
            cut_zero δ x d _ ((x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm) }
      finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
        ⟨fun hx => hd.1 (SuperMvPowerSeries.ext (funext fun m =>
          cut_zero δ x d m (by rw [hx, SuperMvPowerSeries.coeff_zero]))), hd.2⟩ }
  let P : Matrix I I R := Matrix.of fun i j => proj (t j - s i) (B i j)
  have hP (i j : I) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      c d m k z (P i j) = if w d m k z = t j - s i then c d m k z (B i j) else 0 := by
    change ((((B i j).coeff d).coeff m).coeff k).coeff.filter
      (fun l => w d m k l = t j - s i) z = _
    rw [Finsupp.filter_apply]
    rfl
  have hgood : ∀ i j d m k z, c d m k z (P i j) ≠ 0 → w d m k z = t j - s i := by
    intro i j d m k z hn
    exact of_not_not fun h => hn ((hP i j d m k z).trans (ite_eq_right h))
  have hAP := loopSeries_homogeneous_matrix_mul_gen p e gr du wz wK
    (sX := s) (tX := t) (sY := t) (tY := s) rfl A P hA hgood
  have hbad (i j : I) (d : D) (m : K →₀ ℕ) (k z : ℤ)
      (hw : w d m k z = t j - t i) : c d m k z ((A * (B - P)) i j) = 0 := by
    rw [Matrix.mul_apply, map_sum]
    apply Finset.sum_eq_zero
    intro l _
    let x := A i l
    let y := (B - P) l j
    change cm m k z ((x * y).coeff d) = 0
    rw [NovikovSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hd : q.1 + q.2 = d := ((Set.Finite.mem_toFinset _).mp hq).1
    change ck k z (((x.coeff q.1) * (y.coeff q.2)).coeff m) = 0
    by_cases hm : OddSquarefree p m
    · rw [superCoeff_mul _ _ hm, map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hsum : r.1 + r.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      have hprod : ck k z ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2) = 0 := by
        change cz z (((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2).coeff k) = 0
        rw [HahnSeries.coeff_mul, map_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hk : a.1 + a.2 = k := (Finset.mem_antidiagonal.mp ha).2.2
        by_contra hn
        obtain ⟨b, hb, b', hb', hz⟩ := Finset.mem_add.1
          (AddMonoidAlgebra.support_coeff_mul_subset
            (((x.coeff q.1).coeff r.1).coeff a.1) (((y.coeff q.2).coeff r.2).coeff a.2)
            (Finsupp.mem_support_iff.2 hn))
        have hx : w q.1 r.1 a.1 b = s l - t i :=
          hA i l _ _ _ _ (Finsupp.mem_support_iff.1 hb)
        have hy : w q.2 r.2 a.2 b' = t j - s l := by
          dsimp only [w] at hx hw ⊢
          rw [← hd, ← hsum, ← hk, ← hz, map_add, map_add, mul_add, mul_add] at hw
          omega
        have hzero : c q.2 r.2 a.2 b' ((B - P) l j) = 0 := by
          rw [Matrix.sub_apply, map_sub, hP, ite_eq_left hy, sub_self]
        exact Finsupp.mem_support_iff.1 hb' hzero
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with h | h
      · rw [h, one_smul, hprod]
      · rw [h, Units.neg_smul, one_smul, map_neg, hprod, neg_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, map_zero]
  have hright : A * P = 1 := by
    apply loopMatrix_ext_gen p e
    intro i j d m k z
    change c d m k z ((A * P) i j) = c d m k z ((1 : Matrix I I R) i j)
    by_cases hw : w d m k z = t j - t i
    · have h := hbad i j d m k z hw
      rw [mul_sub, show A * B = 1 from Ring.mul_inverse_cancel A hu, Matrix.sub_apply,
        map_sub, sub_eq_zero] at h
      exact h.symm
    · rw [show c d m k z ((A * P) i j) = 0 from
        Classical.byContradiction fun hn => hw (hAP i j d m k z hn), Matrix.one_apply]
      split_ifs with hij
      · subst j
        have hc := loopConstant_coeff p e 1 d m k z
        rw [map_one, map_one, map_one, NovikovSeries.single_zero_one] at hc
        symm
        exact hc.trans (ite_eq_right (by
          rintro ⟨rfl, rfl, rfl, rfl⟩
          exact hw (by simp [w])))
      · rw [map_zero]
  have heq : B = P := by
    change Ring.inverse A = P
    calc
      _ = Ring.inverse A * (A * P) := by rw [hright, mul_one]
      _ = P := Ring.inverse_mul_cancel_left A P hu
  intro i j d m k z hn
  exact hgood i j d m k z (heq ▸ (show c d m k z (B i j) ≠ 0 from hn))

end HodgeAtoms
