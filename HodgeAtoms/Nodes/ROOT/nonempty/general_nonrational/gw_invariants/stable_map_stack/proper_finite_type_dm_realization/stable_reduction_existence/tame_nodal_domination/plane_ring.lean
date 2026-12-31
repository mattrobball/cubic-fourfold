module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.AffineSpace.Line
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Node.BaseChange
import TauCeti.RingTheory.Node.Reduced
import TauCeti.RingTheory.Node.Flat
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Polynomial.Monic.Radical
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRing
import StacksFrontier.RingTheory.GeometricallyReduced.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u

namespace HodgeAtoms.Stack

lemma right_ident_add {G : Type*} [AddCommGroup G] (x y r : G) {a b e d al be m : ℕ} {u v : ℤ}
    (ha : (a : ℤ) = (d : ℤ) * (al : ℤ)) (hb : (b : ℤ) = (d : ℤ) * (be : ℤ))
    (he : (e : ℤ) = (d : ℤ) * (al : ℤ) * (be : ℤ) * (m : ℤ))
    (hrel : (a : ℤ) • x + (b : ℤ) • y = (e : ℤ) • r)
    (hbez : u * (al : ℤ) + v * (be : ℤ) = 1) :
    let yp := y - ((m : ℤ) * (al : ℤ)) • r
    let t := (al : ℤ) • x + (be : ℤ) • yp
    let xh := v • x - u • yp
    let yh := (m : ℤ) • r - v • x + u • yp
    (d : ℤ) • t = 0 ∧ u • t + (be : ℤ) • xh = x ∧ v • t + (al : ℤ) • yh = y := by
  intro yp t xh yh
  have hbez' : (al : ℤ) * u + (be : ℤ) * v = 1 := by linear_combination hbez
  have hbez'' : v * (be : ℤ) + (al : ℤ) * u = 1 := by linear_combination hbez
  constructor
  · have h1 : (d : ℤ) • t = (a : ℤ) • x + (b : ℤ) • y - (e : ℤ) • r := by
      dsimp only [t, yp]
      rw [ha, hb, he]
      match_scalars <;> ring
    rw [h1, hrel, sub_self]
  · constructor
    · dsimp only [t, yp, xh]
      match_scalars
      all_goals try ring
      all_goals try linear_combination hbez
      all_goals try linear_combination (-1 : ℤ) * hbez
      all_goals try linear_combination hbez'
      all_goals try linear_combination hbez''
    · dsimp only [t, yp, yh]
      match_scalars
      all_goals try ring
      all_goals try linear_combination hbez
      all_goals try linear_combination (-1 : ℤ) * hbez
      all_goals try linear_combination hbez'
      all_goals try linear_combination hbez''
      all_goals try linear_combination (-(m : ℤ) * (al : ℤ)) * hbez

lemma left_ident_add {G : Type*} [AddCommGroup G] (x y r T : G) {al be m : ℕ} {u v : ℤ}
    (hrel : x + y = (m : ℤ) • r) (hbez : u * (al : ℤ) + v * (be : ℤ) = 1) :
    let gX := u • T + (be : ℤ) • x
    let gY := v • T + (al : ℤ) • y
    let gR := r
    let Yp := gY - ((m : ℤ) * (al : ℤ)) • gR
    let Tg := (al : ℤ) • gX + (be : ℤ) • Yp
    let Xh := v • gX - u • Yp
    let Yh := (m : ℤ) • gR - v • gX + u • Yp
    Tg = T ∧ Xh = x ∧ Yh = y := by
  intro gX gY gR Yp Tg Xh Yh
  have hbez' : (al : ℤ) * u + (be : ℤ) * v = 1 := by linear_combination hbez
  have hbez'' : v * (be : ℤ) + (al : ℤ) * u = 1 := by linear_combination hbez
  have hy : y = (m : ℤ) • r - x := by
    rw [← hrel]
    abel
  constructor
  · dsimp only [Tg, gX, gY, gR, Yp]
    rw [hy]
    match_scalars
    all_goals try ring
    all_goals try linear_combination hbez
    all_goals try linear_combination hbez'
    all_goals try linear_combination hbez''
    all_goals try linear_combination (-(be : ℤ) * (al : ℤ) * (m : ℤ)) * hbez
  · constructor
    · dsimp only [Xh, gX, gY, gR, Yp]
      rw [hy]
      match_scalars
      all_goals try ring
      all_goals try linear_combination hbez
      all_goals try linear_combination (-1 : ℤ) * hbez
      all_goals try linear_combination hbez'
      all_goals try linear_combination hbez''
      all_goals try linear_combination ((m : ℤ) * (al : ℤ) * u) * hbez
    · dsimp only [Yh, gX, gY, gR, Yp]
      rw [hy]
      match_scalars
      all_goals try ring
      all_goals try linear_combination hbez
      all_goals try linear_combination (-1 : ℤ) * hbez
      all_goals try linear_combination hbez'
      all_goals try linear_combination hbez''
      all_goals try linear_combination ((m : ℤ) * (al : ℤ) * u) * hbez
      all_goals try linear_combination (-(m : ℤ) * (al : ℤ) * (al : ℤ) * u) * hbez

-- multiplicative version via Additive
lemma right_ident_mul {G : Type*} [CommGroup G] (X Y R : G)
    {a b e d al be m : ℕ} {u v : ℤ}
    (ha : (a : ℤ) = (d : ℤ) * (al : ℤ)) (hb : (b : ℤ) = (d : ℤ) * (be : ℤ))
    (he : (e : ℤ) = (d : ℤ) * (al : ℤ) * (be : ℤ) * (m : ℤ))
    (hrel : X ^ (a : ℤ) * Y ^ (b : ℤ) = R ^ (e : ℤ))
    (hbez : u * (al : ℤ) + v * (be : ℤ) = 1) :
    let Yp : G := Y * R ^ (-((m : ℤ) * (al : ℤ)))
    let T : G := X ^ (al : ℤ) * Yp ^ (be : ℤ)
    let xh : G := X ^ v * Yp ^ (-u)
    let yh : G := R ^ (m : ℤ) * X ^ (-v) * Yp ^ u
    T ^ (d : ℤ) = 1 ∧ T ^ u * xh ^ (be : ℤ) = X ∧ T ^ v * yh ^ (al : ℤ) = Y := by
  intro Yp T xh yh
  have hrel' : (a : ℤ) • Additive.ofMul X + (b : ℤ) • Additive.ofMul Y =
      (e : ℤ) • Additive.ofMul R := by
    simpa only [ofMul_mul, ofMul_zpow] using congrArg Additive.ofMul hrel
  have h := right_ident_add (Additive.ofMul X) (Additive.ofMul Y) (Additive.ofMul R)
    ha hb he hrel' hbez
  dsimp only at h
  dsimp only [Yp, T, xh, yh]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.1
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.2.1
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.2.2

lemma left_ident_mul {G : Type*} [CommGroup G] (x y r T : G)
    {al be m : ℕ} {u v : ℤ}
    (hrel : x * y = r ^ (m : ℤ))
    (hbez : u * (al : ℤ) + v * (be : ℤ) = 1) :
    let gX := T ^ u * x ^ (be : ℤ)
    let gY := T ^ v * y ^ (al : ℤ)
    let gR := r
    let Yp := gY * gR ^ (-((m : ℤ) * (al : ℤ)))
    let Tg := gX ^ (al : ℤ) * Yp ^ (be : ℤ)
    let Xh := gX ^ v * Yp ^ (-u)
    let Yh := gR ^ (m : ℤ) * gX ^ (-v) * Yp ^ u
    Tg = T ∧ Xh = x ∧ Yh = y := by
  intro gX gY gR Yp Tg Xh Yh
  have hrel' : Additive.ofMul x + Additive.ofMul y =
      (m : ℤ) • Additive.ofMul r := by
    simpa only [ofMul_mul, ofMul_zpow] using congrArg Additive.ofMul hrel
  have h := left_ident_add (Additive.ofMul x) (Additive.ofMul y) (Additive.ofMul r) (Additive.ofMul T)
    hrel' hbez
  dsimp only at h
  dsimp only [gX, gY, gR, Yp, Tg, Xh, Yh]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.1
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.2.1
  · simpa only [toMul_zsmul, toMul_add, toMul_sub, toMul_neg, toMul_ofMul, toMul_zero,
      mul_zpow, zpow_neg, div_eq_mul_inv] using
      congrArg (fun z : Additive G => z.toMul) h.2.2

/-- The quotient of `AdjoinRoot (X^d - 1)` over a DVR containing `Q` by a uniformizer is
reduced: it is the coordinate ring of the `d`-th roots of unity over the residue field. -/
lemma isReduced_adjoinRoot_quotient {R' : Type u} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Algebra ℚ R']
    {ρ : R'} (hρ : Irreducible ρ) {d : ℕ} (hd : 0 < d) :
    IsReduced (AdjoinRoot (Polynomial.X ^ d - Polynomial.C (1 : R')) ⧸
      Ideal.span {algebraMap R' (AdjoinRoot (Polynomial.X ^ d - Polynomial.C (1 : R'))) ρ}) := by
  let p : Polynomial R' := Polynomial.X ^ d - Polynomial.C (1 : R')
  let S := AdjoinRoot p
  let I : Ideal R' := Ideal.span {ρ}
  have hmax : IsLocalRing.maximalIdeal R' = I :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ρ).mp hρ
  haveI : I.IsMaximal := by rw [← hmax]; infer_instance
  haveI : I.IsPrime := (inferInstance : I.IsMaximal).isPrime
  let k := R' ⧸ I
  haveI : IsDomain k := inferInstance
  haveI : IsPrincipalIdealRing k := by
    refine ⟨fun J => ?_⟩
    letI : (J.comap (Ideal.Quotient.mk I)).IsPrincipal :=
      IsPrincipalIdealRing.principal (R := R') _
    exact Ideal.IsPrincipal.of_comap (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective J
  haveI : UniqueFactorizationMonoid k := inferInstance
  have hdQ : IsUnit ((d : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')
  have hdR' : IsUnit (d : R') := by
    have := hdQ.map (algebraMap ℚ R')
    simpa using this
  let qmap : R' →+* k := Ideal.Quotient.mk I
  have hdk : IsUnit (d : k) := by
    simpa only [map_natCast] using hdR'.map qmap
  have hsep : (Polynomial.X ^ d - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C_unit (R := k) (1 : kˣ) hdk
  have hradElem : IsRadical (Polynomial.X ^ d - Polynomial.C (1 : k)) :=
    hsep.squarefree.isRadical
  have hred_poly : IsReduced (AdjoinRoot (Polynomial.X ^ d - Polynomial.C (1 : k))) :=
    AdjoinRoot.isReduced_iff_isRadical.mpr hradElem
  let e1 : (S ⧸ I.map (algebraMap R' S)) ≃ₐ[k] k ⊗[R'] S :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor (A := R') (B := S) I
  let e2 : k ⊗[R'] S ≃ₐ[k] AdjoinRoot (p.map (algebraMap R' k)) :=
    AdjoinRoot.algebraTensorAlgEquiv (R := R') (T := k) (g := p)
  have hmap : p.map (algebraMap R' k) = Polynomial.X ^ d - Polynomial.C (1 : k) := by
    simp [p]
  have hredR : IsReduced (AdjoinRoot (p.map (algebraMap R' k))) := by
    rw [hmap]; exact hred_poly
  have hred_dom : IsReduced (S ⧸ I.map (algebraMap R' S)) :=
    Stacks.isReduced_of_ringEquiv (e1.trans e2).toRingEquiv hredR
  have hIdeal : I.map (algebraMap R' S) = Ideal.span {algebraMap R' S ρ} := by
    simp [I, Ideal.map_span]
  have hred_dom' : IsReduced (S ⧸ Ideal.span {algebraMap R' S ρ}) := by
    rw [← hIdeal]; exact hred_dom
  simpa [S, p] using hred_dom'

/-- A node algebra `xy = ρ^m` over `S`, with `m > 0`, has reduced special fibre when `S/(ρ)` is
reduced. -/
lemma isReduced_nodeAlgebra_quotient {S : Type u} [CommRing S] (ρ : S) {m : ℕ} (hm : 0 < m)
    (hred : IsReduced (S ⧸ Ideal.span {ρ})) :
    IsReduced (TauCeti.NodeAlgebra S (ρ ^ m) ⧸
      Ideal.span {algebraMap S (TauCeti.NodeAlgebra S (ρ ^ m)) ρ}) := by
  let I : Ideal S := Ideal.span {ρ}
  let k := S ⧸ I
  let N := TauCeti.NodeAlgebra S (ρ ^ m)
  haveI : IsReduced k := hred
  have hI : I.map (algebraMap S N) = Ideal.span {algebraMap S N ρ} := by
    simp [I, Ideal.map_span]
  have hq0 : algebraMap S k (ρ ^ m) = 0 := by
    rw [map_pow]
    have h0 : algebraMap S k ρ = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self ρ)
    rw [h0, zero_pow hm.ne']
  let e1 : (N ⧸ I.map (algebraMap S N)) ≃ₐ[k] k ⊗[S] N :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor (A := S) (B := N) I
  let e2 : k ⊗[S] N ≃ₐ[k] TauCeti.NodeAlgebra k (algebraMap S k (ρ ^ m)) :=
    TauCeti.NodeAlgebra.baseChange (R := S) (S := k) (a := ρ ^ m)
  have hredR : IsReduced (TauCeti.NodeAlgebra k (algebraMap S k (ρ ^ m))) := by
    rw [hq0]
    infer_instance
  have hred_dom : IsReduced (N ⧸ I.map (algebraMap S N)) :=
    Stacks.isReduced_of_ringEquiv (e1.trans e2).toRingEquiv hredR
  have hred_dom' : IsReduced (N ⧸ Ideal.span {algebraMap S N ρ}) := by
    rw [← hI]; exact hred_dom
  simpa [N] using hred_dom'

/-- The quotient of a polynomial ring by a constant `ρ` is reduced when `S/(ρ)` is reduced. -/
lemma isReduced_polynomial_quotient {S : Type u} [CommRing S] {ρ : S}
    (hred : IsReduced (S ⧸ Ideal.span {ρ})) :
    IsReduced (Polynomial S ⧸ Ideal.span {Polynomial.C ρ}) := by
  let k := S ⧸ Ideal.span {ρ}
  haveI : IsReduced k := hred
  let f : S →+* k := Ideal.Quotient.mk (Ideal.span {ρ})
  have hker : RingHom.ker f = Ideal.span {ρ} := Ideal.mk_ker
  let liftMap : Polynomial S →+* Polynomial k := Polynomial.mapRingHom f
  have hkerPoly : RingHom.ker liftMap = Ideal.span {Polynomial.C ρ} := by
    rw [Polynomial.ker_mapRingHom, hker]
    simp [Ideal.map_span]
  let q : Polynomial S ⧸ Ideal.span {Polynomial.C ρ} →+* Polynomial k :=
    Ideal.Quotient.lift (I := Ideal.span {Polynomial.C ρ}) liftMap
      (by intro a ha; rw [← hkerPoly] at ha; simpa using ha)
  have hqinj : Function.Injective q := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [q, Ideal.Quotient.lift_mk] at hxy
    have hsub : liftMap (a - b) = 0 := by rw [map_sub, hxy, sub_self]
    have hmem : a - b ∈ RingHom.ker liftMap := hsub
    rw [hkerPoly] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  haveI : IsReduced (Polynomial k) := Stacks.isReduced_polynomial k
  exact isReduced_of_injective q hqinj

/-- Case `b = 0` of `exists_plane_normalization`. -/
lemma exists_plane_normalization_bzero {R' : Type u} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Algebra ℚ R']
    {ρ : R'} (hρ : Irreducible ρ) {a b e : ℕ}
    (ha : 0 < a) (he : 0 < e) (hae : a ∣ e) (hb : b = 0) :
    let A := MvPolynomial (Fin 2) R' ⧸ Ideal.span
      {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C (ρ ^ e)}
    let L := Localization.Away (algebraMap R' A ρ)
    ∃ (N : Type u) (_ : CommRing N) (_ : Algebra R' N) (_ : Algebra A N) (_ : IsScalarTower R' A N)
      (_ : Algebra N L) (_ : IsScalarTower A N L),
      Algebra.IsIntegral A N ∧ IsLocalization.Away (algebraMap R' N ρ) L ∧
      algebraMap R' N ρ ∈ nonZeroDivisors N ∧
      IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) ∧
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap R' N))) := by
  classical
  subst b
  obtain ⟨m, rfl⟩ := hae
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst m; simp at he
    · exact hpos
  let p : Polynomial R' := Polynomial.X ^ a - Polynomial.C (1 : R')
  let S := AdjoinRoot p
  let T : S := AdjoinRoot.root p
  have hTpow : T ^ a = 1 := by
    have h := AdjoinRoot.root_X_pow_sub_C_pow (R := R') a (1 : R')
    rw [show T ^ a = AdjoinRoot.root p ^ a from rfl, h]
    simp
  have hTunit : IsUnit T := (isUnit_pow_iff ha.ne').mp (by rw [hTpow]; exact isUnit_one)
  let Tu : Sˣ := hTunit.unit
  have hTu : (Tu : S) = T := hTunit.unit_spec
  let rel : MvPolynomial (Fin 2) R' :=
    (MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ 0 - MvPolynomial.C (ρ ^ (a * m))
  let A : Type u := MvPolynomial (Fin 2) R' ⧸ Ideal.span {rel}
  let L := Localization.Away (algebraMap R' A ρ)
  let N := Polynomial S
  let xN : N := Polynomial.C (T * algebraMap R' S (ρ ^ m))
  let yN : N := Polynomial.X
  let f : MvPolynomial (Fin 2) R' →ₐ[R'] N := MvPolynomial.aeval ![xN, yN]
  have hxpow : xN ^ a = algebraMap R' N (ρ ^ (a * m)) := by
    have h1 : xN ^ a = Polynomial.C (algebraMap R' S (ρ ^ (a * m))) := by
      dsimp only [xN]
      rw [← Polynomial.C_pow]
      congr 1
      rw [mul_pow, hTpow, one_mul, ← map_pow, ← pow_mul, Nat.mul_comm m a]
    rw [h1]
    rfl
  have hrel : f rel = 0 := by
    dsimp only [rel, f]
    simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, yN]
    rw [hxpow]
    simp
  let φA_alg : A →ₐ[R'] N :=
    Ideal.Quotient.liftₐ (Ideal.span {rel}) f (by
        intro x hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        rw [map_mul, hrel, mul_zero])
  let φA : A →+* N := φA_alg.toRingHom
  letI : Algebra A N := φA.toAlgebra
  have hcomp : ∀ r : R', algebraMap R' N r = φA (algebraMap R' A r) := by
    intro r
    have hA : algebraMap R' A r =
        Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r) := by
      dsimp only [A]
      rw [← Ideal.Quotient.mk_algebraMap]
      congr 1
    rw [hA]
    have hval : φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r)) =
        f (MvPolynomial.C r) := by
      change φA_alg (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r)) =
        f (MvPolynomial.C r)
      rw [Ideal.Quotient.liftₐ_apply]
      exact Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.C r)
        (f := (f : MvPolynomial (Fin 2) R' →+* N)) _
    rw [hval]
    simp only [f, MvPolynomial.aeval_C]
  have htower1 : IsScalarTower R' A N :=
    IsScalarTower.of_algebraMap_eq (fun r => hcomp r)
  let X_A : A := Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 0)
  let Y_A : A := Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1)
  let ρA : A := algebraMap R' A ρ
  have hCA : ∀ x : R', algebraMap R' A x =
      Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C x) := by
    intro x
    dsimp only [A]
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
  have hrelA : X_A ^ a * Y_A ^ 0 = algebraMap R' A (ρ ^ (a * m)) := by
    have hzero : Ideal.Quotient.mk (Ideal.span {rel}) rel = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self rel)
    have hmk : Ideal.Quotient.mk (Ideal.span {rel}) rel =
        X_A ^ a * Y_A ^ 0 - algebraMap R' A (ρ ^ (a * m)) := by
      simp [rel, X_A, Y_A, A]
      rw [hCA ρ]
    have h : X_A ^ a * Y_A ^ 0 - algebraMap R' A (ρ ^ (a * m)) = 0 := by
      rw [← hmk]; exact hzero
    exact sub_eq_zero.mp h
  have hρUnit : IsUnit (algebraMap A L ρA) :=
    IsLocalization.Away.algebraMap_isUnit (R := A) (S := L) (x := ρA)
  let ρLu : Lˣ := hρUnit.unit
  have hρLu : (ρLu : L) = algebraMap A L ρA := hρUnit.unit_spec
  let X_L : L := algebraMap A L X_A
  let Y_L : L := algebraMap A L Y_A
  have hXpowL : X_L ^ a = (ρLu : L) ^ (a * m) := by
    have h := congrArg (algebraMap A L) hrelA
    have h' : X_L ^ a * Y_L ^ 0 = algebraMap A L (algebraMap R' A (ρ ^ (a * m))) := by
      simpa [X_L, Y_L] using h
    have hRHS : algebraMap A L (algebraMap R' A (ρ ^ (a * m))) = (ρLu : L) ^ (a * m) := by
      rw [map_pow, map_pow, hρLu]
    rw [hRHS, pow_zero, mul_one] at h'
    exact h'
  have hXunit : IsUnit X_L := by
    have hprod : IsUnit (X_L ^ a * Y_L ^ 0) := by
      rw [hXpowL, hρLu]
      rw [pow_zero, mul_one]
      exact hρUnit.pow (a * m)
    have hXa : IsUnit (X_L ^ a) := by simpa using hprod
    exact (isUnit_pow_iff ha.ne').mp hXa
  let XL : Lˣ := hXunit.unit
  have hXL : (XL : L) = X_L := hXunit.unit_spec
  let τ : L := (XL : L) * ((ρLu⁻¹ : Lˣ) : L) ^ m
  have hτpow : τ ^ a = 1 := by
    dsimp only [τ]
    rw [mul_pow, ← pow_mul]
    have hXLpow : (XL : L) ^ a = (ρLu : L) ^ (a * m) := by
      rw [hXL, hXpowL]
    rw [hXLpow, Nat.mul_comm m a, ← mul_pow]
    have hmul : (ρLu : L) * ((ρLu⁻¹ : Lˣ) : L) = 1 := by
      rw [← Units.val_mul]
      simp
    rw [hmul, one_pow]
  let iRL : R' →+* L := (algebraMap A L).comp (algebraMap R' A)
  have hτeval : p.eval₂ iRL τ = 0 := by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [hτpow]
    simp [iRL]
  let φS : S →+* L := AdjoinRoot.lift iRL τ hτeval
  have hφS_root : φS T = τ := by
    dsimp only [φS, T]
    exact AdjoinRoot.lift_root hτeval
  have hφS_of : ∀ r : R', φS (algebraMap R' S r) = iRL r := by
    intro r
    change AdjoinRoot.lift iRL τ hτeval (AdjoinRoot.of p r) = iRL r
    exact AdjoinRoot.lift_of hτeval
  let hφ : N →+* L := Polynomial.eval₂RingHom φS Y_L
  let hNL : Algebra N L := hφ.toAlgebra
  letI : Algebra N L := hNL
  have hX_A : φA X_A = xN := by
    change φA_alg X_A = xN
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.X 0)
      (f := (f : MvPolynomial (Fin 2) R' →+* N)) _).trans (by simp [f, xN])
  have hY_A : φA Y_A = yN := by
    change φA_alg Y_A = yN
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.X 1)
      (f := (f : MvPolynomial (Fin 2) R' →+* N)) _).trans (by simp [f, yN])
  have hcompA : ∀ a : A, hφ (φA a) = algebraMap A L a := by
    let g1 : A →+* L := hφ.comp φA
    let g2 : A →+* L := algebraMap A L
    have hg : g1 = g2 := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change hφ (φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r))) =
          algebraMap A L (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r))
        rw [← hCA r, ← hcomp r]
        have hRN : algebraMap R' N r = Polynomial.C (algebraMap R' S r) := rfl
        rw [hRN]
        change Polynomial.eval₂ φS Y_L (Polynomial.C (algebraMap R' S r)) =
          algebraMap A L (algebraMap R' A r)
        rw [Polynomial.eval₂_C]
        change φS (algebraMap R' S r) = algebraMap A L (algebraMap R' A r)
        rw [hφS_of r]
        rfl
      · intro i
        fin_cases i
        · change hφ (φA X_A) = algebraMap A L X_A
          rw [hX_A]
          change hφ xN = algebraMap A L X_A
          dsimp only [xN, hφ]
          change Polynomial.eval₂ φS Y_L (Polynomial.C (T * algebraMap R' S (ρ ^ m))) =
            algebraMap A L X_A
          rw [Polynomial.eval₂_C]
          change φS (T * algebraMap R' S (ρ ^ m)) = algebraMap A L X_A
          rw [map_mul, hφS_root, hφS_of]
          have hiRLpow : iRL (ρ ^ m) = (ρLu : L) ^ m := by
            dsimp only [iRL, ρA]
            rw [RingHom.comp_apply, map_pow, map_pow, hρLu]
          rw [hiRLpow]
          show τ * (ρLu : L) ^ m = X_L
          dsimp only [τ]
          rw [← hXL]
          have hinvprod : ((ρLu⁻¹ : Lˣ) : L) ^ m * (ρLu : L) ^ m = 1 := by
            rw [← mul_pow]
            have h1 : ((ρLu⁻¹ : Lˣ) : L) * (ρLu : L) = 1 := by
              rw [← Units.val_mul]
              simp
            rw [h1, one_pow]
          calc (XL : L) * ((ρLu⁻¹ : Lˣ) : L) ^ m * (ρLu : L) ^ m
              = (XL : L) * (((ρLu⁻¹ : Lˣ) : L) ^ m * (ρLu : L) ^ m) := by ring
            _ = (XL : L) := by rw [hinvprod, mul_one]
        · change hφ (φA Y_A) = algebraMap A L Y_A
          rw [hY_A]
          change hφ yN = algebraMap A L Y_A
          dsimp only [yN, hφ]
          change Polynomial.eval₂ φS Y_L Polynomial.X = algebraMap A L Y_A
          rw [Polynomial.eval₂_X]
    intro a
    exact congrArg (fun f : A →+* L => f a) hg
  have htower2 : IsScalarTower A N L := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    change algebraMap A L a = hφ (algebraMap A N a)
    exact (hcompA a).symm
  refine ⟨N, inferInstance, inferInstance, inferInstance, htower1, hNL, htower2, ?_, ?_, ?_, ?_, ?_⟩
  · have hTint : IsIntegral A (Polynomial.C T : N) := by
      refine ⟨Polynomial.X ^ a - Polynomial.C (1 : A),
        Polynomial.monic_X_pow_sub_C (1 : A) ha.ne', ?_⟩
      have hTp : (Polynomial.C T : N) ^ a = 1 := by
        rw [← Polynomial.C_pow, hTpow]
        simp
      simp [hTp]
    have hy_eq : yN = algebraMap A N
        (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1)) := by
      change Polynomial.X = φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1))
      have hval : φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1)) =
          f (MvPolynomial.X 1) := by
        change φA_alg (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1)) =
          f (MvPolynomial.X 1)
        rw [Ideal.Quotient.liftₐ_apply]
        exact Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.X 1)
          (f := (f : MvPolynomial (Fin 2) R' →+* N)) _
      rw [hval]
      simp [f, yN]
    have hyint : IsIntegral A yN := by
      rw [hy_eq]
      exact isIntegral_algebraMap
    let A0 : Subalgebra A N := Algebra.adjoin A ({Polynomial.C T, yN} : Set N)
    have hRS : ∀ r : R', algebraMap S N (algebraMap R' S r) = algebraMap R' N r := by
      intro r
      rfl
    have hSimg : ∀ s : S, algebraMap S N s ∈ A0 := by
      intro s
      have hmem : s ∈ Algebra.adjoin R' ({T} : Set S) := by
        rw [AdjoinRoot.adjoinRoot_eq_top]
        trivial
      have hP : ∀ x (hx : x ∈ Algebra.adjoin R' ({T} : Set S)), algebraMap S N x ∈ A0 := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            change Polynomial.C T ∈ A0
            exact Algebra.subset_adjoin (by simp)
        | algebraMap r =>
            have h1 : algebraMap S N (algebraMap R' S r) =
                algebraMap A N (algebraMap R' A r) := by
              rw [hRS r, hcomp r]
              rfl
            rw [h1]
            exact Subalgebra.algebraMap_mem A0 (algebraMap R' A r)
        | add x y hx hy hx' hy' =>
            simpa only [map_add] using A0.add_mem hx' hy'
        | mul x y hx hy hx' hy' =>
            simpa only [map_mul] using A0.mul_mem hx' hy'
      exact hP s hmem
    have hgen : Algebra.adjoin A ({Polynomial.C T, yN} : Set N) = ⊤ := by
      apply le_antisymm le_top
      intro n hn
      have hmemN : n ∈ Algebra.adjoin S ({Polynomial.X} : Set (Polynomial S)) := by
        rw [Polynomial.adjoin_X]
        trivial
      have hP2 : ∀ x (hx : x ∈ Algebra.adjoin S ({Polynomial.X} : Set (Polynomial S))),
          x ∈ A0 := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx =>
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            change yN ∈ A0
            exact Algebra.subset_adjoin (by simp)
        | algebraMap s =>
            change algebraMap S N s ∈ A0
            exact hSimg s
        | add x y hx hy hx' hy' => exact A0.add_mem hx' hy'
        | mul x y hx hy hx' hy' => exact A0.mul_mem hx' hy'
      exact hP2 n hmemN
    have hint_adjoin : Algebra.IsIntegral A A0 := by
      refine Algebra.IsIntegral.adjoin (R := A) (A := N)
        (S := ({Polynomial.C T, yN} : Set N)) ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hTint
      · exact hyint
    rw [show A0 = ⊤ from hgen] at hint_adjoin
    exact Algebra.IsIntegral.of_surjective (Subalgebra.topEquiv (R := A) (A := N)).toAlgHom
      (fun x => ⟨(Subalgebra.topEquiv (R := A) (A := N)).symm x, by simp⟩)
  · -- localization
    let Nloc := Localization.Away (algebraMap R' N ρ)
    let rNu : Nlocˣ :=
      (IsLocalization.Away.algebraMap_isUnit (R := N) (S := Nloc)
        (x := algebraMap R' N ρ)).unit
    have hrNu : (rNu : Nloc) = algebraMap N Nloc (algebraMap R' N ρ) :=
      (IsLocalization.Away.algebraMap_isUnit (R := N) (S := Nloc)
        (x := algebraMap R' N ρ)).unit_spec
    let gA : A →+* Nloc := (algebraMap N Nloc).comp φA
    have hgAunit : IsUnit (gA ρA) := by
      dsimp only [gA, ρA]
      rw [RingHom.comp_apply, ← hcomp ρ]
      rw [← hrNu]
      exact rNu.isUnit
    let gL : L →+* Nloc := IsLocalization.Away.lift (x := ρA) (g := gA) hgAunit
    have hgL_comp : gL.comp (algebraMap A L) = gA :=
      IsLocalization.Away.lift_comp (x := ρA) (g := gA) hgAunit
    have hgL_eq : ∀ a : A, gL (algebraMap A L a) = gA a := by
      intro a
      have := congrArg (fun f : A →+* Nloc => f a) hgL_comp
      simpa [RingHom.comp_apply] using this
    have hgLρ : gL (ρLu : L) = algebraMap N Nloc (algebraMap R' N ρ) := by
      rw [hρLu, hgL_eq]
      dsimp only [gA]
      rw [RingHom.comp_apply, ← hcomp ρ]
    have hmapρ : Units.map gL.toMonoidHom ρLu = rNu := by
      apply Units.ext
      change gL (ρLu : L) = (rNu : Nloc)
      rw [hgLρ, hrNu]
    have hmapρinv : Units.map gL.toMonoidHom (ρLu⁻¹) = rNu⁻¹ := by
      rw [map_inv, hmapρ]
    have hgL_invρ : gL ((ρLu⁻¹ : Lˣ) : L) = ((rNu⁻¹ : Nlocˣ) : Nloc) := by
      have := congrArg (fun u : Nlocˣ => (u : Nloc)) hmapρinv
      simpa [Units.map] using this
    have hgL_XL : gL (XL : L) = algebraMap N Nloc xN := by
      rw [hXL]
      change gL (algebraMap A L X_A) = algebraMap N Nloc xN
      rw [hgL_eq X_A]
      dsimp only [gA]
      rw [RingHom.comp_apply, hX_A]
    have hxN : xN = Polynomial.C T * (algebraMap R' N ρ) ^ m := by
      dsimp only [xN]
      rw [map_mul]
      congr 1
      rw [show (algebraMap R' N) ρ = Polynomial.C (algebraMap R' S ρ) from rfl,
        ← Polynomial.C_pow, ← map_pow]
    have hgLτ : gL τ = algebraMap N Nloc (Polynomial.C T) := by
      dsimp only [τ]
      rw [map_mul, map_pow, hgL_XL, hgL_invρ]
      rw [hxN, map_mul, map_pow]
      rw [← hrNu]
      have hprod : (rNu : Nloc) ^ m * ((rNu⁻¹ : Nlocˣ) : Nloc) ^ m = 1 := by
        rw [← mul_pow]
        have h1 : (rNu : Nloc) * ((rNu⁻¹ : Nlocˣ) : Nloc) = 1 := by
          rw [← Units.val_mul]
          simp
        rw [h1, one_pow]
      calc algebraMap N Nloc (Polynomial.C T) * (rNu : Nloc) ^ m *
            ((rNu⁻¹ : Nlocˣ) : Nloc) ^ m
          = algebraMap N Nloc (Polynomial.C T) *
            ((rNu : Nloc) ^ m * ((rNu⁻¹ : Nlocˣ) : Nloc) ^ m) := by ring
        _ = algebraMap N Nloc (Polynomial.C T) := by rw [hprod, mul_one]
    let gS1 : S →+* Nloc := gL.comp φS
    let gS2 : S →+* Nloc := (algebraMap N Nloc).comp (Polynomial.C : S →+* N)
    have hgS : gS1 = gS2 := by
      apply AdjoinRoot.ringHom_ext
      · ext r
        change gS1 (algebraMap R' S r) = gS2 (algebraMap R' S r)
        dsimp only [gS1, gS2]
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change gL (φS (algebraMap R' S r)) =
          algebraMap N Nloc (Polynomial.C (algebraMap R' S r))
        rw [hφS_of r]
        dsimp only [iRL]
        rw [RingHom.comp_apply, hgL_eq]
        dsimp only [gA]
        rw [RingHom.comp_apply, ← hcomp r]
        rfl
      · change gS1 T = gS2 T
        dsimp only [gS1, gS2]
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change gL (φS T) = algebraMap N Nloc (Polynomial.C T)
        rw [hφS_root, hgLτ]
    have hgL_h : gL.comp hφ = algebraMap N Nloc := by
      apply Polynomial.ringHom_ext
      · intro s
        have hC : (gL.comp hφ) (Polynomial.C s) = gL (φS s) := by
          change gL (hφ (Polynomial.C s)) = gL (φS s)
          congr 1
          change Polynomial.eval₂ φS Y_L (Polynomial.C s) = φS s
          rw [Polynomial.eval₂_C]
        rw [hC]
        have hSs := congrArg (fun f : S →+* Nloc => f s) hgS
        simpa [gS1, gS2, RingHom.comp_apply] using hSs
      · change gL (Polynomial.eval₂ φS Y_L Polynomial.X) = algebraMap N Nloc Polynomial.X
        rw [Polynomial.eval₂_X]
        change gL Y_L = algebraMap N Nloc Polynomial.X
        rw [show Y_L = algebraMap A L Y_A from rfl, hgL_eq Y_A]
        dsimp only [gA]
        rw [RingHom.comp_apply, hY_A]
    refine IsLocalization.Away.mk (r := algebraMap R' N ρ) ?_ ?_ ?_
    · show IsUnit (algebraMap N L (algebraMap R' N ρ))
      change IsUnit (hφ (algebraMap R' N ρ))
      have hρ_eq : algebraMap R' N ρ = algebraMap A N ρA := hcomp ρ
      rw [hρ_eq]
      have := hcompA ρA
      change IsUnit (hφ (φA ρA))
      rw [hcompA ρA]
      exact IsLocalization.Away.algebraMap_isUnit (R := A) (S := L) (x := ρA)
    · intro z
      obtain ⟨n, aA, hz⟩ := IsLocalization.Away.surj (R := A) (S := L) (x := ρA) z
      refine ⟨n, algebraMap A N aA, ?_⟩
      have hNLρ : algebraMap N L (algebraMap R' N ρ) = algebraMap A L ρA := by
        rw [show algebraMap N L = hφ from rfl]
        have hρ_eq : algebraMap R' N ρ = algebraMap A N ρA := hcomp ρ
        rw [hρ_eq]
        exact hcompA ρA
      rw [hNLρ, hz]
      exact IsScalarTower.algebraMap_apply A N L aA
    · intro a b hab
      have hloc : algebraMap N Nloc a = algebraMap N Nloc b := by
        have h := congrArg gL hab
        have ha := congrArg (fun f : N →+* Nloc => f a) hgL_h
        have hb := congrArg (fun f : N →+* Nloc => f b) hgL_h
        simpa [RingHom.comp_apply] using ha.symm.trans (h.trans hb)
      exact IsLocalization.Away.exists_of_eq (x := algebraMap R' N ρ) (S := Nloc) hloc
  · -- nonzerodivisor
    have hfreeS : Module.Free R' S :=
      (Polynomial.monic_X_pow_sub_C (1 : R') ha.ne').free_adjoinRoot
    have hfreeN : Module.Free R' N := Module.Free.trans (R := R') (S := S) (M := N)
    haveI : Module.Flat R' N := Module.Flat.of_free
    have hnzR : ρ ∈ nonZeroDivisors R' := mem_nonZeroDivisors_iff_ne_zero.mpr hρ.ne_zero
    exact Module.Flat.algebraMap_mem_nonZeroDivisors hnzR
  · -- reduced special fibre
    have hredS : IsReduced (S ⧸ Ideal.span {algebraMap R' S ρ}) :=
      isReduced_adjoinRoot_quotient hρ ha
    have hredN : IsReduced (N ⧸ Ideal.span {Polynomial.C (algebraMap R' S ρ)}) :=
      isReduced_polynomial_quotient hredS
    have hρN : algebraMap R' N ρ = Polynomial.C (algebraMap R' S ρ) := rfl
    have hredN' : IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) := by
      rw [hρN]
      exact hredN
    exact hredN'
  · -- nodality
    have haQ : IsUnit ((a : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne')
    have haR' : IsUnit (a : R') := by
      have := haQ.map (algebraMap ℚ R')
      simpa using this
    haveI hEtaleS : Algebra.Etale R' S :=
      Stacks.CyclicCover.etale_adjoinRoot (Q := R') (n := a) (u := (1 : R'))
        ha.ne' haR' (isUnit_one)
    have hsmooth : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S)))) :=
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.of_smooth
        (Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))))
    have hsmooth' : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap S N))) := by
      simpa [N] using hsmooth
    have hnodal0 := hsmooth'.comp_specAlgebraMap (R := R')
    have hcomp_eq :
        Spec.map (CommRingCat.ofHom (algebraMap S N)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R' S)) =
        Spec.map (CommRingCat.ofHom (algebraMap R' N)) := by
      rw [← Spec.map_comp]
      congr 1
    rw [← hcomp_eq]
    exact hnodal0
/-- Factor a pair of positive natural numbers with common multiples `e` into coprime factors
and a Bézout pair of integer coefficients. -/
lemma exists_coprime_factorization {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hae : a ∣ e) (hbe : b ∣ e) :
    ∃ (d al be m : ℕ) (u v : ℤ), 0 < d ∧ 0 < al ∧ 0 < be ∧ 0 < m ∧
      a = d * al ∧ b = d * be ∧ e = d * al * be * m ∧
      u * (al : ℤ) + v * (be : ℤ) = 1 := by
  let d := Nat.gcd a b
  have hdvd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hdvd_b : d ∣ b := Nat.gcd_dvd_right a b
  let al := a / d
  let be := b / d
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_a ha
  have ha_eq : a = d * al := (Nat.mul_div_cancel' hdvd_a).symm
  have hb_eq : b = d * be := (Nat.mul_div_cancel' hdvd_b).symm
  have halpos : 0 < al := by
    rcases Nat.eq_zero_or_pos al with h0 | hpos
    · have ha0 : a = 0 := by rw [ha_eq, h0, mul_zero]
      omega
    · exact hpos
  have hbepos : 0 < be := by
    rcases Nat.eq_zero_or_pos be with h0 | hpos
    · have hb0 : b = 0 := by rw [hb_eq, h0, mul_zero]
      omega
    · exact hpos
  have hcop : Nat.Coprime al be := by
    have h := Nat.coprime_div_gcd_div_gcd hdpos
    simpa [al, be, d] using h
  have hlcm : d * al * be = Nat.lcm a b := by
    have h1 : Nat.lcm a b = d * Nat.lcm al be := by
      rw [ha_eq, hb_eq]
      exact Nat.lcm_mul_left d al be
    rw [h1, hcop.lcm_eq_mul]
    exact mul_assoc d al be
  have hdvd_e : d * al * be ∣ e := by
    rw [hlcm]
    exact Nat.lcm_dvd hae hbe
  obtain ⟨m, hm⟩ := hdvd_e
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst m
      rw [mul_zero] at hm
      omega
    · exact hpos
  have hbez : (Nat.gcdA a b) * (al : ℤ) + (Nat.gcdB a b) * (be : ℤ) = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab a b
    have haZ : (a : ℤ) = (d : ℤ) * (al : ℤ) := by exact_mod_cast ha_eq
    have hbZ : (b : ℤ) = (d : ℤ) * (be : ℤ) := by exact_mod_cast hb_eq
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hgcd' : (d : ℤ) = (a : ℤ) * (Nat.gcdA a b) + (b : ℤ) * (Nat.gcdB a b) := by
      simpa [d] using hgcd
    have heq : (d : ℤ) * 1 =
        (d : ℤ) * ((al : ℤ) * (Nat.gcdA a b) + (be : ℤ) * (Nat.gcdB a b)) := by
      rw [mul_one]
      calc (d : ℤ) = (a : ℤ) * (Nat.gcdA a b) + (b : ℤ) * (Nat.gcdB a b) := hgcd'
        _ = (d : ℤ) * (al : ℤ) * (Nat.gcdA a b) + (d : ℤ) * (be : ℤ) * (Nat.gcdB a b) := by
            rw [haZ, hbZ]
        _ = (d : ℤ) * ((al : ℤ) * (Nat.gcdA a b) + (be : ℤ) * (Nat.gcdB a b)) := by ring
    have hcancel : (al : ℤ) * (Nat.gcdA a b) + (be : ℤ) * (Nat.gcdB a b) = 1 := by
      have h := mul_left_cancel₀ hdZ heq
      exact h.symm
    linear_combination hcancel
  exact ⟨d, al, be, m, Nat.gcdA a b, Nat.gcdB a b, hdpos, halpos, hbepos, hmpos,
    ha_eq, hb_eq, hm, hbez⟩

/-- Case `b > 0` of `exists_plane_normalization`. -/
lemma exists_plane_normalization_bpos {R' : Type u} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Algebra ℚ R']
    {ρ : R'} (hρ : Irreducible ρ) {a b e : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hae : a ∣ e) (hbdvd : b ∣ e) :
    let A := MvPolynomial (Fin 2) R' ⧸ Ideal.span
      {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C (ρ ^ e)}
    let L := Localization.Away (algebraMap R' A ρ)
    ∃ (N : Type u) (_ : CommRing N) (_ : Algebra R' N) (_ : Algebra A N) (_ : IsScalarTower R' A N)
      (_ : Algebra N L) (_ : IsScalarTower A N L),
      Algebra.IsIntegral A N ∧ IsLocalization.Away (algebraMap R' N ρ) L ∧
      algebraMap R' N ρ ∈ nonZeroDivisors N ∧
      IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) ∧
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap R' N))) := by
  classical
  obtain ⟨d, al, be, m, u, v, hdpos, halpos, hbepos, hmpos, haeq, hbeq, heeq, hbez⟩ :=
    exists_coprime_factorization ha hb he hae hbdvd
  subst a; subst b; subst e
  let p : Polynomial R' := Polynomial.X ^ d - Polynomial.C (1 : R')
  let S := AdjoinRoot p
  let T : S := AdjoinRoot.root p
  have hTpow : T ^ d = 1 := by
    have h := AdjoinRoot.root_X_pow_sub_C_pow (R := R') d (1 : R')
    rw [show T ^ d = AdjoinRoot.root p ^ d from rfl, h]
    simp
  have hTunit : IsUnit T := (isUnit_pow_iff hdpos.ne').mp (by rw [hTpow]; exact isUnit_one)
  let Tu : Sˣ := hTunit.unit
  have hTu : (Tu : S) = T := hTunit.unit_spec
  let rel : MvPolynomial (Fin 2) R' :=
    (MvPolynomial.X 0) ^ (d * al) * (MvPolynomial.X 1) ^ (d * be) -
      MvPolynomial.C (ρ ^ (d * al * be * m))
  let A : Type u := MvPolynomial (Fin 2) R' ⧸ Ideal.span {rel}
  let L := Localization.Away (algebraMap R' A ρ)
  haveI : IsScalarTower R' S S := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let qS : S := (algebraMap R' S ρ) ^ m
  let N := TauCeti.NodeAlgebra S qS
  let xN : N := TauCeti.NodeAlgebra.coord qS 0
  let yN : N := TauCeti.NodeAlgebra.coord qS 1
  let tNu : Nˣ := Units.map (algebraMap S N).toMonoidHom Tu
  have htNu : (tNu : N) = algebraMap S N T := by
    change algebraMap S N (Tu : S) = algebraMap S N T
    rw [hTu]
  let xvalN : N := ((tNu ^ u : Nˣ) : N) * xN ^ be
  let yvalN : N := ((tNu ^ v : Nˣ) : N) * yN ^ al
  let f : MvPolynomial (Fin 2) R' →ₐ[R'] N := MvPolynomial.aeval ![xvalN, yvalN]
  have htd : (tNu : N) ^ d = 1 := by
    rw [htNu, ← map_pow, hTpow]
    simp
  have hxyN : xN * yN = (algebraMap R' N ρ) ^ m := by
    dsimp only [xN, yN]
    rw [TauCeti.NodeAlgebra.coord_zero_mul_coord_one]
    dsimp only [qS]
    rw [map_pow, ← IsScalarTower.algebraMap_apply R' S N ρ]
  have hval_zpow (z : ℤ) (n : ℕ) :
      ((tNu ^ z : Nˣ) : N) ^ n = ((tNu ^ (z * (n : ℤ)) : Nˣ) : N) := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
  have hxval_pow : xvalN ^ (d * al) =
      ((tNu ^ (u * ((d * al : ℕ) : ℤ)) : Nˣ) : N) * xN ^ (be * (d * al)) := by
    dsimp only [xvalN]
    rw [mul_pow, hval_zpow, ← pow_mul]
  have hyval_pow : yvalN ^ (d * be) =
      ((tNu ^ (v * ((d * be : ℕ) : ℤ)) : Nˣ) : N) * yN ^ (al * (d * be)) := by
    dsimp only [yvalN]
    rw [mul_pow, hval_zpow, ← pow_mul]
  have hexp : u * ((d * al : ℕ) : ℤ) + v * ((d * be : ℕ) : ℤ) = (d : ℤ) := by
    have h1 : u * ((d * al : ℕ) : ℤ) = (d : ℤ) * (u * (al : ℤ)) := by push_cast; ring
    have h2 : v * ((d * be : ℕ) : ℤ) = (d : ℤ) * (v * (be : ℤ)) := by push_cast; ring
    rw [h1, h2, ← mul_add, hbez, mul_one]
  have htprod :
      ((tNu ^ (u * ((d * al : ℕ) : ℤ)) : Nˣ) : N) *
        ((tNu ^ (v * ((d * be : ℕ) : ℤ)) : Nˣ) : N) = 1 := by
    have hu : tNu ^ (u * ((d * al : ℕ) : ℤ)) *
        tNu ^ (v * ((d * be : ℕ) : ℤ)) = 1 := by
      rw [← zpow_add, hexp]
      rw [show ((d : ℤ)) = ((d : ℕ) : ℤ) from rfl, zpow_natCast]
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using htd
    rw [← Units.val_mul, hu, Units.val_one]
  have hxypow : xN ^ (be * (d * al)) * yN ^ (al * (d * be)) =
      (algebraMap R' N ρ) ^ (d * al * be * m) := by
    have hE1 : be * (d * al) = d * al * be := by ring
    have hE2 : al * (d * be) = d * al * be := by ring
    rw [hE1, hE2, ← mul_pow, hxyN, ← pow_mul]
    congr 1
    ring
  have hrel : f rel = 0 := by
    dsimp only [rel, f]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : xvalN ^ (d * al) * yvalN ^ (d * be) =
        (algebraMap R' N ρ) ^ (d * al * be * m) := by
      rw [hxval_pow, hyval_pow]
      calc (((tNu ^ (u * ((d * al : ℕ) : ℤ)) : Nˣ) : N) * xN ^ (be * (d * al))) *
            (((tNu ^ (v * ((d * be : ℕ) : ℤ)) : Nˣ) : N) * yN ^ (al * (d * be)))
          = (((tNu ^ (u * ((d * al : ℕ) : ℤ)) : Nˣ) : N) *
              ((tNu ^ (v * ((d * be : ℕ) : ℤ)) : Nˣ) : N)) *
              (xN ^ (be * (d * al)) * yN ^ (al * (d * be))) := by ring
        _ = 1 * (algebraMap R' N ρ) ^ (d * al * be * m) := by rw [htprod, hxypow]
        _ = _ := by rw [one_mul]
    rw [hprod, sub_self]
  let φA_alg : A →ₐ[R'] N :=
    Ideal.Quotient.liftₐ (Ideal.span {rel}) f (by
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [map_mul, hrel, mul_zero])
  let φA : A →+* N := φA_alg.toRingHom
  letI : Algebra A N := φA.toAlgebra
  have hcomp : ∀ r : R', algebraMap R' N r = φA (algebraMap R' A r) := by
    intro r
    have hCA : algebraMap R' A r =
        Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r) := by
      dsimp only [A]
      rw [← Ideal.Quotient.mk_algebraMap]
      congr 1
    rw [hCA]
    have hval : φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r)) =
        f (MvPolynomial.C r) := by
      change φA_alg (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r)) =
        f (MvPolynomial.C r)
      rw [Ideal.Quotient.liftₐ_apply]
      exact Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.C r)
        (f := (f : MvPolynomial (Fin 2) R' →+* N)) _
    rw [hval]
    simp only [f, MvPolynomial.aeval_C]
  have htower1 : IsScalarTower R' A N :=
    IsScalarTower.of_algebraMap_eq (fun r => hcomp r)
  let X_A : A := Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 0)
  let Y_A : A := Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.X 1)
  have hX_A : φA X_A = xvalN := by
    change φA_alg X_A = xvalN
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.X 0)
      (f := (f : MvPolynomial (Fin 2) R' →+* N)) _).trans (by simp [f, xvalN])
  have hY_A : φA Y_A = yvalN := by
    change φA_alg Y_A = yvalN
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk (I := Ideal.span {rel}) (a := MvPolynomial.X 1)
      (f := (f : MvPolynomial (Fin 2) R' →+* N)) _).trans (by simp [f, yvalN])
  let ρA : A := algebraMap R' A ρ
  have hCA : ∀ x : R', algebraMap R' A x =
      Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C x) := by
    intro x
    dsimp only [A]
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
  have hrelA : X_A ^ (d * al) * Y_A ^ (d * be) =
      algebraMap R' A (ρ ^ (d * al * be * m)) := by
    have hzero : Ideal.Quotient.mk (Ideal.span {rel}) rel = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self rel)
    have hmk : Ideal.Quotient.mk (Ideal.span {rel}) rel =
        X_A ^ (d * al) * Y_A ^ (d * be) -
          algebraMap R' A (ρ ^ (d * al * be * m)) := by
      simp [rel, X_A, Y_A, A]
      rw [hCA]
    have h : X_A ^ (d * al) * Y_A ^ (d * be) -
        algebraMap R' A (ρ ^ (d * al * be * m)) = 0 := by
      rw [← hmk]; exact hzero
    exact sub_eq_zero.mp h
  have hρUnit : IsUnit (algebraMap A L ρA) :=
    IsLocalization.Away.algebraMap_isUnit (R := A) (S := L) (x := ρA)
  let ρLu : Lˣ := hρUnit.unit
  have hρLu : (ρLu : L) = algebraMap A L ρA := hρUnit.unit_spec
  let X_L : L := algebraMap A L X_A
  let Y_L : L := algebraMap A L Y_A
  have hrelL : X_L ^ (d * al) * Y_L ^ (d * be) =
      (ρLu : L) ^ (d * al * be * m) := by
    have h := congrArg (algebraMap A L) hrelA
    have h' : X_L ^ (d * al) * Y_L ^ (d * be) =
        algebraMap A L (algebraMap R' A (ρ ^ (d * al * be * m))) := by
      simpa [X_L, Y_L] using h
    have hRHS : algebraMap A L (algebraMap R' A (ρ ^ (d * al * be * m))) =
        (ρLu : L) ^ (d * al * be * m) := by
      rw [map_pow, map_pow, hρLu]
    rwa [hRHS] at h'
  have hprodUnit : IsUnit (X_L ^ (d * al) * Y_L ^ (d * be)) := by
    rw [hrelL]
    exact hρUnit.pow _
  have hXunit : IsUnit X_L := by
    have hpow : IsUnit (X_L ^ (d * al)) := isUnit_of_mul_isUnit_left hprodUnit
    exact (isUnit_pow_iff (Nat.mul_pos hdpos halpos).ne').mp hpow
  have hYunit : IsUnit Y_L := by
    have hpow : IsUnit (Y_L ^ (d * be)) := isUnit_of_mul_isUnit_right hprodUnit
    exact (isUnit_pow_iff (Nat.mul_pos hdpos hbepos).ne').mp hpow
  let XU : Lˣ := hXunit.unit
  have hXU : (XU : L) = X_L := hXunit.unit_spec
  let YU : Lˣ := hYunit.unit
  have hYU : (YU : L) = Y_L := hYunit.unit_spec
  have hrelU : XU ^ ((d * al : ℕ) : ℤ) * YU ^ ((d * be : ℕ) : ℤ) =
      ρLu ^ ((d * al * be * m : ℕ) : ℤ) := by
    rw [zpow_natCast, zpow_natCast, zpow_natCast]
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hXU, hYU, hρLu]
    exact hrelL
  let YpU : Lˣ := YU * ρLu ^ (-((m : ℤ) * (al : ℤ)))
  let tU : Lˣ := XU ^ (al : ℤ) * YpU ^ (be : ℤ)
  let xU : Lˣ := XU ^ v * YpU ^ (-u)
  let yU : Lˣ := ρLu ^ (m : ℤ) * XU ^ (-v) * YpU ^ u
  have hb6 : tU ^ (d : ℤ) = 1 ∧
      tU ^ u * xU ^ (be : ℤ) = XU ∧ tU ^ v * yU ^ (al : ℤ) = YU := by
    have h := right_ident_mul (X := XU) (Y := YU) (R := ρLu)
      (a := d * al) (b := d * be) (e := d * al * be * m)
      (d := d) (al := al) (be := be) (m := m) (u := u) (v := v)
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) hrelU hbez
    simpa only [YpU, tU, xU, yU] using h
  have hTdU : tU ^ d = 1 := by
    have h := hb6.1
    rwa [zpow_natCast] at h
  have hTxU : tU ^ u * xU ^ (be : ℤ) = XU := hb6.2.1
  have hTyU : tU ^ v * yU ^ (al : ℤ) = YU := hb6.2.2
  have hxyU : xU * yU = ρLu ^ (m : ℤ) := by
    have h1 : XU ^ v * XU ^ (-v) = 1 := by
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    have h2 : YpU ^ (-u) * YpU ^ u = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    dsimp only [xU, yU]
    calc (XU ^ v * YpU ^ (-u)) * (ρLu ^ (m : ℤ) * XU ^ (-v) * YpU ^ u)
        = ρLu ^ (m : ℤ) * (XU ^ v * XU ^ (-v)) * (YpU ^ (-u) * YpU ^ u) := by ac_rfl
      _ = ρLu ^ (m : ℤ) := by rw [h1, h2, mul_one, mul_one]
  let iRL : R' →+* L := (algebraMap A L).comp (algebraMap R' A)
  have hτeval : p.eval₂ iRL (tU : L) = 0 := by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    have hpow : (tU : L) ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val, hTdU, Units.val_one]
    rw [hpow]
    simp [iRL]
  let φS : S →+* L := AdjoinRoot.lift iRL (tU : L) hτeval
  have hφS_root : φS T = (tU : L) := by
    dsimp only [φS, T]
    exact AdjoinRoot.lift_root hτeval
  have hφS_of : ∀ r : R', φS (algebraMap R' S r) = iRL r := by
    intro r
    change AdjoinRoot.lift iRL (tU : L) hτeval (AdjoinRoot.of p r) = iRL r
    exact AdjoinRoot.lift_of hτeval
  have hφS_qS : φS qS = (ρLu : L) ^ m := by
    dsimp only [qS]
    rw [map_pow, hφS_of]
    have hiRL : iRL ρ = (ρLu : L) := by
      dsimp only [iRL, ρA]
      rw [RingHom.comp_apply, hρLu]
    rw [hiRL]
  have hxbar_ybar : (xU : L) * (yU : L) = φS qS := by
    rw [hφS_qS, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hxyU, zpow_natCast]
  let φN : N →+* L :=
    TauCeti.NodeAlgebra.liftRingHom φS (xU : L) (yU : L) hxbar_ybar
  have hφN_alg (s : S) : φN (algebraMap S N s) = φS s :=
    TauCeti.NodeAlgebra.liftRingHom_algebraMap φS (xU : L) (yU : L) hxbar_ybar s
  have hφN_coord0 : φN xN = (xU : L) := by
    dsimp only [xN]
    rw [TauCeti.NodeAlgebra.liftRingHom_coord]
    rfl
  have hφN_coord1 : φN yN = (yU : L) := by
    dsimp only [yN]
    rw [TauCeti.NodeAlgebra.liftRingHom_coord]
    rfl
  have hφN_tNu : φN (tNu : N) = (tU : L) := by
    rw [htNu, hφN_alg, hφS_root]
  have hφN_tNu_zpow (z : ℤ) :
      φN (((tNu ^ z : Nˣ) : N)) = ((tU ^ z : Lˣ) : L) := by
    have hmap : Units.map φN.toMonoidHom tNu = tU := by
      apply Units.ext
      change φN (tNu : N) = (tU : L)
      exact hφN_tNu
    calc φN (((tNu ^ z : Nˣ) : N))
        = ((Units.map φN.toMonoidHom (tNu ^ z) : Lˣ) : L) := rfl
      _ = (((Units.map φN.toMonoidHom tNu) ^ z : Lˣ) : L) := by rw [map_zpow]
      _ = ((tU ^ z : Lˣ) : L) := by rw [hmap]
  have hφN_xval : φN xvalN = X_L := by
    dsimp only [xvalN]
    rw [map_mul, hφN_tNu_zpow u, map_pow, hφN_coord0]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    have hTx' : tU ^ u * xU ^ be = XU := by
      simpa only [zpow_natCast] using hTxU
    rw [hTx', hXU]
  have hφN_yval : φN yvalN = Y_L := by
    dsimp only [yvalN]
    rw [map_mul, hφN_tNu_zpow v, map_pow, hφN_coord1]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    have hTy' : tU ^ v * yU ^ al = YU := by
      simpa only [zpow_natCast] using hTyU
    rw [hTy', hYU]
  let hφ : N →+* L := φN
  have hφ_xN : hφ xN = (xU : L) := hφN_coord0
  have hφ_yN : hφ yN = (yU : L) := hφN_coord1
  have hφ_alg (s : S) : hφ (algebraMap S N s) = φS s := hφN_alg s
  have hφ_tNu : hφ (tNu : N) = (tU : L) := hφN_tNu
  have hφ_tNu_zpow (z : ℤ) :
      hφ (((tNu ^ z : Nˣ) : N)) = ((tU ^ z : Lˣ) : L) := hφN_tNu_zpow z
  have hφ_xval : hφ xvalN = X_L := hφN_xval
  have hφ_yval : hφ yvalN = Y_L := hφN_yval
  have hcompA : ∀ a : A, hφ (φA a) = algebraMap A L a := by
    let g1 : A →+* L := hφ.comp φA
    let g2 : A →+* L := algebraMap A L
    have hg : g1 = g2 := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change hφ (φA (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r))) =
          algebraMap A L (Ideal.Quotient.mk (Ideal.span {rel}) (MvPolynomial.C r))
        rw [← hCA r, ← hcomp r]
        rw [IsScalarTower.algebraMap_apply R' S N r, hφ_alg, hφS_of r]
        rfl
      · intro i
        fin_cases i
        · change hφ (φA X_A) = algebraMap A L X_A
          rw [hX_A]
          exact hφ_xval
        · change hφ (φA Y_A) = algebraMap A L Y_A
          rw [hY_A]
          exact hφ_yval
    intro a
    exact congrArg (fun f : A →+* L => f a) hg
  let hNL : Algebra N L := hφ.toAlgebra
  letI : Algebra N L := hNL
  have htower2 : IsScalarTower A N L := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    change algebraMap A L a = hφ (algebraMap A N a)
    exact (hcompA a).symm
  refine ⟨N, inferInstance, inferInstance, inferInstance, htower1, hNL, htower2, ?_, ?_, ?_, ?_, ?_⟩
  · -- integrality
    have hTint : IsIntegral A (tNu : N) := by
      refine ⟨Polynomial.X ^ d - Polynomial.C (1 : A),
        Polynomial.monic_X_pow_sub_C (1 : A) hdpos.ne', ?_⟩
      simp [htd]
    let A1 : Subalgebra A N := Algebra.adjoin A ({((tNu : N))} : Set N)
    have hA1int : Algebra.IsIntegral A A1 := by
      refine Algebra.IsIntegral.adjoin (R := A) (A := N)
        (S := ({((tNu : N))} : Set N)) ?_
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact hTint
    have htud : tNu ^ ((d : ℕ) : ℤ) = 1 := by
      apply Units.ext
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact htd
    have hmemy_zpow : ∀ z : ℤ, ((tNu ^ z : Nˣ) : N) ∈ A1 := by
      intro z
      have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
      let n : ℕ := (z % (d : ℤ)).toNat
      have hzn : z % (d : ℤ) = (n : ℤ) := by
        dsimp only [n]
        symm
        exact Int.toNat_of_nonneg (Int.emod_nonneg z hdZ)
      have hzeq : tNu ^ z = tNu ^ n := by
        rw [zpow_eq_zpow_emod z htud, hzn, zpow_natCast]
      rw [hzeq, Units.val_pow_eq_pow_val]
      have hTmem : (tNu : N) ∈ A1 := Algebra.subset_adjoin (by simp)
      exact pow_mem hTmem n
    have hXmem : xvalN ∈ A1 := by
      rw [← hX_A]
      change algebraMap A N X_A ∈ A1
      exact Subalgebra.algebraMap_mem A1 X_A
    have hYmem : yvalN ∈ A1 := by
      rw [← hY_A]
      change algebraMap A N Y_A ∈ A1
      exact Subalgebra.algebraMap_mem A1 Y_A
    have htu_inv : ((tNu ^ (-u) : Nˣ) : N) * ((tNu ^ u : Nˣ) : N) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hxNpow : xN ^ be = ((tNu ^ (-u) : Nˣ) : N) * xvalN := by
      dsimp only [xvalN]
      rw [← mul_assoc, htu_inv, one_mul]
    have hxint_A1 : IsIntegral A1 xN := by
      refine ⟨(Polynomial.X ^ be - Polynomial.C
          (⟨((tNu ^ (-u) : Nˣ) : N) * xvalN, A1.mul_mem (hmemy_zpow (-u)) hXmem⟩ : A1)
          : Polynomial A1),
        Polynomial.monic_X_pow_sub_C (R := A1) _ hbepos.ne', ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have hcoeff : algebraMap A1 N
          (⟨((tNu ^ (-u) : Nˣ) : N) * xvalN, A1.mul_mem (hmemy_zpow (-u)) hXmem⟩ : A1) =
          ((tNu ^ (-u) : Nˣ) : N) * xvalN := rfl
      rw [hcoeff, ← hxNpow]
      simp
    have htu_inv' : ((tNu ^ (-v) : Nˣ) : N) * ((tNu ^ v : Nˣ) : N) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hyNpow : yN ^ al = ((tNu ^ (-v) : Nˣ) : N) * yvalN := by
      dsimp only [yvalN]
      rw [← mul_assoc, htu_inv', one_mul]
    have hyint_A1 : IsIntegral A1 yN := by
      refine ⟨(Polynomial.X ^ al - Polynomial.C
          (⟨((tNu ^ (-v) : Nˣ) : N) * yvalN, A1.mul_mem (hmemy_zpow (-v)) hYmem⟩ : A1)
          : Polynomial A1),
        Polynomial.monic_X_pow_sub_C (R := A1) _ halpos.ne', ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have hcoeff : algebraMap A1 N
          (⟨((tNu ^ (-v) : Nˣ) : N) * yvalN, A1.mul_mem (hmemy_zpow (-v)) hYmem⟩ : A1) =
          ((tNu ^ (-v) : Nˣ) : N) * yvalN := rfl
      rw [hcoeff, ← hyNpow]
      simp
    have hP : ∀ p : A1, IsIntegral A (algebraMap A1 N p) := by
      intro p
      refine IsIntegral.map_of_comp_eq (RingHom.id A) (algebraMap A1 N) ?_
        (Algebra.IsIntegral.isIntegral (R := A) p)
      apply RingHom.ext
      intro a
      rfl
    have hxint : IsIntegral A xN :=
      TauCeti.isIntegral_trans_common (R := A) (P := A1) (L := N) hP hxint_A1
    have hyint : IsIntegral A yN :=
      TauCeti.isIntegral_trans_common (R := A) (P := A1) (L := N) hP hyint_A1
    let B : Subalgebra A N := Algebra.adjoin A ({xN, yN, (tNu : N)} : Set N)
    have hS : ∀ s : S, algebraMap S N s ∈ B := by
      intro s
      have htopS : Algebra.adjoin R' ({T} : Set S) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
      have hs : s ∈ Algebra.adjoin R' ({T} : Set S) := by rw [htopS]; trivial
      refine Algebra.adjoin_induction (s := ({T} : Set S))
        (p := fun x _ => algebraMap S N x ∈ B) ?_ ?_ ?_ ?_ hs
      · intro x hx
        simp only [Set.mem_singleton_iff] at hx
        subst x
        rw [← htNu]
        exact Algebra.subset_adjoin (by simp)
      · intro r
        have h1 : algebraMap S N (algebraMap R' S r) = algebraMap R' N r :=
          (IsScalarTower.algebraMap_apply R' S N r).symm
        rw [h1, hcomp r]
        exact B.algebraMap_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact B.add_mem hx hy
      · intro x y _ _ hx hy
        rw [map_mul]
        exact B.mul_mem hx hy
    have hBtop : B = ⊤ := by
      apply eq_top_iff.mpr
      intro n _
      have htopN : Algebra.adjoin S (Set.range (TauCeti.NodeAlgebra.coord qS)) = ⊤ :=
        TauCeti.NodeAlgebra.adjoin_range_coord qS
      have hn : n ∈ Algebra.adjoin S (Set.range (TauCeti.NodeAlgebra.coord qS)) := by
        rw [htopN]; trivial
      refine Algebra.adjoin_induction (s := Set.range (TauCeti.NodeAlgebra.coord qS))
        (p := fun x _ => x ∈ B) ?_ ?_ ?_ ?_ hn
      · intro x hx
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact Algebra.subset_adjoin (by simp [xN])
        · exact Algebra.subset_adjoin (by simp [yN])
      · intro s
        exact hS s
      · intro x y _ _ hx hy
        exact B.add_mem hx hy
      · intro x y _ _ hx hy
        exact B.mul_mem hx hy
    have hBint : Algebra.IsIntegral A B := by
      refine Algebra.IsIntegral.adjoin (R := A) (A := N) (S := ({xN, yN, (tNu : N)} : Set N)) ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hxint
      · exact hyint
      · exact hTint
    have hNint : Algebra.IsIntegral A N := by
      constructor
      intro x
      have hx : x ∈ B := by rw [hBtop]; trivial
      have hmapint := IsIntegral.map_of_comp_eq (RingHom.id A) (algebraMap B N) (by
        apply RingHom.ext
        intro a
        rfl)
        (Algebra.IsIntegral.isIntegral (R := A) (⟨x, hx⟩ : B))
      simpa using hmapint
    exact hNint
  · -- localization
    let Nloc := Localization.Away (algebraMap R' N ρ)
    let rNu : Nlocˣ :=
      (IsLocalization.Away.algebraMap_isUnit (R := N) (S := Nloc)
        (x := algebraMap R' N ρ)).unit
    have hrNu : (rNu : Nloc) = algebraMap N Nloc (algebraMap R' N ρ) :=
      (IsLocalization.Away.algebraMap_isUnit (R := N) (S := Nloc)
        (x := algebraMap R' N ρ)).unit_spec
    let gA : A →+* Nloc := (algebraMap N Nloc).comp φA
    have hφA_ρ : φA ρA = algebraMap R' N ρ := (hcomp ρ).symm
    have hgAunit : IsUnit (gA ρA) := by
      dsimp only [gA]
      rw [RingHom.comp_apply, hφA_ρ, ← hrNu]
      exact rNu.isUnit
    let gL : L →+* Nloc := IsLocalization.Away.lift (x := ρA) (g := gA) hgAunit
    have hgL_comp : gL.comp (algebraMap A L) = gA :=
      IsLocalization.Away.lift_comp (x := ρA) (g := gA) hgAunit
    have hgL_eq : ∀ a : A, gL (algebraMap A L a) = gA a := by
      intro a
      have := congrArg (fun f : A →+* Nloc => f a) hgL_comp
      simpa [RingHom.comp_apply] using this
    have hgL_XL : gL X_L = algebraMap N Nloc xvalN := by
      dsimp only [X_L]
      rw [hgL_eq X_A]
      dsimp only [gA]
      rw [RingHom.comp_apply, hX_A]
    have hgL_YL : gL Y_L = algebraMap N Nloc yvalN := by
      dsimp only [Y_L]
      rw [hgL_eq Y_A]
      dsimp only [gA]
      rw [RingHom.comp_apply, hY_A]
    have hgL_ρ : gL (ρLu : L) = (rNu : Nloc) := by
      rw [hρLu, hgL_eq ρA]
      dsimp only [gA]
      rw [RingHom.comp_apply, hφA_ρ]
      exact hrNu.symm
    let x0 : Nloc := algebraMap N Nloc xN
    let y0 : Nloc := algebraMap N Nloc yN
    let r0 : Nloc := algebraMap N Nloc (algebraMap R' N ρ)
    have hr0 : (rNu : Nloc) = r0 := hrNu
    have hxy0 : x0 * y0 = r0 ^ m := by
      dsimp only [x0, y0, r0]
      rw [← map_mul, hxyN, map_pow]
    have hxy0unit : IsUnit (x0 * y0) := by
      rw [hxy0, ← hr0]
      exact rNu.isUnit.pow m
    have hX0unit : IsUnit x0 := isUnit_of_mul_isUnit_left hxy0unit
    have hY0unit : IsUnit y0 := isUnit_of_mul_isUnit_right hxy0unit
    let x0U : Nlocˣ := hX0unit.unit
    have hx0U : (x0U : Nloc) = x0 := hX0unit.unit_spec
    let y0U : Nlocˣ := hY0unit.unit
    have hy0U : (y0U : Nloc) = y0 := hY0unit.unit_spec
    let r0U : Nlocˣ := rNu
    let t0U : Nlocˣ := Units.map (algebraMap N Nloc).toMonoidHom tNu
    have ht0U : (t0U : Nloc) = algebraMap N Nloc (tNu : N) := rfl
    have hrel0 : x0U * y0U = r0U ^ (m : ℤ) := by
      apply Units.ext
      rw [Units.val_mul, hx0U, hy0U]
      change x0 * y0 = ((r0U ^ (m : ℤ) : Nlocˣ) : Nloc)
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rw [hr0]
      exact hxy0
    let gX0 : Nlocˣ := t0U ^ u * x0U ^ (be : ℤ)
    let gY0 : Nlocˣ := t0U ^ v * y0U ^ (al : ℤ)
    let gR0 : Nlocˣ := r0U
    let Yp0 : Nlocˣ := gY0 * gR0 ^ (-((m : ℤ) * (al : ℤ)))
    let Tg0 : Nlocˣ := gX0 ^ (al : ℤ) * Yp0 ^ (be : ℤ)
    let Xh0 : Nlocˣ := gX0 ^ v * Yp0 ^ (-u)
    let Yh0 : Nlocˣ := gR0 ^ (m : ℤ) * gX0 ^ (-v) * Yp0 ^ u
    have hid0 : Tg0 = t0U ∧ Xh0 = x0U ∧ Yh0 = y0U := by
      have h := left_ident_mul (x := x0U) (y := y0U) (r := r0U) (T := t0U)
        (al := al) (be := be) (m := m) (u := u) (v := v) hrel0 hbez
      simpa only [gX0, gY0, gR0, Yp0, Tg0, Xh0, Yh0] using h
    have ht0zpow (z : ℤ) :
        algebraMap N Nloc (((tNu ^ z : Nˣ) : N)) = ((t0U ^ z : Nlocˣ) : Nloc) := by
      have hmap : Units.map (algebraMap N Nloc).toMonoidHom tNu = t0U := rfl
      calc algebraMap N Nloc (((tNu ^ z : Nˣ) : N))
          = ((Units.map (algebraMap N Nloc).toMonoidHom (tNu ^ z) : Nlocˣ) : Nloc) := rfl
        _ = (((Units.map (algebraMap N Nloc).toMonoidHom tNu) ^ z : Nlocˣ) : Nloc) := by
              rw [map_zpow]
        _ = ((t0U ^ z : Nlocˣ) : Nloc) := by rw [hmap]
    have hmapXU : Units.map gL.toMonoidHom XU = gX0 := by
      apply Units.ext
      change gL (XU : L) = (gX0 : Nloc)
      rw [hXU, hgL_XL]
      dsimp only [gX0, xvalN]
      rw [map_mul, map_pow, ht0zpow u]
      rw [show ((t0U ^ u * x0U ^ (be : ℤ) : Nlocˣ) : Nloc) =
          ((t0U ^ u : Nlocˣ) : Nloc) * ((x0U ^ be : Nlocˣ) : Nloc) by
        rw [show x0U ^ (be : ℤ) = x0U ^ be by rw [zpow_natCast]]
        rw [Units.val_mul, Units.val_pow_eq_pow_val]]
      congr 1
    have hmapYU : Units.map gL.toMonoidHom YU = gY0 := by
      apply Units.ext
      change gL (YU : L) = (gY0 : Nloc)
      rw [hYU, hgL_YL]
      dsimp only [gY0, yvalN]
      rw [map_mul, map_pow, ht0zpow v]
      rw [show ((t0U ^ v * y0U ^ (al : ℤ) : Nlocˣ) : Nloc) =
          ((t0U ^ v : Nlocˣ) : Nloc) * ((y0U ^ al : Nlocˣ) : Nloc) by
        rw [show y0U ^ (al : ℤ) = y0U ^ al by rw [zpow_natCast]]
        rw [Units.val_mul, Units.val_pow_eq_pow_val]]
      congr 1
    have hmapR : Units.map gL.toMonoidHom ρLu = r0U := by
      apply Units.ext
      change gL (ρLu : L) = (r0U : Nloc)
      rw [hgL_ρ]
    let Lg : Lˣ →* Nlocˣ := Units.map gL.toMonoidHom
    have hLg_tU : Lg tU = t0U := by
      have hcalc : Lg tU = Tg0 := by
        dsimp only [Lg, tU, YpU, Tg0, Yp0, gR0]
        simp only [map_mul, map_zpow, hmapXU, hmapYU, hmapR]
      rw [hcalc, hid0.1]
    have hLg_xU : Lg xU = x0U := by
      have hcalc : Lg xU = Xh0 := by
        dsimp only [Lg, xU, YpU, Xh0, Yp0, gR0]
        simp only [map_mul, map_zpow, hmapXU, hmapYU, hmapR]
      rw [hcalc, hid0.2.1]
    have hLg_yU : Lg yU = y0U := by
      have hcalc : Lg yU = Yh0 := by
        dsimp only [Lg, yU, YpU, Yh0, Yp0, gR0]
        simp only [map_mul, map_zpow, hmapXU, hmapYU, hmapR]
      rw [hcalc, hid0.2.2]
    have hval_tU : gL (tU : L) = (t0U : Nloc) := by
      have := congrArg (fun w : Nlocˣ => (w : Nloc)) hLg_tU
      simpa [Lg] using this
    have hval_xU : gL (xU : L) = x0 := by
      have := congrArg (fun w : Nlocˣ => (w : Nloc)) hLg_xU
      have hx := hx0U
      change gL (xU : L) = x0 at *
      simpa [Lg] using this
    have hval_yU : gL (yU : L) = y0 := by
      have := congrArg (fun w : Nlocˣ => (w : Nloc)) hLg_yU
      have hy := hy0U
      change gL (yU : L) = y0 at *
      simpa [Lg] using this
    let gS1 : S →+* Nloc := gL.comp φS
    let gS2 : S →+* Nloc := (algebraMap N Nloc).comp (algebraMap S N)
    have hgS : gS1 = gS2 := by
      apply AdjoinRoot.ringHom_ext
      · ext r
        change gS1 (algebraMap R' S r) = gS2 (algebraMap R' S r)
        dsimp only [gS1, gS2]
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change gL (φS (algebraMap R' S r)) =
          algebraMap N Nloc (algebraMap S N (algebraMap R' S r))
        rw [hφS_of r]
        change gL (algebraMap A L (algebraMap R' A r)) =
          algebraMap N Nloc (algebraMap S N (algebraMap R' S r))
        rw [hgL_eq (algebraMap R' A r)]
        change algebraMap N Nloc (φA (algebraMap R' A r)) =
          algebraMap N Nloc (algebraMap S N (algebraMap R' S r))
        rw [← hcomp r, IsScalarTower.algebraMap_apply R' S N r]
      · change gS1 T = gS2 T
        dsimp only [gS1, gS2]
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change gL (φS T) = algebraMap N Nloc (algebraMap S N T)
        rw [hφS_root, hval_tU]
        rw [← htNu]
        change (t0U : Nloc) = algebraMap N Nloc (tNu : N)
        exact ht0U
    have hgS_apply (s : S) :
        gL (φS s) = algebraMap N Nloc (algebraMap S N s) := by
      have := congrArg (fun f : S →+* Nloc => f s) hgS
      simpa [gS1, gS2, RingHom.comp_apply] using this
    have hgL_h : gL.comp hφ = algebraMap N Nloc := by
      apply TauCeti.NodeAlgebra.ringHom_ext (q := qS)
      · intro s
        change gL (hφ (algebraMap S N s)) = algebraMap N Nloc (algebraMap S N s)
        rw [hφ_alg s]
        exact hgS_apply s
      · change gL (hφ xN) = algebraMap N Nloc xN
        rw [hφ_xN]
        exact hval_xU
      · change gL (hφ yN) = algebraMap N Nloc yN
        rw [hφ_yN]
        exact hval_yU
    refine IsLocalization.Away.mk (r := algebraMap R' N ρ) ?_ ?_ ?_
    · show IsUnit (algebraMap N L (algebraMap R' N ρ))
      change IsUnit (hφ (algebraMap R' N ρ))
      have hρ_eq : algebraMap R' N ρ = algebraMap A N ρA := hcomp ρ
      rw [hρ_eq]
      change IsUnit (hφ (φA ρA))
      rw [hcompA ρA]
      exact IsLocalization.Away.algebraMap_isUnit (R := A) (S := L) (x := ρA)
    · intro z
      obtain ⟨n, aA, hz⟩ := IsLocalization.Away.surj (R := A) (S := L) (x := ρA) z
      refine ⟨n, algebraMap A N aA, ?_⟩
      have hNLρ : algebraMap N L (algebraMap R' N ρ) = algebraMap A L ρA := by
        change hφ (algebraMap R' N ρ) = algebraMap A L ρA
        rw [hcomp ρ]
        exact hcompA ρA
      rw [hNLρ, hz]
      exact IsScalarTower.algebraMap_apply A N L aA
    · intro a b hab
      have hloc : algebraMap N Nloc a = algebraMap N Nloc b := by
        have h := congrArg gL hab
        have ha := congrArg (fun f : N →+* Nloc => f a) hgL_h
        have hb := congrArg (fun f : N →+* Nloc => f b) hgL_h
        simpa [RingHom.comp_apply] using ha.symm.trans (h.trans hb)
      exact IsLocalization.Away.exists_of_eq (x := algebraMap R' N ρ) (S := Nloc) hloc
  · -- nonzerodivisor
    have hfreeS : Module.Free R' S :=
      (Polynomial.monic_X_pow_sub_C (1 : R') hdpos.ne').free_adjoinRoot
    have hfreeN : Module.Free R' N := Module.Free.trans (R := R') (S := S) (M := N)
    haveI : Module.Flat R' N := Module.Flat.of_free
    have hnzR : ρ ∈ nonZeroDivisors R' := mem_nonZeroDivisors_iff_ne_zero.mpr hρ.ne_zero
    exact Module.Flat.algebraMap_mem_nonZeroDivisors hnzR
  · -- reduced special fibre
    let ρS : S := algebraMap R' S ρ
    have hredS : IsReduced (S ⧸ Ideal.span {ρS}) := by
      simpa only [S, p, ρS] using isReduced_adjoinRoot_quotient hρ hdpos
    have hredN : IsReduced (TauCeti.NodeAlgebra S (ρS ^ m) ⧸
        Ideal.span {algebraMap S (TauCeti.NodeAlgebra S (ρS ^ m)) ρS}) :=
      isReduced_nodeAlgebra_quotient ρS hmpos hredS
    have hρN : algebraMap R' N ρ = algebraMap S N ρS :=
      IsScalarTower.algebraMap_apply R' S N ρ
    have hredN' : IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) := by
      rw [hρN]
      simpa [N, qS, ρS] using hredN
    exact hredN'
  · -- nodality
    have hdQ : IsUnit ((d : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hdpos.ne')
    have hdR' : IsUnit (d : R') := by
      have := hdQ.map (algebraMap ℚ R')
      simpa using this
    haveI hEtaleS : Algebra.Etale R' S :=
      Stacks.CyclicCover.etale_adjoinRoot (Q := R') (n := d) (u := (1 : R'))
        hdpos.ne' hdR' (isUnit_one)
    have hsmooth : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap S N))) := by
      simpa [N] using TauCeti.NodeAlgebra.atWorstNodalOfRelativeDimensionOne qS
    have hnodal0 := hsmooth.comp_specAlgebraMap (R := R')
    have hcomp_eq :
        Spec.map (CommRingCat.ofHom (algebraMap S N)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R' S)) =
        Spec.map (CommRingCat.ofHom (algebraMap R' N)) := by
      rw [← Spec.map_comp]
      congr 1
      ext r
      exact (IsScalarTower.algebraMap_apply R' S N r).symm
    rw [← hcomp_eq]
    exact hnodal0

/-- Normalization of the two-variable monomial model over a DVR containing `Q`. -/
theorem exists_plane_normalization {R' : Type u} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Algebra ℚ R']
    {ρ : R'} (hρ : Irreducible ρ) {a b e : ℕ} (ha : 0 < a) (he : 0 < e) (hae : a ∣ e)
    (hbe : b = 0 ∨ b ∣ e) :
    let A := MvPolynomial (Fin 2) R' ⧸ Ideal.span
      {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C (ρ ^ e)}
    let L := Localization.Away (algebraMap R' A ρ)
    ∃ (N : Type u) (_ : CommRing N) (_ : Algebra R' N) (_ : Algebra A N)
      (_ : IsScalarTower R' A N) (_ : Algebra N L) (_ : IsScalarTower A N L),
      Algebra.IsIntegral A N ∧ IsLocalization.Away (algebraMap R' N ρ) L ∧
      algebraMap R' N ρ ∈ nonZeroDivisors N ∧
      IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) ∧
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        (Spec.map (CommRingCat.ofHom (algebraMap R' N))) := by
  classical
  rcases hbe with hb | hb
  · exact exists_plane_normalization_bzero hρ ha he hae hb
  · exact exists_plane_normalization_bpos hρ ha (Nat.pos_of_dvd_of_pos hb he) he hae hb

end HodgeAtoms.Stack
