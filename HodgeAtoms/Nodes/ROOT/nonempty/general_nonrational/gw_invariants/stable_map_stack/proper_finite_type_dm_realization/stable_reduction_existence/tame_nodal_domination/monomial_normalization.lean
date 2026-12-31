module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Algebra.Category.Ring.Constructions
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.RingTheory.Node.BaseChange
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import StacksFrontier.RingTheory.DiscreteValuationRing.SeparableSolution.LocalCriteria
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.plane_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.plane_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.pullback

public section

open MvPolynomial Algebra TensorProduct
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- The normalization of one plane monomial model base-changed along an Eisenstein extension
is at worst nodal of relative dimension one: after adjoining the roots of unity that split
the monomial equation, it is a disjoint union of node algebras `xy = unit · ρ^m` (and
smooth affine lines when `b = 0`). -/
noncomputable abbrev monomialPlaneRing (R : Type u) [CommRing R] (π : R) (a b : ℕ) : Type u :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span
    {MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C π}

noncomputable def monomialPlaneMap {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {π : R} {ρ : R'} {a b e : ℕ} (hρpow : ρ ^ e = algebraMap R R' π) :
    monomialPlaneRing R π a b →+* monomialPlaneRing R' (ρ ^ e) a b := by
  let P0 := monomialPlaneRing R π a b
  let A := monomialPlaneRing R' (ρ ^ e) a b
  let relA : MvPolynomial (Fin 2) R' :=
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C (ρ ^ e)
  let xA : Fin 2 → A := fun i => Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i)
  have hCA : ∀ x : R', algebraMap R' A x =
      Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.C x) := by
    intro x
    dsimp only [A, monomialPlaneRing]
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
  have hrelA : xA 0 ^ a * xA 1 ^ b = algebraMap R' A (ρ ^ e) := by
    have hzero : Ideal.Quotient.mk (Ideal.span {relA}) relA = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self relA)
    have hsim : Ideal.Quotient.mk (Ideal.span {relA}) relA =
        xA 0 ^ a * xA 1 ^ b - algebraMap R' A (ρ ^ e) := by
      change Ideal.Quotient.mk (Ideal.span {relA})
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C (ρ ^ e)) = _
      rw [map_sub, map_mul, map_pow, map_pow]
      change xA 0 ^ a * xA 1 ^ b -
          Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.C (ρ ^ e)) = _
      rw [← hCA (ρ ^ e)]
    exact sub_eq_zero.mp (by rw [← hsim]; exact hzero)
  let relP : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C π
  let fP : MvPolynomial (Fin 2) R →ₐ[R] A := MvPolynomial.aeval ![xA 0, xA 1]
  refine Ideal.Quotient.lift (Ideal.span {relP}) fP.toRingHom ?_
  intro y hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [map_mul]
  have hv : fP.toRingHom relP = 0 := by
    dsimp only [fP, relP]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_mul, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmap : algebraMap R A π = algebraMap R' A (ρ ^ e) := by
      change (algebraMap R' A) (algebraMap R R' π) = algebraMap R' A (ρ ^ e)
      rw [← hρpow]
    rw [hmap, ← hrelA, sub_self]
  rw [hv, mul_zero]



lemma isPushout_monomialPlaneRing {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {π : R} {ρ : R'} {a b e : ℕ} (hρpow : ρ ^ e = algebraMap R R' π) :
    let P0 := monomialPlaneRing R π a b
    let A := monomialPlaneRing R' (ρ ^ e) a b
    CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R P0))
      (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (monomialPlaneMap hρpow))
      (CommRingCat.ofHom (algebraMap R' A)) := by
  let P0 := monomialPlaneRing R π a b
  let A := monomialPlaneRing R' (ρ ^ e) a b
  haveI : IsScalarTower R R' R' := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  letI : Algebra R' (R' ⊗[R] P0) := Algebra.TensorProduct.leftAlgebra
  letI : Algebra P0 (R' ⊗[R] P0) := Algebra.TensorProduct.rightAlgebra
  let φ : P0 →+* A := monomialPlaneMap hρpow
  letI : Algebra P0 A := φ.toAlgebra
  let relP : MvPolynomial (Fin 2) R :=
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C π
  let relA : MvPolynomial (Fin 2) R' :=
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C (ρ ^ e)
  let xP : Fin 2 → P0 := fun i => Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.X i)
  let xA : Fin 2 → A := fun i => Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i)
  have hCA : ∀ x : R', algebraMap R' A x =
      Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.C x) := by
    intro x
    dsimp only [A, monomialPlaneRing]
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
  have hrelA : xA 0 ^ a * xA 1 ^ b = algebraMap R' A (ρ ^ e) := by
    have hzero : Ideal.Quotient.mk (Ideal.span {relA}) relA = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self relA)
    have hsim : Ideal.Quotient.mk (Ideal.span {relA}) relA =
        xA 0 ^ a * xA 1 ^ b - algebraMap R' A (ρ ^ e) := by
      change Ideal.Quotient.mk (Ideal.span {relA})
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C (ρ ^ e)) = _
      rw [map_sub, map_mul, map_pow, map_pow]
      change xA 0 ^ a * xA 1 ^ b -
          Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.C (ρ ^ e)) = _
      rw [← hCA (ρ ^ e)]
    exact sub_eq_zero.mp (by rw [← hsim]; exact hzero)
  have hCP : ∀ x : R, algebraMap R P0 x =
      Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.C x) := by
    intro x
    dsimp only [P0, monomialPlaneRing]
    rw [← Ideal.Quotient.mk_algebraMap]
    congr 1
  have hrelP : xP 0 ^ a * xP 1 ^ b = algebraMap R P0 π := by
    have hzero : Ideal.Quotient.mk (Ideal.span {relP}) relP = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self relP)
    have hsim : Ideal.Quotient.mk (Ideal.span {relP}) relP =
        xP 0 ^ a * xP 1 ^ b - algebraMap R P0 π := by
      change Ideal.Quotient.mk (Ideal.span {relP})
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b - MvPolynomial.C π) = _
      rw [map_sub, map_mul, map_pow, map_pow]
      change xP 0 ^ a * xP 1 ^ b -
          Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.C π) = _
      rw [← hCP π]
    exact sub_eq_zero.mp (by rw [← hsim]; exact hzero)
  let evalA : MvPolynomial (Fin 2) R →ₐ[R] A := MvPolynomial.aeval ![xA 0, xA 1]
  have hφ_mk (p : MvPolynomial (Fin 2) R) :
      φ (Ideal.Quotient.mk (Ideal.span {relP}) p) = evalA p := by
    change monomialPlaneMap hρpow (Ideal.Quotient.mk (Ideal.span {relP}) p) = _
    unfold monomialPlaneMap
    rw [Ideal.Quotient.lift_mk]
    rfl
  have hφ_xP (i : Fin 2) : φ (xP i) = xA i := by
    fin_cases i
    · change φ (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.X 0)) = xA 0
      rw [hφ_mk]
      simp [evalA, xA]
    · change φ (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.X 1)) = xA 1
      rw [hφ_mk]
      simp [evalA, xA]
  have hφ_const (r : R) : φ (algebraMap R P0 r) = algebraMap R A r := by
    rw [hCP r]
    rw [hφ_mk]
    simp [evalA, Algebra.compHom]
  let eP : P0 →ₐ[R] A :=
    { toRingHom := φ
      commutes' := fun r => hφ_const r }
  let f : R' ⊗[R] P0 →ₐ[R'] A := (AlgHom.liftEquiv R R' P0 A) eP
  let evalPT : MvPolynomial (Fin 2) R' →ₐ[R'] R' ⊗[R] P0 :=
    MvPolynomial.aeval ![((1 : R') ⊗ₜ[R] xP 0), ((1 : R') ⊗ₜ[R] xP 1)]
  let g : A →ₐ[R'] R' ⊗[R] P0 := by
    refine Ideal.Quotient.liftₐ (Ideal.span {relA}) evalPT ?_
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [map_mul]
    have hv : evalPT relA = 0 := by
      let ev : MvPolynomial (Fin 2) R' →ₐ[R'] R' ⊗[R] P0 :=
        MvPolynomial.aeval ![((1 : R') ⊗ₜ[R] xP 0), ((1 : R') ⊗ₜ[R] xP 1)]
      change ev (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b -
        MvPolynomial.C (ρ ^ e)) = 0
      have hpow (i : Fin 2) (n : ℕ) :
          ev (MvPolynomial.X i ^ n) =
            ((![((1 : R') ⊗ₜ[R] xP 0), ((1 : R') ⊗ₜ[R] xP 1)] :
              Fin 2 → R' ⊗[R] P0) i) ^ n := by
        change ev.toRingHom (MvPolynomial.X i ^ n) = _
        rw [map_pow ev.toRingHom]
        congr 1
        rw [show ev.toRingHom (MvPolynomial.X i) = ev (MvPolynomial.X i) from rfl]
        rw [MvPolynomial.aeval_X]
      rw [map_sub, map_mul, hpow 0 a, hpow 1 b]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [ev]
      rw [MvPolynomial.aeval_C]
      have hprod : ((1 : R') ⊗ₜ[R] xP 0) ^ a * ((1 : R') ⊗ₜ[R] xP 1) ^ b =
          (1 : R') ⊗ₜ[R] (algebraMap R P0 π) := by
        rw [← hrelP]
        simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
          mul_one]
      have halg : ((1 : R') ⊗ₜ[R] (algebraMap R P0 π)) =
          (ρ ^ e) ⊗ₜ[R] (1 : P0) := by
        calc ((1 : R') ⊗ₜ[R] (algebraMap R P0 π))
            = (algebraMap R R' π) ⊗ₜ[R] (1 : P0) := by
              simp [Algebra.algebraMap_eq_smul_one, smul_tmul]
          _ = (ρ ^ e) ⊗ₜ[R] (1 : P0) := by rw [← hρpow]
      rw [hprod, halg, Algebra.TensorProduct.algebraMap_apply]
      simp
    rw [hv]
    exact mul_zero (evalPT c : R' ⊗[R] P0)
  have hgX (i : Fin 2) :
      g (Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i)) =
        (1 : R') ⊗ₜ[R] xP i := by
    change (Ideal.Quotient.liftₐ (Ideal.span {relA}) evalPT _)
      (Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i)) = _
    rw [Ideal.Quotient.liftₐ_apply]
    exact (Ideal.Quotient.lift_mk (I := Ideal.span {relA})
      (a := MvPolynomial.X i) (f := _) _).trans (by fin_cases i <;> simp [evalPT])
  have hf_tmul (p : P0) : f ((1 : R') ⊗ₜ[R] p) = φ p := by
    change (AlgHom.liftEquiv R R' P0 A eP) ((1 : R') ⊗ₜ[R] p) = φ p
    rw [AlgHom.liftEquiv_tmul]
    simp [eP]
  have hfX (i : Fin 2) : f ((1 : R') ⊗ₜ[R] xP i) = xA i := by
    rw [hf_tmul]
    exact hφ_xP i
  have hfg : f.comp g = AlgHom.id R' A := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (g (algebraMap R' A r)) = algebraMap R' A r
      rw [g.commutes, f.commutes]
    · intro i
      change f (g (Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i))) =
        Ideal.Quotient.mk (Ideal.span {relA}) (MvPolynomial.X i)
      rw [hgX i]
      exact hfX i
  have hgf : g.comp f = AlgHom.id R' (R' ⊗[R] P0) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have hp : Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.C r) =
          algebraMap R P0 r := (hCP r).symm
      change g (f (Algebra.TensorProduct.includeRight
        (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.C r)))) =
        Algebra.TensorProduct.includeRight
          (Ideal.Quotient.mk (Ideal.span {relP}) (MvPolynomial.C r))
      rw [hp]
      rw [show (Algebra.TensorProduct.includeRight : P0 →ₐ[R] R' ⊗[R] P0)
          (algebraMap R P0 r) = algebraMap R (R' ⊗[R] P0) r from
        (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := P0)).commutes r]
      rw [Algebra.TensorProduct.algebraMap_apply']
      rw [hf_tmul (algebraMap R P0 r), hφ_const r]
      have hRA : algebraMap R A r = algebraMap R' A (algebraMap R R' r) := rfl
      rw [hRA, g.commutes]
      have hscalar : (algebraMap R R' r) ⊗ₜ[R] (1 : P0) =
          (1 : R') ⊗ₜ[R] algebraMap R P0 r := by
        calc (algebraMap R R' r) ⊗ₜ[R] (1 : P0)
            = (r • (1 : R')) ⊗ₜ[R] (1 : P0) := by
                rw [Algebra.algebraMap_eq_smul_one (R := R) (A := R') r]
          _ = (1 : R') ⊗ₜ[R] (r • (1 : P0)) := by rw [TensorProduct.smul_tmul]
          _ = (1 : R') ⊗ₜ[R] algebraMap R P0 r := by
                rw [Algebra.algebraMap_eq_smul_one (R := R) (A := P0) r]
      calc algebraMap R' (R' ⊗[R] P0) (algebraMap R R' r)
          = (algebraMap R' R' (algebraMap R R' r)) ⊗ₜ[R] (1 : P0) := by
              rw [Algebra.TensorProduct.algebraMap_apply]
        _ = (algebraMap R R' r) ⊗ₜ[R] (1 : P0) := by simp
        _ = (1 : R') ⊗ₜ[R] algebraMap R P0 r := hscalar
    · intro i
      change g (f ((1 : R') ⊗ₜ[R] xP i)) = (1 : R') ⊗ₜ[R] xP i
      rw [hfX i]
      exact hgX i
  let e : R' ⊗[R] P0 ≃ₐ[R'] A := AlgEquiv.ofAlgHom f g hfg hgf
  have hφS : IsScalarTower R P0 A := IsScalarTower.of_algebraMap_eq (fun r => (hφ_const r).symm)
  have he : e.toAlgHom.toRingHom.comp (algebraMap P0 (R' ⊗[R] P0)) = algebraMap P0 A := by
    apply RingHom.ext
    intro p
    change f ((1 : R') ⊗ₜ[R] p) = φ p
    change (AlgHom.liftEquiv R R' P0 A eP) ((1 : R') ⊗ₜ[R] p) = φ p
    rw [AlgHom.liftEquiv_tmul]
    simp [eP]
  have hPush₁ : Algebra.IsPushout R R' P0 A :=
    Algebra.IsPushout.of_equiv (R := R) (R' := R') (S := P0) (S' := R' ⊗[R] P0) e he
  have hPush₂ : Algebra.IsPushout R P0 R' A := Algebra.IsPushout.symm hPush₁
  haveI : Algebra.IsPushout R P0 R' A := hPush₂
  exact CommRingCat.isPushout_of_isPushout R P0 R' A


lemma exists_monomial_localization_pullback {R' K' : Type u} [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    {ρ : R'} (hρ : Irreducible ρ) {a b e : ℕ} :
    let A := monomialPlaneRing R' (ρ ^ e) a b
    let L := Localization.Away (algebraMap R' A ρ)
    ∃ kToL : K' →+* L,
      kToL.comp (algebraMap R' K') = (algebraMap A L).comp (algebraMap R' A) ∧
      IsPullback (Spec.map (CommRingCat.ofHom kToL))
        (Spec.map (CommRingCat.ofHom (algebraMap A L)))
        (Spec.map (CommRingCat.ofHom (algebraMap R' K')))
        (Spec.map (CommRingCat.ofHom (algebraMap R' A))) := by
  let A := monomialPlaneRing R' (ρ ^ e) a b
  let L := Localization.Away (algebraMap R' A ρ)
  haveI hKloc : IsLocalization.Away ρ K' :=
    Stacks.IsDiscreteValuationRing.isLocalization_away_of_isFractionRing R' K' hρ
  let gR'L : R' →+* L := (algebraMap A L).comp (algebraMap R' A)
  have hgUnit : IsUnit (gR'L ρ) := by
    change IsUnit (algebraMap A L (algebraMap R' A ρ))
    exact IsLocalization.Away.algebraMap_isUnit (R := A) (S := L)
      (x := algebraMap R' A ρ)
  let kToL : K' →+* L := IsLocalization.Away.lift (x := ρ) (g := gR'L) hgUnit
  have hkcomp : kToL.comp (algebraMap R' K') = gR'L :=
    IsLocalization.Away.lift_comp (x := ρ) (g := gR'L) hgUnit
  have hM : Submonoid.map (algebraMap R' A) (Submonoid.powers ρ) =
      Submonoid.powers (algebraMap R' A ρ) := by
    ext x
    constructor
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (map_pow (algebraMap R' A) ρ n).symm⟩
    · rintro ⟨n, hx⟩
      exact ⟨ρ ^ n, ⟨n, rfl⟩, (map_pow (algebraMap R' A) ρ n).trans hx⟩
  haveI hLloc : IsLocalization (Submonoid.map (algebraMap R' A)
      (Submonoid.powers ρ)) L := by
    rw [show Submonoid.map (algebraMap R' A) (Submonoid.powers ρ) =
        Submonoid.powers (algebraMap R' A ρ) from hM]
    infer_instance
  have hpush : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R' A))
      (CommRingCat.ofHom (algebraMap R' K'))
      (CommRingCat.ofHom (algebraMap A L))
      (CommRingCat.ofHom kToL) := by
    refine CommRingCat.isPushout_of_isLocalization
      (R := R') (S := A) (Rₘ := K') (Sₘ := L)
      (algebraMap R' A) kToL ?_ (Submonoid.powers ρ)
    ext r : 1
    exact congrArg (fun f : R' →+* L => f r) hkcomp
  have hpb := AlgebraicGeometry.isPullback_SpecMap_of_isPushout
    (f := CommRingCat.ofHom (algebraMap R' A))
    (g := CommRingCat.ofHom (algebraMap R' K'))
    (inl := CommRingCat.ofHom (algebraMap A L))
    (inr := CommRingCat.ofHom kToL) hpush
  refine ⟨kToL, hkcomp, ?_⟩
  exact hpb.flip


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.monomial_normalization"]
theorem monomial_normalization {R R' K' : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [Algebra ℚ R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra R R'] [Algebra R K'] [IsScalarTower R R' K']
    {π : R} (hπ : Irreducible π) {ρ : R'} (hρ : Irreducible ρ) {a b e : ℕ}
    (ha : 0 < a) (he : 0 < e) (hae : a ∣ e) (hbe : b = 0 ∨ b ∣ e)
    (hρpow : ρ ^ e = algebraMap R R' π) :
    let Z0 : Scheme.{u} := Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
      {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))
    let toBase0 : Z0 ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R _))
    let r : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    let toBase : pullback toBase0 r ⟶ Spec (.of R') := pullback.snd toBase0 r
    let gen : pullback (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) toBase ⟶
        pullback toBase0 r := pullback.snd _ _
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (gen.fromNormalization ≫ toBase) := by
  classical
  let P0 : Type u := monomialPlaneRing R π a b
  let A : Type u := monomialPlaneRing R' (ρ ^ e) a b
  let L : Type u := Localization.Away (algebraMap R' A ρ)
  let Z0 : Scheme.{u} := Spec (.of P0)
  let toBase0 : Z0 ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R P0))
  let r : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let X : Scheme.{u} := pullback toBase0 r
  let toBase : X ⟶ Spec (.of R') := pullback.snd toBase0 r
  let s0 : Spec (.of K') ⟶ Spec (.of R') := Spec.map (CommRingCat.ofHom (algebraMap R' K'))
  let Cgen : Scheme.{u} := pullback s0 toBase
  let gen : Cgen ⟶ X := pullback.snd s0 toBase
  change TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
    (gen.fromNormalization ≫ toBase)
  obtain ⟨N, hNcomm, hNR', hNA, htowerRA, hNLalg, htowerANL,
    hint, hloc, hnzd, hred, hnodalN⟩ :=
    exists_plane_normalization (R' := R') (ρ := ρ) (a := a) (b := b) (e := e)
      hρ ha he hae hbe
  letI : CommRing N := hNcomm
  letI : Algebra R' N := hNR'
  letI : Algebra A N := hNA
  haveI : IsScalarTower R' A N := htowerRA
  letI : Algebra N L := hNLalg
  haveI : IsScalarTower A N L := htowerANL
  haveI : IsLocalization.Away (algebraMap R' N ρ) L := hloc
  haveI : IsReduced (N ⧸ Ideal.span {algebraMap R' N ρ}) := hred
  haveI : IsIntegrallyClosedIn N L := IsIntegrallyClosedIn.of_isLocalization_away hnzd
  let gA : Spec (.of A) ⟶ Spec (.of R') :=
    Spec.map (CommRingCat.ofHom (algebraMap R' A))
  have hcomp_AN :
      Spec.map (CommRingCat.ofHom (algebraMap A N)) ≫ gA =
        Spec.map (CommRingCat.ofHom (algebraMap R' N)) := by
    dsimp only [gA]
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact (IsScalarTower.algebraMap_apply R' A N a).symm
  have hNodalA : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (Spec.map (CommRingCat.ofHom (algebraMap A N)) ≫ gA) := by
    rw [hcomp_AN]
    exact hnodalN
  let fLoc : Spec (.of L) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A L))
  have hZ : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (fLoc.fromNormalization ≫ gA) := by
    dsimp only [fLoc]
    exact atWorstNodal_fromNormalization_of_isIntegrallyClosedIn
      (A := A) (N := N) (L := L) (S := Spec (.of R')) gA hNodalA
  have hpushR : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R P0))
      (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (monomialPlaneMap hρpow))
      (CommRingCat.ofHom (algebraMap R' A)) :=
    isPushout_monomialPlaneRing (R := R) (R' := R') (π := π) (ρ := ρ)
      (a := a) (b := b) (e := e) hρpow
  have hpbRing := AlgebraicGeometry.isPullback_SpecMap_of_isPushout
    (f := CommRingCat.ofHom (algebraMap R P0))
    (g := CommRingCat.ofHom (algebraMap R R'))
    (inl := CommRingCat.ofHom (monomialPlaneMap hρpow))
    (inr := CommRingCat.ofHom (algebraMap R' A)) hpushR
  let w : Spec (.of A) ⟶ X := hpbRing.isoPullback.hom
  have hw_toBase : w ≫ toBase = gA := by
    dsimp only [w, toBase, gA]
    exact hpbRing.isoPullback_hom_snd
  obtain ⟨kToL, _hkToL, hLocPB⟩ :=
    exists_monomial_localization_pullback (R' := R') (K' := K') hρ
      (a := a) (b := b) (e := e)
  let topLoc : Spec (.of L) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom kToL)
  have hLocPB' : IsPullback topLoc fLoc s0 gA := by
    simpa only [topLoc, fLoc, s0, gA] using hLocPB
  have hlift : topLoc ≫ s0 = (fLoc ≫ w) ≫ toBase := by
    rw [Category.assoc, hw_toBase]
    exact hLocPB'.w
  let tX : Spec (.of L) ⟶ Cgen := pullback.lift topLoc (fLoc ≫ w) hlift
  have htX_fst : tX ≫ pullback.fst s0 toBase = topLoc :=
    pullback.lift_fst topLoc (fLoc ≫ w) hlift
  have htX_snd : tX ≫ pullback.snd s0 toBase = fLoc ≫ w :=
    pullback.lift_snd topLoc (fLoc ≫ w) hlift
  have sqX : IsPullback tX fLoc gen w := by
    have houter : IsPullback topLoc fLoc s0 (w ≫ toBase) := by
      have h := hLocPB'
      rwa [← hw_toBase] at h
    refine IsPullback.of_right
      (X₁₁ := Spec (.of L)) (X₁₂ := Cgen) (X₁₃ := Spec (.of K'))
      (X₂₁ := Spec (.of A)) (X₂₂ := X) (X₂₃ := Spec (.of R'))
      (h₁₁ := tX) (h₁₂ := pullback.fst s0 toBase)
      (h₂₁ := w) (h₂₂ := toBase)
      (v₁₁ := fLoc) (v₁₂ := gen) (v₁₃ := s0)
      (s := by simpa only [htX_fst] using houter)
      (p := htX_snd)
      (t := IsPullback.of_hasPullback s0 toBase)
  have sqZ : IsPullback (𝟙 (Spec (.of L))) fLoc fLoc (𝟙 (Spec (.of A))) :=
    IsPullback.of_id_fst
  have hFinal0 := atWorstNodal_pullback_fst_fromNormalization
    (S := Spec (.of R')) (X := X) (Z := Spec (.of A)) (C := Cgen)
    (ZK := Spec (.of L)) (W := Spec (.of A)) (WK := Spec (.of L))
    (g := toBase) (h := gA) (jC := gen) (jZ := fLoc) (jW := fLoc)
    (w := w) (u := 𝟙 (Spec (.of A)))
    (tX := tX) (tZ := 𝟙 (Spec (.of L)))
    sqX sqZ (by simpa using hw_toBase) hZ
  haveI : IsIso w := by
    dsimp only [w]
    infer_instance
  haveI : IsIso (pullback.fst gen.fromNormalization w) :=
    (IsPullback.of_hasPullback gen.fromNormalization w).isIso_fst_of_isIso inferInstance
  exact TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.of_comp_surjective
    (pullback.fst gen.fromNormalization w) hFinal0

end HodgeAtoms.Stack
