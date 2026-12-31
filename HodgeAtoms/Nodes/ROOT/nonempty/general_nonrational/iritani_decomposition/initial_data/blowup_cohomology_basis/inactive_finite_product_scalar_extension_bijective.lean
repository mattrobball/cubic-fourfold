module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.finite_product_scalar_extension_bijective

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Finite-product scalar extension with inactive slots removed: if a sum of a base
term and terms indexed by `I`, constant `0` at inactive indices `¬P ℓ` and with slot
type `ZQ ℓ` at active indices, is bijective over `ℚ`, and on `1 ⊗ₜ[ℚ]` the base and
active terms agree with complex-linear component maps via the scalar-extension
equivalences `κX`, `κZ` (over active indices) and `κB`, then the complex sum over the
active indices only is bijective. -/
@[blueprint "inactive_finite_product_scalar_extension_bijective"]
theorem inactiveFiniteProductScalarExtension_bijective
    {I : Type*} [Fintype I] {P : I → Prop} [DecidablePred P]
    {XQ XC BQ BC : Type*}
    [AddCommGroup XQ] [Module ℚ XQ] [AddCommGroup XC] [Module ℂ XC]
    [AddCommGroup BQ] [Module ℚ BQ] [AddCommGroup BC] [Module ℂ BC]
    {ZQ : I → Type*} {ZC : I → Type*}
    [∀ i, AddCommGroup (ZQ i)] [∀ i, Module ℚ (ZQ i)]
    [∀ i, AddCommGroup (ZC i)] [∀ i, Module ℂ (ZC i)]
    (κX : ℂ ⊗[ℚ] XQ ≃ₗ[ℂ] XC)
    (κZ : ∀ i : {ℓ // P ℓ}, ℂ ⊗[ℚ] ZQ i.val ≃ₗ[ℂ] ZC i.val)
    (κB : ℂ ⊗[ℚ] BQ ≃ₗ[ℂ] BC)
    (u : XQ → BQ)
    (term : ∀ ℓ, (if P ℓ then ZQ ℓ else PUnit) → BQ)
    (hterm0 : ∀ ℓ (_h : ¬P ℓ) (w : if P ℓ then ZQ ℓ else PUnit), term ℓ w = 0)
    (hbij : Function.Bijective
      (fun p : XQ × ∀ ℓ, (if P ℓ then ZQ ℓ else PUnit) =>
        u p.1 + ∑ ℓ, term ℓ (p.2 ℓ)))
    (uC : XC →ₗ[ℂ] BC)
    (termC : ∀ i : {ℓ // P ℓ}, ZC i.val →ₗ[ℂ] BC)
    (hbase : ∀ x : XQ, κB (1 ⊗ₜ[ℚ] u x) = uC (κX (1 ⊗ₜ[ℚ] x)))
    (hterm : ∀ (ℓ : I) (h : P ℓ) (w : if P ℓ then ZQ ℓ else PUnit),
      κB (1 ⊗ₜ[ℚ] term ℓ w) =
        termC ⟨ℓ, h⟩ (κZ ⟨ℓ, h⟩ (1 ⊗ₜ[ℚ] Eq.mp (dite_eq_left h) w))) :
    ∃ F : (XC × ∀ i : {ℓ // P ℓ}, ZC i.val) →ₗ[ℂ] BC,
      Function.Bijective F ∧ ∀ (a : XC) (z : ∀ i : {ℓ // P ℓ}, ZC i.val),
        F (a, z) = uC a + ∑ i, termC i (z i) := by
  classical
  -- Casts along `dite_eq_left`/`dite_eq_right` compose to the identity.
  have extract_fill : ∀ (ℓ : I) (h : P ℓ) (z : ZQ ℓ),
      Eq.mp (show (if P ℓ then ZQ ℓ else PUnit) = ZQ ℓ from dite_eq_left h)
        (Eq.mpr (show (if P ℓ then ZQ ℓ else PUnit) = ZQ ℓ from dite_eq_left h) z) = z := by
    intro ℓ h z
    simp
  have fill_extract : ∀ (ℓ : I) (h : P ℓ) (w : if P ℓ then ZQ ℓ else PUnit),
      Eq.mpr (show (if P ℓ then ZQ ℓ else PUnit) = ZQ ℓ from dite_eq_left h)
        (Eq.mp (show (if P ℓ then ZQ ℓ else PUnit) = ZQ ℓ from dite_eq_left h) w) = w := by
    intro ℓ h w
    simp
  have fill_extract_right : ∀ (ℓ : I) (h : ¬P ℓ) (w : if P ℓ then ZQ ℓ else PUnit),
      Eq.mpr (show (if P ℓ then ZQ ℓ else PUnit) = PUnit from dite_eq_right h)
        (Eq.mp (show (if P ℓ then ZQ ℓ else PUnit) = PUnit from dite_eq_right h) w) = w := by
    intro ℓ h w
    simp
  -- The map `b ↦ κB (1 ⊗ₜ b)` as a `ℚ`-linear map; it is injective.
  letI : Module ℚ BC := RestrictScalars.module ℚ ℂ BC
  let κB1 : BQ →ₗ[ℚ] BC :=
    (κB.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ BQ 1)
  have hκB1 : ∀ b : BQ, κB1 b = κB (1 ⊗ₜ[ℚ] b) := fun b => rfl
  have hκB1inj : Function.Injective κB1 :=
    κB.injective.comp
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := ℂ) BQ)
  -- Additivity of `κ (1 ⊗ₜ ·)` for the component equivalences.
  have hκXadd : ∀ (a b : XQ),
      κX (1 ⊗ₜ[ℚ] (a + b)) = κX (1 ⊗ₜ[ℚ] a) + κX (1 ⊗ₜ[ℚ] b) := by
    intro a b
    rw [TensorProduct.tmul_add, map_add]
  have hκZadd : ∀ (i : {ℓ // P ℓ}) (a b : ZQ i.val),
      κZ i (1 ⊗ₜ[ℚ] (a + b)) = κZ i (1 ⊗ₜ[ℚ] a) + κZ i (1 ⊗ₜ[ℚ] b) := by
    intro i a b
    rw [TensorProduct.tmul_add, map_add]
  -- The equivalence filling inactive slots by `PUnit.unit` and extracting active slots.
  let Efull : (XQ × ∀ ℓ, if P ℓ then ZQ ℓ else PUnit) ≃
      (XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) :=
    { toFun := fun p => (p.1, fun i => Eq.mp (dite_eq_left i.property) (p.2 i.val))
      invFun := fun q => (q.1, fun ℓ => if h : P ℓ then
        Eq.mpr (dite_eq_left h) (q.2 ⟨ℓ, h⟩) else Eq.mpr (dite_eq_right h) PUnit.unit)
      left_inv := by
        intro p
        refine Prod.ext_iff.mpr ⟨rfl, funext fun ℓ => ?_⟩
        by_cases h : P ℓ
        · show (if h' : P ℓ then
            Eq.mpr (dite_eq_left h') (Eq.mp (dite_eq_left h') (p.2 ℓ))
            else Eq.mpr (dite_eq_right h') PUnit.unit) = p.2 ℓ
          simp only [dite_eq_left h]
          exact fill_extract ℓ h (p.2 ℓ)
        · show (if h' : P ℓ then
            Eq.mpr (dite_eq_left h') (Eq.mp (dite_eq_left h') (p.2 ℓ))
            else Eq.mpr (dite_eq_right h') PUnit.unit) = p.2 ℓ
          simp only [dite_eq_right h]
          rw [show PUnit.unit = Eq.mp (dite_eq_right h) (p.2 ℓ) from
            Subsingleton.elim _ _]
          exact fill_extract_right ℓ h (p.2 ℓ)
      right_inv := by
        intro q
        refine Prod.ext_iff.mpr ⟨rfl, funext fun i => ?_⟩
        show Eq.mp (dite_eq_left i.property)
            (if h : P i.val then Eq.mpr (dite_eq_left h) (q.2 ⟨i.val, h⟩)
              else Eq.mpr (dite_eq_right h) PUnit.unit) = q.2 i
        simp only [dite_eq_left i.property]
        exact extract_fill i.val i.property (q.2 i) }
  have hsymm : ∀ (p : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) (ℓ : I) (h : P ℓ),
      (Efull.symm p).2 ℓ = Eq.mpr (dite_eq_left h) (p.2 ⟨ℓ, h⟩) := by
    intro p ℓ h
    show (if h' : P ℓ then Eq.mpr (dite_eq_left h') (p.2 ⟨ℓ, h'⟩)
      else Eq.mpr (dite_eq_right h') PUnit.unit) = _
    simp only [dite_eq_left h]
  -- The active rational function obtained by precomposing with `Efull.symm`.
  let fQ : (XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) → BQ :=
    fun p => u p.1 + ∑ i, term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i))
  have hfQ : ∀ p : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val,
      fQ p = u p.1 + ∑ ℓ, term ℓ ((Efull.symm p).2 ℓ) := by
    intro p
    show u p.1 + ∑ i, term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i)) = _
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype P
      (fun ℓ => term ℓ ((Efull.symm p).2 ℓ)),
      show (∑ i : {ℓ // ¬P ℓ}, term i.val ((Efull.symm p).2 i.val)) = 0 from
        Finset.sum_eq_zero fun i _ => hterm0 i.val i.property _, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsymm p i.val i.property]
  have hfQbij : Function.Bijective fQ := by
    have hfun : fQ =
        (fun p : XQ × ∀ ℓ, (if P ℓ then ZQ ℓ else PUnit) =>
          u p.1 + ∑ ℓ, term ℓ (p.2 ℓ)) ∘ Efull.symm := by
      funext p
      exact hfQ p
    rw [hfun]
    exact hbij.comp Efull.symm.bijective
  -- The complex sum map over active indices.
  let FC : (XC × ∀ i : {ℓ // P ℓ}, ZC i.val) →ₗ[ℂ] BC :=
    uC.comp (LinearMap.fst ℂ _ _) +
      ∑ i, (termC i).comp ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _))
  have hFC : ∀ p : XC × ∀ i : {ℓ // P ℓ}, ZC i.val,
      FC p = uC p.1 + ∑ i, termC i (p.2 i) := by
    intro p
    simp [FC]
  -- The square on `1 ⊗ₜ` for the active rational function.
  have hsquare0 : ∀ p : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val,
      κB1 (fQ p) =
        FC (κX (1 ⊗ₜ[ℚ] p.1), fun i => κZ i (1 ⊗ₜ[ℚ] p.2 i)) := by
    intro p
    rw [hFC, hκB1]
    show κB (1 ⊗ₜ[ℚ] (u p.1 +
        ∑ i, term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i)))) = _
    have hsum : κB (1 ⊗ₜ[ℚ] (u p.1 +
          ∑ i, term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i)))) =
        κB (1 ⊗ₜ[ℚ] u p.1) +
          ∑ i, κB (1 ⊗ₜ[ℚ] term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i))) := by
      rw [← hκB1 (u p.1 +
          ∑ i, term i.val (Eq.mpr (dite_eq_left i.property) (p.2 i))), map_add, map_sum]
      congr 1
    have hterm_eq : (∑ i, κB (1 ⊗ₜ[ℚ] term i.val
          (Eq.mpr (dite_eq_left i.property) (p.2 i)))) =
        ∑ i, termC i (κZ i (1 ⊗ₜ[ℚ] p.2 i)) :=
      Finset.sum_congr rfl fun i _ => by
        have h := hterm i.val i.property (Eq.mpr (dite_eq_left i.property) (p.2 i))
        rw [extract_fill i.val i.property (p.2 i)] at h
        exact h
    rw [hsum, hbase, hterm_eq]
  -- Additivity and preservation of zero of `fQ`, by cancelling `κB1`.
  have hfQadd : ∀ p q : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val, fQ (p + q) = fQ p + fQ q := by
    intro p q
    apply hκB1inj
    rw [hsquare0 (p + q), map_add, hsquare0 p, hsquare0 q]
    have hcomp : (κX (1 ⊗ₜ[ℚ] (p + q).1), fun i => κZ i (1 ⊗ₜ[ℚ] (p + q).2 i)) =
        (κX (1 ⊗ₜ[ℚ] p.1), fun i => κZ i (1 ⊗ₜ[ℚ] p.2 i)) +
          (κX (1 ⊗ₜ[ℚ] q.1), fun i => κZ i (1 ⊗ₜ[ℚ] q.2 i)) := by
      refine Prod.ext_iff.mpr ⟨?_, funext fun i => ?_⟩
      · show κX (1 ⊗ₜ[ℚ] (p.1 + q.1)) = κX (1 ⊗ₜ[ℚ] p.1) + κX (1 ⊗ₜ[ℚ] q.1)
        exact hκXadd p.1 q.1
      · show κZ i (1 ⊗ₜ[ℚ] (p.2 i + q.2 i)) =
          κZ i (1 ⊗ₜ[ℚ] p.2 i) + κZ i (1 ⊗ₜ[ℚ] q.2 i)
        exact hκZadd i (p.2 i) (q.2 i)
    rw [hcomp, map_add]
  have hfQzero : fQ 0 = 0 := by
    apply hκB1inj
    rw [hsquare0 0]
    have hzero : (κX (1 ⊗ₜ[ℚ] (0 : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val).1),
        fun i => κZ i (1 ⊗ₜ[ℚ] (0 : XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val).2 i)) = 0 := by
      refine Prod.ext_iff.mpr ⟨by simp, funext fun i => by simp⟩
    rw [hzero]
    simp only [map_zero]
  -- The rational linear equivalence underlying `fQ`.
  let eQhom : (XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) →+ BQ :=
    { toFun := fQ
      map_zero' := hfQzero
      map_add' := hfQadd }
  let eQlin : (XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) →ₗ[ℚ] BQ := eQhom.toRatLinearMap
  have heQlin : ∀ p, eQlin p = fQ p := fun p => rfl
  let eQ : (XQ × ∀ i : {ℓ // P ℓ}, ZQ i.val) ≃ₗ[ℚ] BQ :=
    LinearEquiv.ofBijective eQlin hfQbij
  have heQ : ∀ p, eQ p = fQ p := fun p => heQlin p
  have hsquare : ∀ (x : XQ) (z : ∀ i : {ℓ // P ℓ}, ZQ i.val),
      FC (κX (1 ⊗ₜ[ℚ] x), fun i => κZ i (1 ⊗ₜ[ℚ] z i)) =
        κB (1 ⊗ₜ[ℚ] eQ (x, z)) := by
    intro x z
    rw [heQ, ← hκB1, hsquare0]
  refine ⟨FC, ?_, fun a z => hFC (a, z)⟩
  exact finiteProductScalarExtension_bijective κX κZ κB eQ FC hsquare

end HodgeAtoms
