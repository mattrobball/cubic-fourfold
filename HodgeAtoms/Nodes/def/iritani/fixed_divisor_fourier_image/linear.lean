module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

variable (F : Type) [TopologicalSpace F]

/-- The normal factors determine the units which represent them. -/
private theorem units_eq {B : Type*} [Ring B] {u u' : ℤ → (Subring.center B)ˣ} {normal : ℤ → B}
    (h : ∀ c, (u c).val.val = normal c) (h' : ∀ c, (u' c).val.val = normal c) : u = u' :=
  funext fun c => Units.ext (Subtype.ext ((h c).trans (h' c).symm))

/-- The output of a fixed-divisor Fourier image in a bulk monomial depends only on the input in
that monomial. In particular the output is unique. -/
@[blueprint "fixed_divisor_fourier_image_unique"]
theorem fixedDivisorFourierImage_unique
    {D L M M' : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f : D → M → B} {f' : D → M' → B}
      {out : L → M → ℤ → OrdinaryCohomologyRing F ℂ}
      {out' : L → M' → ℤ → OrdinaryCohomologyRing F ℂ},
      FixedDivisorFourierImage F coord step base point normal f out →
      FixedDivisorFourierImage F coord step base point normal f' out' →
      ∀ {m : M} {m' : M'}, (∀ d, f d m = f' d m') → ∀ l n, out l m n = out' l m' n := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f f' out out' h h' m m' hff l n
  obtain ⟨units, mode, hu, hm, ho⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp h
  obtain ⟨units', mode', hu', hm', ho'⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f' out').mp h'
  obtain rfl : units = units' := units_eq hu hu'
  have hmode (d : D) (k : ℤ) : mode d m k = mode' d m' k := by
    have h₂ := hm' d m' k
    rw [← hff d] at h₂
    exact regularFixedDivisorKirwanValue_unique F point (hm d m k) h₂
  rw [(ho l m n).2, (ho' l m' n).2]
  exact finsum_congr fun u => by
    dsimp only
    rw [hmode]

/-- Fixed-divisor Fourier images are compatible with pulling back the bulk monomials. -/
@[blueprint "fixed_divisor_fourier_image_reindex"]
theorem fixedDivisorFourierImage_reindex
    {D L M M' : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) (σ : M' → M) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f : D → M → B}
      {out : L → M → ℤ → OrdinaryCohomologyRing F ℂ},
      FixedDivisorFourierImage F coord step base point normal f out →
      FixedDivisorFourierImage F coord step base point normal (fun d m => f d (σ m))
        (fun l m => out l (σ m)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f out h
  obtain ⟨units, mode, hu, hm, ho⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp h
  exact (fixedDivisorFourierImage_def F coord step base point normal _ _).mpr
    ⟨units, fun d m => mode d (σ m), hu, fun d m => hm d (σ m), fun l m => ho l (σ m)⟩

/-- Fixed-divisor Fourier images add. -/
@[blueprint "fixed_divisor_fourier_image_add"]
theorem fixedDivisorFourierImage_add
    {D L M : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f f' : D → M → B}
      {out out' : L → M → ℤ → OrdinaryCohomologyRing F ℂ},
      FixedDivisorFourierImage F coord step base point normal f out →
      FixedDivisorFourierImage F coord step base point normal f' out' →
      FixedDivisorFourierImage F coord step base point normal (f + f') (out + out') := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f f' out out' h h'
  classical
  obtain ⟨units, mode, hu, hm, ho⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp h
  obtain ⟨units', mode', hu', hm', ho'⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f' out').mp h'
  obtain rfl : units = units' := units_eq hu hu'
  refine (fixedDivisorFourierImage_def F coord step base point normal _ _).mpr
    ⟨units, mode + mode', hu, fun d m k => ?_, fun l m n => ?_⟩
  · have key := regularFixedDivisorKirwanValue_add F point (hm d m k) (hm' d m k)
    rw [← mul_add, ← map_add] at key
    exact key
  · have hterm : (fun u : D × ℤ => if coord u.1 + u.2 • step = l then
        ((mode + mode') u.1 m u.2).coeff n else 0) =
        fun u => (if coord u.1 + u.2 • step = l then (mode u.1 m u.2).coeff n else 0) +
          (if coord u.1 + u.2 • step = l then (mode' u.1 m u.2).coeff n else 0) := by
      funext u
      split_ifs
      · rfl
      · exact (add_zero _).symm
    dsimp only
    rw [hterm]
    refine ⟨((ho l m n).1.union (ho' l m n).1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib (ho l m n).1 (ho' l m n).1]
    exact congrArg₂ (· + ·) (ho l m n).2 (ho' l m n).2

/-- Fixed-divisor Fourier images are compatible with complex scalars. -/
@[blueprint "fixed_divisor_fourier_image_smul"]
theorem fixedDivisorFourierImage_smul
    {D L M : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) (c : ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ {point : Subalgebra.center ℂ A} {normal : ℤ → B} {f : D → M → B}
      {out : L → M → ℤ → OrdinaryCohomologyRing F ℂ},
      FixedDivisorFourierImage F coord step base point normal f out →
      FixedDivisorFourierImage F coord step base point normal (c • f) (c • out) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal f out h
  classical
  obtain ⟨units, mode, hu, hm, ho⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp h
  refine (fixedDivisorFourierImage_def F coord step base point normal _ _).mpr
    ⟨units, c • mode, hu, fun d m k => ?_, fun l m n => ?_⟩
  · have key := regularFixedDivisorKirwanValue_smul F point c (hm d m k)
    rw [← mul_smul_comm, ← map_smul] at key
    exact key
  · have hterm : (fun u : D × ℤ => if coord u.1 + u.2 • step = l then
        ((c • mode) u.1 m u.2).coeff n else 0) =
        fun u => c • (if coord u.1 + u.2 • step = l then (mode u.1 m u.2).coeff n else 0) := by
      funext u
      split_ifs
      · rfl
      · exact (smul_zero _).symm
    dsimp only
    rw [hterm]
    refine ⟨(ho l m n).1.subset (Function.support_const_smul_subset c _), ?_⟩
    rw [← smul_finsum' c (ho l m n).1]
    exact congrArg (c • ·) (ho l m n).2

end HodgeAtoms
