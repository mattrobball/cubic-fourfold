module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

theorem odd_iff_of_cast_eq {a b : ℤ} (h : (a : ZMod 2) = b) : Odd a ↔ Odd b := by
  have h1 : a ≡ b [ZMOD 2] := (ZMod.intCast_eq_intCast_iff a b 2).mp h
  have h2 : a % 2 = b % 2 := h1
  rw [Int.odd_iff, Int.odd_iff, h2]

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

/-- The elements of a stage whose homogeneous parts have degrees of the parity `p`. -/
noncomputable def stageParity (n : ℕ) (p : ZMod 2) : AddSubgroup (Stage ω degx pos n) :=
  (⨆ w : {w : ℤ // (w : ZMod 2) = p}, TauCeti.GradedAlgebra.quotientPiece
    (polyGrading degΓ degx).piece (filtration ω degx pos n) w.1).toAddSubgroup

theorem mem_stageParity_iff (n : ℕ) (p : ZMod 2) (x : Stage ω degx pos n) :
    x ∈ stageParity degΓ ω degx pos n p ↔ x ∈ ⨆ w : {w : ℤ // (w : ZMod 2) = p},
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) w.1 := Iff.rfl

theorem mem_stageParity {n : ℕ} {w : ℤ} {p : ZMod 2} (hp : (w : ZMod 2) = p)
    {x : Stage ω degx pos n} (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n) w) :
    x ∈ stageParity degΓ ω degx pos n p :=
  (mem_stageParity_iff degΓ ω degx pos n p x).mpr (Submodule.mem_iSup_of_mem
    (p := fun w : {w : ℤ // (w : ZMod 2) = p} => TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n) w.1) ⟨w, hp⟩ hx)

theorem stageParity_smul (n : ℕ) (p : ZMod 2) (c : ℂ) (x : Stage ω degx pos n)
    (hx : x ∈ stageParity degΓ ω degx pos n p) : c • x ∈ stageParity degΓ ω degx pos n p := by
  rw [mem_stageParity_iff] at *
  exact Submodule.smul_mem _ c hx

theorem stageParity_induction {n : ℕ} {p : ZMod 2} {motive : Stage ω degx pos n → Prop}
    (mem : ∀ w : ℤ, (w : ZMod 2) = p → ∀ x ∈ TauCeti.GradedAlgebra.quotientPiece
      (polyGrading degΓ degx).piece (filtration ω degx pos n) w, motive x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    {x : Stage ω degx pos n} (hx : x ∈ stageParity degΓ ω degx pos n p) : motive x := by
  rw [mem_stageParity_iff] at hx
  exact Submodule.iSup_induction _ (motive := motive) hx (fun w x hx => mem w.1 w.2 x hx) zero add

/-- The sign operator on an element of parity `w`. -/
theorem stageTwist_of_parity (q w : ℤ) (n : ℕ) (x : Stage ω degx pos n)
    (hx : x ∈ stageParity degΓ ω degx pos n w) :
    stageTwist degΓ ω degx pos q n x = (if Odd q ∧ Odd w then (-1 : ℤ) else 1) • x := by
  refine stageParity_induction degΓ ω degx pos (motive := fun x => stageTwist degΓ ω degx pos q n x =
    (if Odd q ∧ Odd w then (-1 : ℤ) else 1) • x) (fun v hv x hx => ?_) (by rw [map_zero, smul_zero])
    (fun x y hx hy => by rw [map_add, smul_add, hx, hy]) hx
  rw [stageTwist_of_mem degΓ ω degx pos q n v x hx]
  simp only [odd_iff_of_cast_eq hv]

theorem one_mem_quotientPiece (n : ℕ) : (1 : Stage ω degx pos n) ∈
    TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n) 0 := by
  have h := TauCeti.GradedAlgebra.mk_mem_quotientPiece (polyGrading degΓ degx).piece
    (filtration ω degx pos n) (poly_one_mem degΓ degx)
  rwa [map_one] at h

/-- A supercommutative stage is supercommutative for the parity of the degree. -/
theorem stageParity_isSuperParity (n : ℕ)
    (hcomm : ∀ (a b : ℤ) (x y : Stage ω degx pos n),
      x ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) a →
      y ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) b →
      x * y = (if Odd a ∧ Odd b then (-1 : ℤ) else 1) • (y * x)) :
    IsSuperParity (stageParity degΓ ω degx pos n) where
  one_mem := mem_stageParity degΓ ω degx pos Int.cast_zero (one_mem_quotientPiece degΓ ω degx pos n)
  mul_mem a b x y hx hy := by
    refine stageParity_induction degΓ ω degx pos (motive := fun x => x * y ∈ _)
      (fun v hv x hx => ?_) (by rw [zero_mul]; exact zero_mem _)
      (fun x x' hx hx' => by rw [add_mul]; exact add_mem hx hx') hx
    refine stageParity_induction degΓ ω degx pos (motive := fun y => x * y ∈ _)
      (fun u hu y hy => ?_) (by rw [mul_zero]; exact zero_mem _)
      (fun y y' hy hy' => by rw [mul_add]; exact add_mem hy hy') hy
    exact mem_stageParity degΓ ω degx pos (by rw [Int.cast_add, hv, hu])
      (TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ hx hy)
  comm a b x y hx hy := by
    rw [superCommute_iff]
    refine stageParity_induction degΓ ω degx pos (motive := fun x => x * y = _ • (y * x))
      (fun v hv x hx => ?_) (by rw [zero_mul, mul_zero, smul_zero])
      (fun x x' hx hx' => by rw [add_mul, mul_add, smul_add, hx, hx']) hx
    refine stageParity_induction degΓ ω degx pos (motive := fun y => x * y = _ • (y * x))
      (fun u hu y hy => ?_) (by rw [zero_mul, mul_zero, smul_zero])
      (fun y y' hy hy' => by rw [add_mul, mul_add, smul_add, hy, hy']) hy
    rw [hcomm v u x y hx hy]
    simp only [odd_iff_of_cast_eq hv, odd_iff_of_cast_eq hu]

variable (hΓ : ∀ d, Even (degΓ d))

include hΓ in
theorem polyMonomial_mem_stageParity (n a : ℕ) (d : Γ) :
    Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx a d) ∈
      stageParity degΓ ω degx pos n 0 := by
  refine mem_stageParity degΓ ω degx pos (w := -2 * (a : ℤ) + degΓ d) ?_
    (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (polyMonomial_mem degx degΓ a d))
  obtain ⟨r, hr⟩ := hΓ d
  have h : (-2 * (a : ℤ) + degΓ d) = 2 * (-(a : ℤ) + r) := by rw [hr]; ring
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨_, rfl⟩

include hΓ in
theorem stageLambda_mem_stageParity (n k : ℕ) :
    stageLambda (Γ := Γ) ω degx pos n k ∈ stageParity degΓ ω degx pos n 0 :=
  polyMonomial_mem_stageParity degΓ ω degx pos hΓ n k 0

theorem monomial_central (n a : ℕ) (d : Γ) (s : Stage ω degx pos n) :
    Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx a d) * s =
      s * Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx a d) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, ← map_mul, polyMonomial_comm]

end HodgeAtoms.QRR
