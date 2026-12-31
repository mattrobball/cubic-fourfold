module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic

public section

open scoped Classical
open Finset Matrix

namespace HodgeAtoms

/-- A graded Laurent matrix whose every entry is either zero or a single Laurent monomial,
with leading diagonal block equal to the leading complex matrix, is a unit. The hypothesis
`hdeg` says every nonzero entry `c a β k` lies on the weight line `2 * k = dr a - dc β`;
`hlow` is an entrywise vanishing below the column floor `kc β`; `hkc` says the floor climbs
by half the column degree; `hlead` is the unit-ness of the leading complex matrix. The proof
is the block-triangular determinant computation: the matrix factors as diagonal unit times
(complex matrix mapped into `S`) times diagonal unit, and the complex matrix has the same
determinant as its leading one. -/
theorem isUnit_graded_laurent_matrix {K S : Type} [Fintype K] [DecidableEq K]
    [CommRing S] [Algebra ℂ S] (v : Sˣ) (dr dc kc : K → ℤ)
    (hkc : ∀ β, dc β + 2 * kc β = dr β)
    (c : K → K → ℤ → ℂ)
    (hdeg : ∀ a β k, c a β k ≠ 0 → 2 * k = dr a - dc β)
    (hlow : ∀ a β k, k < kc β → c a β k = 0)
    (hlead : IsUnit (Matrix.of fun a β => c a β (kc β)))
    (M : Matrix K K S)
    (hM : ∀ a β, M a β =
      c a β (dr a / 2 - dc β / 2) • ((v ^ (dr a / 2 - dc β / 2) : Sˣ) : S)) :
    IsUnit M := by
  classical
  let C : Matrix K K ℂ := Matrix.of fun a β => c a β (dr a / 2 - dc β / 2)
  let J : Matrix K K ℂ := Matrix.of fun a β => c a β (kc β)
  have hC_apply : ∀ a β, C a β = c a β (dr a / 2 - dc β / 2) := fun a β => rfl
  have hJ_apply : ∀ a β, J a β = c a β (kc β) := fun a β => rfl
  -- Step 2: `C` vanishes below the diagonal blocks of `dr`.
  have hCBlock : C.BlockTriangular (OrderDual.toDual ∘ dr) := by
    intro i j hij
    have hlt : dr i < dr j := hij
    by_contra hne
    rw [hC_apply] at hne
    have hk2 : kc j ≤ dr i / 2 - dc j / 2 := by
      rcases lt_or_ge (dr i / 2 - dc j / 2) (kc j) with h | h
      · exact absurd (hlow i j _ h) hne
      · exact h
    have hdeg' := hdeg i j _ hne
    have hkc' := hkc j
    omega
  -- Step 3: the leading matrix vanishes below the same diagonal blocks.
  have hJBlock : J.BlockTriangular (OrderDual.toDual ∘ dr) := by
    intro i j hij
    have hlt : dr i < dr j := hij
    by_contra hne
    rw [hJ_apply] at hne
    have hdeg' := hdeg i j _ hne
    have hkc' := hkc j
    omega
  -- Step 4: on the diagonal blocks the two matrices agree.
  have hblock : ∀ q,
      C.toSquareBlock (OrderDual.toDual ∘ dr) q =
        J.toSquareBlock (OrderDual.toDual ∘ dr) q := by
    intro q
    ext ⟨a, ha⟩ ⟨β, hβ⟩
    show c a β (dr a / 2 - dc β / 2) = c a β (kc β)
    have ha' : OrderDual.toDual (dr a) = q := ha
    have hβ' : OrderDual.toDual (dr β) = q := hβ
    have hda : dr a = dr β := congrArg OrderDual.ofDual (ha'.trans hβ'.symm)
    have hkeq : dr a / 2 - dc β / 2 = kc β := by
      have hkc' := hkc β
      omega
    rw [hkeq]
  -- Step 5: same determinant, hence `C` is a unit.
  have hdetC : C.det = J.det := by
    rw [hCBlock.det, hJBlock.det]
    exact Finset.prod_congr rfl fun q _ => by rw [hblock q]
  have hJun : IsUnit J := hlead
  have hJunDet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det _).mp hJun
  have hCdet : IsUnit C.det := hdetC ▸ hJunDet
  have hCden : IsUnit C := (Matrix.isUnit_iff_isUnit_det _).mpr hCdet
  -- Diagonal unit factors.
  let D1 : Matrix K K S := Matrix.diagonal fun a => ((v ^ (dr a / 2) : Sˣ) : S)
  let D2 : Matrix K K S := Matrix.diagonal fun β => ((v ^ (-(dc β / 2)) : Sˣ) : S)
  have hD1 : IsUnit D1 := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun a => Units.isUnit _
  have hD2 : IsUnit D2 := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun β => Units.isUnit _
  let Cf : Matrix K K S := C.map (algebraMap ℂ S)
  have hCf : IsUnit Cf := by
    have := IsUnit.map (RingHom.mapMatrix (algebraMap ℂ S)) hCden
    exact this
  -- Step 1: `M = D1 * Cf * D2`.
  have hMeq : M = D1 * Cf * D2 := by
    ext a β
    have h1 : (D1 * Cf * D2) a β =
        algebraMap ℂ S (c a β (dr a / 2 - dc β / 2)) *
          (↑(v ^ (dr a / 2)) * ↑(v ^ (-(dc β / 2)))) := by
      rw [Matrix.mul_diagonal]
      rw [Matrix.diagonal_mul]
      show ↑(v ^ (dr a / 2)) * algebraMap ℂ S (c a β (dr a / 2 - dc β / 2)) *
          ↑(v ^ (-(dc β / 2))) = algebraMap ℂ S (c a β (dr a / 2 - dc β / 2)) *
            (↑(v ^ (dr a / 2)) * ↑(v ^ (-(dc β / 2))))
      ring
    have hval : ((v ^ (dr a / 2) : Sˣ) : S) * ((v ^ (-(dc β / 2)) : Sˣ) : S) =
        ((v ^ (dr a / 2 - dc β / 2) : Sˣ) : S) := by
      rw [← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    rw [h1, hM a β, Algebra.smul_def, hval]
  rw [hMeq]
  exact (hD1.mul hCf).mul hD2

end HodgeAtoms

