module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-- Signed coefficient family of a finite super power series.

Over a commutative ring `𝕜`, `R` is a commutative `𝕜`-algebra, graded by `𝒜 : ℤ → Submodule 𝕜 R` through
Mathlib's `GradedAlgebra` (so `𝕜` lands in degree `0`). Odd pieces vanish, `J`
is a finite linear order, and `d j` has parity `ε j`.

Admissible exponents are `I : J →₀ ℕ` with `I j ≤ 1` whenever `ε j = 1`.
`Finsupp.weight d` is the degree `d(I)`. The degree-`w` piece is the product of
`𝒜 (w − d(I))` over admissible `I`, and `S` is their direct sum. Convolution of
homogeneous families multiplies coordinates along `Finset.Iic K` by the crossing
sign `(-1)` to `Σ_{j < i} ε(i) ε(j) I(i) L(j)`, with `L = K − I`.

The value is the tuple (odd-vanishing, degree-parity, admissible set, `S_w`,
`S = DirectSum ℤ S_w`, convolution `S_w × S_v → S_{w+v}`).
-/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family"]
noncomputable def HodgeAtoms.signedCoefficientFamily
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :=
  let admissible : Set (J →₀ ℕ) := {I | ∀ j, ε j = 1 → I j ≤ 1}
  let Index := ↥admissible
  let piece : ℤ → Type _ := fun w => ∀ I : Index, 𝒜 (w - Finsupp.weight d I.1)
  let convolution : ∀ w v : ℤ, piece w → piece v → piece (w + v) :=
    fun w v a b K =>
      Finset.sum (Finset.Iic K.1).attach fun I =>
        show 𝒜 ((w + v) - Finsupp.weight d K.1) from
          let I' : J →₀ ℕ := I.1
          let hle : I' ≤ K.1 := Finset.mem_Iic.mp I.2
          let L : J →₀ ℕ := K.1 - I'
          let hIadm : I' ∈ admissible := fun j hj => (hle j).trans (K.2 j hj)
          let hLadm : L ∈ admissible := fun j hj => by
            rw [Finsupp.tsub_apply]
            exact (Nat.sub_le (K.1 j) (I' j)).trans (K.2 j hj)
          have hcancel : I' + L = K.1 := add_tsub_cancel_of_le hle
          have hadd : Finsupp.weight d I' + Finsupp.weight d L = Finsupp.weight d K.1 := by
            rw [← map_add, hcancel]
          have hdeg :
              (w - Finsupp.weight d I') + (v - Finsupp.weight d L) =
                (w + v) - Finsupp.weight d K.1 := by
            omega
          let prod : R := (a ⟨I', hIadm⟩ : R) * (b ⟨L, hLadm⟩ : R)
          have hprod :
              prod ∈ 𝒜 ((w - Finsupp.weight d I') + (v - Finsupp.weight d L)) :=
            SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
          let exp : ℕ := ∑ i : J, ∑ j : J,
            if j < i then (ε i).val * (ε j).val * I' i * L j else 0
          ⟨(-1 : 𝕜) ^ exp • prod, Submodule.smul_mem _ _ (hdeg ▸ hprod)⟩
  (PLift.up oddPieceZero, PLift.up degreeParity, admissible, piece,
    (DirectSum ℤ piece : Type _), convolution)
