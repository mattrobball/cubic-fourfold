module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.coefficient_ring
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.DirectSum.Module

public section

open scoped Classical in
/-- Termwise coefficient derivation of the signed coefficient-family algebra.

`S = ⨁_w S_w` and the signed convolution `S_w × S_v → S_{w+v}` are those of
`HodgeAtoms.signedCoefficientFamily`. Equip `S` with the `DirectSum.GRing` structure
supplied by `HodgeAtoms.gradedCompletionIdentification_coefficientRing`. For a
`𝕜`-linear derivation `D` of `R` preserving every `R_n`, the termwise map
`D̂((a_I)_I) = (D(a_I))_I` is a `𝕜`-linear map `S → S` that is computed componentwise,
sends `S_w` into `S_w` (degree zero), preserves the parity `w mod 2` (even), and satisfies
`D̂(x * y) = D̂x * y + x * D̂y` for all `x y : S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coefficient_derivation"]
theorem HodgeAtoms.signedCoefficientFamily_coefficient_derivation
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j)
    (D : Derivation 𝕜 R R)
    (hD : ∀ (n : ℤ) (x : R), x ∈ 𝒜 n → D x ∈ 𝒜 n) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let piece : ℤ → Type _ := fun w => ∀ I : ↥(F.2.2.1), 𝒜 (w - Finsupp.weight d I.1)
    let S : Type _ := DirectSum ℤ piece
    let g : DirectSum.GRing piece := Classical.choose
      (HodgeAtoms.gradedCompletionIdentification_coefficientRing
        𝒜 d ε oddPieceZero degreeParity)
    letI : DirectSum.GRing piece := g
    let mul : S → S → S := fun x y => DirectSum.mulHom piece x y
    let Dw : ∀ w : ℤ, piece w →ₗ[𝕜] piece w := fun w =>
      LinearMap.pi fun I =>
        (D.toLinearMap.restrict (hD (w - Finsupp.weight d I.1))) ∘ₗ LinearMap.proj I
    let Dhat : S →ₗ[𝕜] S := DirectSum.lmap Dw
    -- `piece`, `S` and `conv` are the ones packaged by `signedCoefficientFamily`
    (piece = F.2.2.2.1 ∧ S = F.2.2.2.2.1) ∧
    -- (i) componentwise formula `D̂((a_I)_I) = (D(a_I))_I`
    (∀ (x : S) (w : ℤ) (I : ↥(F.2.2.1)), (Dhat x w I : R) = D (x w I : R)) ∧
    -- (ii) degree zero: `D̂` maps `S_w` into `S_w`
    (∀ (w : ℤ) (a : piece w), Dhat (DirectSum.of piece w a) = DirectSum.of piece w (Dw w a)) ∧
    (∀ x : S, (Dhat x).support ⊆ x.support) ∧
    -- (iii) even: elements of parity `p` go to elements of parity `p`
    (∀ (p : ZMod 2) (x : S), (∀ w ∈ x.support, (w : ZMod 2) = p) →
      ∀ w ∈ (Dhat x).support, (w : ZMod 2) = p) ∧
    -- (iv) `𝕜`-linearity on `S`
    (∀ (c : 𝕜) (x y : S), Dhat (c • x + y) = c • Dhat x + Dhat y) ∧
    -- (v) Leibniz rule on all of `S`
    (∀ x y : S, Dhat (mul x y) = mul (Dhat x) y + mul x (Dhat y)) := by
  intro F piece S g mul Dw Dhat
  letI := g
  let conv : ∀ w v : ℤ, piece w → piece v → piece (w + v) := F.2.2.2.2.2
  have hgmul (w v : ℤ) (a : piece w) (b : piece v) :
      GradedMonoid.GMul.mul a b = conv w v a b := by
    exact (Classical.choose_spec
      (HodgeAtoms.gradedCompletionIdentification_coefficientRing
        𝒜 d ε oddPieceZero degreeParity)).1 w v a b
  have hmul_of (w v : ℤ) (a : piece w) (b : piece v) :
      mul (DirectSum.of piece w a) (DirectSum.of piece v b) =
        DirectSum.of piece (w + v) (conv w v a b) := by
    change DirectSum.mulHom piece (DirectSum.of piece w a) (DirectSum.of piece v b) = _
    rw [DirectSum.mulHom_of_of, hgmul]
  have hmul_add_right (x y z : S) : mul x (y + z) = mul x y + mul x z := by
    dsimp [mul]
    exact (DirectSum.mulHom piece x).map_add y z
  have hmul_add_left (x y z : S) : mul (x + y) z = mul x z + mul y z := by
    change DirectSum.mulHom piece (x + y) z = _
    exact congrArg (fun f : S →+ S => f z) ((DirectSum.mulHom piece).map_add x y)
  have hcoe (w v : ℤ) (x : piece w) (y : piece v) (K0 : J →₀ ℕ) (hK : K0 ∈ F.2.2.1) :
      (conv w v x y ⟨K0, hK⟩ : R) =
        ∑ I ∈ (Finset.Iic K0).attach,
          ((-1 : 𝕜) ^ ∑ i : J, ∑ j : J,
              if j < i then (ε i).val * (ε j).val * I.1 i * (K0 - I.1) j else 0) •
            ((x ⟨I.1, fun j hj => (Finset.mem_Iic.mp I.2 j).trans (hK j hj)⟩ : R) *
              (y ⟨K0 - I.1, fun j hj => by
                rw [Finsupp.tsub_apply]
                exact (Nat.sub_le _ _).trans (hK j hj)⟩ : R)) := by
    simp only [conv, F]
    conv_lhs => unfold HodgeAtoms.signedCoefficientFamily; dsimp only
    rw [Submodule.coe_sum (p := 𝒜 (w + v - Finsupp.weight d K0))]
    rfl
  have hleib (w v : ℤ) (a : piece w) (b : piece v) :
      Dw (w + v) (conv w v a b) = conv w v (Dw w a) b + conv w v a (Dw v b) := by
    funext K
    rcases K with ⟨K0, hK⟩
    apply Subtype.ext
    change D (conv w v a b ⟨K0, hK⟩ : R) =
      (conv w v (Dw w a) b ⟨K0, hK⟩ : R) + (conv w v a (Dw v b) ⟨K0, hK⟩ : R)
    have hleibniz (c : 𝕜) (x y : R) :
        D (c • (x * y)) = c • (D x * y) + c • (x * D y) := by
      rw [D.map_smul, D.leibniz, smul_add]
      simp only [smul_eq_mul]
      rw [mul_comm (D x), add_comm]
    rw [hcoe, hcoe, hcoe, map_sum]
    refine (Finset.sum_congr rfl fun I _ => ?_).trans Finset.sum_add_distrib
    exact hleibniz _ _ _
  refine ⟨⟨rfl, rfl⟩, fun x w I => rfl, fun w a => DirectSum.lmap_of Dw w a,
    ?_, ?_, ?_, ?_⟩
  · intro x w hw
    rw [DFinsupp.mem_support_iff] at hw ⊢
    intro h0
    apply hw
    change Dw w (x w) = 0
    rw [h0, map_zero]
  · intro p x hx w hw
    exact hx w (by
      have hs : (Dhat x).support ⊆ x.support := by
        intro j hj
        rw [DFinsupp.mem_support_iff] at hj ⊢
        intro h0
        apply hj
        change Dw j (x j) = 0
        rw [h0, map_zero]
      exact hs hw)
  · intro c x y
    rw [map_add, map_smul]
  · intro x y
    induction x using DirectSum.induction_on with
    | zero => simp [Dhat, mul]
    | of w a =>
      induction y using DirectSum.induction_on with
      | zero => simp [Dhat, mul]
      | of v b =>
        rw [hmul_of w v a b, DirectSum.lmap_of, DirectSum.lmap_of,
          hmul_of w v (Dw w a) b, DirectSum.lmap_of,
          hmul_of w v a (Dw v b)]
        rw [← (DirectSum.of piece (w + v)).map_add]
        exact congrArg (DirectSum.of piece (w + v)) (hleib w v a b)
      | add y z hy hz =>
        simp only [hmul_add_right, Dhat.map_add, hy, hz]
        abel
    | add x y hx hy =>
      simp only [hmul_add_left, Dhat.map_add, hx, hy]
      abel
