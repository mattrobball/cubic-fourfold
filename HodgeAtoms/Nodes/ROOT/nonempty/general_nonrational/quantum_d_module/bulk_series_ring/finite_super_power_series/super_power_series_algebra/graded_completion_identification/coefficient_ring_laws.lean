module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
public import Mathlib.Algebra.DirectSum.Ring

public section
open scoped TensorProduct

private theorem coefficientPiece_ext
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) {J : Type*} (d : J → ℤ) (ε : J → ZMod 2)
    {u v : ℤ}
    {a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (u - Finsupp.weight d I.1)}
    {b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)}
    (h : u = v) (hab : ∀ I, (a I : R) = (b I : R)) :
    GradedMonoid.mk (A := fun t : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (t - Finsupp.weight d I.1)) u a = GradedMonoid.mk v b := by
  subst v
  congr 1
  funext I
  exact Subtype.ext (hab I)

private theorem twisted_sum_assoc
    {J R : Type*} [DecidableEq J] [CommRing R]
    (s : (J →₀ ℕ) → (J →₀ ℕ) → R)
    (hs : ∀ A B C, s (A + B) C * s A B = s A (B + C) * s B C)
    (a b c : (J →₀ ℕ) → R) (K : J →₀ ℕ) :
    (∑ I ∈ Finset.Iic K, s I (K-I) *
      (∑ H ∈ Finset.Iic I, s H (I-H) * a H * b (I-H)) * c (K-I)) =
    ∑ H ∈ Finset.Iic K, s H (K-H) * a H *
      (∑ L ∈ Finset.Iic (K-H), s L (K-H-L) * b L * c (K-H-L)) := by
  classical
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩)
  · rintro ⟨I,H⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp ⊢
    constructor
    · exact hp.2.trans hp.1
    · intro j
      have h1 := hp.1 j
      have h2 := hp.2 j
      simp only [Finsupp.tsub_apply]
      omega
  · rintro ⟨I,H⟩ hp ⟨I',H'⟩ hp' he
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp hp'
    have hH : H = H' := congrArg Sigma.fst he
    have hL : I - H = I' - H' := congrArg Sigma.snd he
    have hI : I = I' := by
      ext j
      have h1 := hp.2 j
      have h2 := hp'.2 j
      have h3 := congrArg (fun f : J →₀ ℕ => f j) hL
      have h4 := congrArg (fun f : J →₀ ℕ => f j) hH
      simp only [Finsupp.tsub_apply] at h3
      omega
    cases hI
    cases hH
    rfl
  · rintro ⟨H,L⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp
    have hsum : H + L ≤ K := by
      intro j
      have h1 := hp.1 j
      have h2 := hp.2 j
      simp only [Finsupp.tsub_apply] at h2
      simp only [Finsupp.add_apply]
      omega
    refine ⟨⟨H+L,H⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Iic]
      exact ⟨hsum, le_self_add⟩
    · simp
  · rintro ⟨I,H⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Iic] at hp
    have hsum : H + (I-H) = I := add_tsub_cancel_of_le hp.2
    have hrest : K-H-(I-H) = K-I := by
      ext j
      have h1 := hp.1 j
      have h2 := hp.2 j
      simp only [Finsupp.tsub_apply]
      omega
    have hsum' : I-H+(K-I) = K-H := by
      ext j
      have h1 := hp.1 j
      have h2 := hp.2 j
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    have hh := hs H (I-H) (K-I)
    rw [hsum, hsum'] at hh
    dsimp only
    rw [hrest]
    calc
      _ = (s I (K-I) * s H (I-H)) * (a H * b (I-H) * c (K-I)) := by ring
      _ = _ := by rw [hh]; ring

private theorem crossing_sign_swap
    {J R : Type*} [Fintype J] [LinearOrder J] [CommRing R]
    (ε : J → ZMod 2) (A B : J →₀ ℕ)
    (hadm : ∀ j, ε j = 1 → A j + B j ≤ 1) :
    let e := fun (A B : J →₀ ℕ) => ∑ i : J, ∑ j : J,
      (if j < i then (ε i).val * (ε j).val else 0) * A i * B j
    (-1 : R) ^ e A B * (-1 : R) ^ e B A =
      (-1 : R) ^ ((∑ i : J, ε i * (A i : ZMod 2)) * (∑ j : J, ε j * (B j : ZMod 2))).val := by
  classical
  intro e
  have hecast (A B : J →₀ ℕ) : (e A B : ZMod 2) =
      ∑ i : J, ∑ j : J, (if j < i then ε i * ε j else 0) * (A i : ZMod 2) * (B j : ZMod 2) := by
    simp [e]
  have hdiag (i : J) : ε i * ε i * (A i : ZMod 2) * (B i : ZMod 2) = 0 := by
    have hε : ε i = 0 ∨ ε i = 1 := by
      have hlt := (ε i).val_lt
      have hval : (ε i).val = 0 ∨ (ε i).val = 1 := by omega
      rcases hval with h | h
      · left
        exact (ZMod.val_eq_zero _).mp h
      · right
        apply ZMod.val_injective
        exact h
    rcases hε with h | h
    · simp [h]
    · have hi := hadm i h
      have hzero : A i = 0 ∨ B i = 0 := by omega
      rcases hzero with hzero | hzero <;> simp [hzero]
  have htotal : (e A B + e B A : ZMod 2) =
      (∑ i : J, ε i * (A i : ZMod 2)) * (∑ j : J, ε j * (B j : ZMod 2)) := by
    rw [hecast, hecast]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h | h | h
    · simp [h, not_lt_of_ge (le_of_lt h)]
      ring
    · subst j
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hdiag i).symm
    · simp [h, not_lt_of_ge (le_of_lt h)]
      ring
  rw [← pow_add]
  apply neg_one_pow_congr
  rw [Nat.even_iff, Nat.even_iff]
  apply Iff.of_eq
  congr 1
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  simpa using htotal

-- This construction reuses the existing HodgeAtoms.signedCoefficientFamily declaration.
/-- Associativity for the native signed convolution on the dependent coefficient pieces. -/
@[blueprint "change.d4db5e1eabc479843193f2be"]
theorem HodgeAtoms.coefficientRing_convolutionAssociativity
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let C := F.2.2.2.2.2
    ∀ (u v w : ℤ)
      (a : F.2.2.2.1 u) (b : F.2.2.2.1 v) (c : F.2.2.2.1 w),
      GradedMonoid.mk (A := F.2.2.2.1) ((u + v) + w) (C (u + v) w (C u v a b) c) =
        GradedMonoid.mk (A := F.2.2.2.1) (u + (v + w)) (C u (v + w) a (C v w b c)) := by
  classical
  intro F C u v w a b c
  dsimp only [F, HodgeAtoms.signedCoefficientFamily] at a b c ⊢
  let lift := fun (n : ℤ)
      (x : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1))
      (I : J →₀ ℕ) => if h : ∀ j, ε j = 1 → I j ≤ 1 then (x ⟨I,h⟩ : R) else 0
  let e := fun (A B : J →₀ ℕ) => ∑ i : J, ∑ j : J,
    (if j < i then (ε i).val * (ε j).val else 0) * A i * B j
  let s := fun A B => (-1 : R) ^ e A B
  have he_left (A B D : J →₀ ℕ) : e (A+B) D = e A D + e B D := by
    simp only [e, Finsupp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have he_right (A B D : J →₀ ℕ) : e A (B+D) = e A B + e A D := by
    simp only [e, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  have hs (A B D : J →₀ ℕ) : s (A+B) D * s A B = s A (B+D) * s B D := by
    simp only [s, he_left, he_right, pow_add]
    ring
  have hconv (n m : ℤ)
      (x : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1))
      (y : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (m - Finsupp.weight d I.1))
      (K : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}) :
      (C n m x y K : R) = ∑ I ∈ Finset.Iic K.1,
        s I (K.1-I) * lift n x I * lift m y (K.1-I) := by
    dsimp only [C, F, HodgeAtoms.signedCoefficientFamily]
    simp only [Submodule.coe_sum]
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro I _
    have hI : ∀ j, ε j = 1 → I.1 j ≤ 1 :=
      fun j hj => (Finset.mem_Iic.mp I.2 j).trans (K.2 j hj)
    have hL : ∀ j, ε j = 1 → (K.1-I.1) j ≤ 1 := by
      intro j hj
      rw [Finsupp.tsub_apply]
      exact (Nat.sub_le _ _).trans (K.2 j hj)
    dsimp only [lift]
    rw [dite_eq_left hI, dite_eq_left hL]
    simp [s, e, ite_mul, Algebra.smul_def, map_pow, mul_assoc]
  apply coefficientPiece_ext 𝒜 d ε (add_assoc u v w)
  intro K
  rw [hconv, hconv]
  calc
    _ = ∑ I ∈ Finset.Iic K.1, s I (K.1-I) *
        (∑ H ∈ Finset.Iic I, s H (I-H) * lift u a H * lift v b (I-H)) * lift w c (K.1-I) := by
      apply Finset.sum_congr rfl
      intro I hI
      have hadm : ∀ j, ε j = 1 → I j ≤ 1 :=
        fun j hj => (Finset.mem_Iic.mp hI j).trans (K.2 j hj)
      simp only [lift, dite_eq_left hadm]
      rw [hconv]
    _ = ∑ H ∈ Finset.Iic K.1, s H (K.1-H) * lift u a H *
        (∑ L ∈ Finset.Iic (K.1-H), s L (K.1-H-L) * lift v b L * lift w c (K.1-H-L)) :=
      twisted_sum_assoc s hs (lift u a) (lift v b) (lift w c) K.1
    _ = _ := by
      apply Finset.sum_congr rfl
      intro H hH
      have hadm : ∀ j, ε j = 1 → (K.1-H) j ≤ 1 := by
        intro j hj
        rw [Finsupp.tsub_apply]
        exact (Nat.sub_le _ _).trans (K.2 j hj)
      simp only [lift, dite_eq_left hadm]
      rw [hconv]

/-- The native signed convolution has the stated homogeneous left unit. -/
@[blueprint "change.f84402f810d8909f344ff214"]
theorem HodgeAtoms.coefficientRing_convolutionLeftUnit
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let C := F.2.2.2.2.2
    let unit : ∀ n : ℤ, 𝒜 n →
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          𝒜 (n - Finsupp.weight d I.1) :=
      fun n r => by
        classical
        exact Pi.single ⟨0, by intro j _; simp⟩ ⟨r.1, by simp⟩
    ∀ (w : ℤ)
      (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
        𝒜 (w - Finsupp.weight d I.1)),
      GradedMonoid.mk (A := fun t : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (t - Finsupp.weight d I.1)) (0 + w) (C 0 w (unit 0 (1 : 𝒜 0)) a) = GradedMonoid.mk (A := fun t : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (t - Finsupp.weight d I.1)) w a := by
  classical
  intro F C unit w a
  apply coefficientPiece_ext 𝒜 d ε (zero_add w)
  intro K
  simp [C, F, HodgeAtoms.signedCoefficientFamily, unit]
  let z : ↥(Finset.Iic K.1) := ⟨0, Finset.mem_Iic.mpr zero_le⟩
  rw [Finset.sum_eq_single z]
  · simp [z, Pi.single]
    apply congrArg (fun I => (a I : R))
    exact Subtype.ext (tsub_zero _)
  · intro I _ hI
    have hne : I.1 ≠ 0 := fun h => hI (Subtype.ext h)
    simp [hne]
  · simp

/-- The native signed convolution has the stated homogeneous right unit. -/
@[blueprint "change.aa18fa23ca932f69c026e0c8"]
theorem HodgeAtoms.coefficientRing_convolutionRightUnit
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let C := F.2.2.2.2.2
    let unit : ∀ n : ℤ, 𝒜 n → F.2.2.2.1 n := fun n r => by
      classical
      exact Pi.single ⟨0, by intro j _; simp⟩ ⟨r.1, by simp⟩
    ∀ (w : ℤ) (a : F.2.2.2.1 w),
      GradedMonoid.mk (A := F.2.2.2.1) (w + 0) (C w 0 a (unit 0 (1 : 𝒜 0))) =
        GradedMonoid.mk (A := F.2.2.2.1) w a := by
  classical
  intro F C unit w a
  dsimp only [F, HodgeAtoms.signedCoefficientFamily] at unit a
  apply coefficientPiece_ext 𝒜 d ε (add_zero w)
  intro K
  let origin : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} := ⟨0, by intro j _; simp⟩
  have hunit (I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}) :
      (unit 0 (1 : 𝒜 0) I : R) = if I.1 = 0 then 1 else 0 := by
    by_cases h : I.1 = 0
    · have hI : I = origin := Subtype.ext h
      subst I
      simp [unit, origin, Pi.single]
    · have hI : I ≠ origin := fun hI => h (congrArg Subtype.val hI)
      simp [unit, origin, Pi.single, h, hI]
  simp [C, F, HodgeAtoms.signedCoefficientFamily, hunit]
  let z : ↥(Finset.Iic K.1) := ⟨K.1, Finset.mem_Iic.mpr le_rfl⟩
  rw [Finset.sum_eq_single z]
  · simp [z]
  · intro I _ hI
    have hne : K.1 - I.1 ≠ 0 := by
      intro h
      apply hI
      apply Subtype.ext
      exact le_antisymm (Finset.mem_Iic.mp I.2) (tsub_eq_zero_iff_le.mp h)
    simp [hne]
  · simp

/-- Additivity in the right argument for the native signed convolution. -/
@[blueprint "change.c99b82eeb6eca1842fc8969a"]
theorem HodgeAtoms.coefficientRing_convolutionLeftDistributivity
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let C := F.2.2.2.2.2
    ∀ (u v : ℤ)
      (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (u - Finsupp.weight d I.1))
      (b c : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)),
      C u v a (b + c) = C u v a b + C u v a c := by
  classical
  intro F C u v a b c
  funext K
  dsimp only [C, F, HodgeAtoms.signedCoefficientFamily]
  apply Subtype.ext
  simp [Finset.sum_add_distrib, mul_add, smul_add]

/-- Additivity in the left argument for the native signed convolution. -/
@[blueprint "change.6c51c02da118155511b063ad"]
theorem HodgeAtoms.coefficientRing_convolutionRightDistributivity
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let C := F.2.2.2.2.2
    ∀ (u v : ℤ)
      (a b : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (u - Finsupp.weight d I.1))
      (c : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (v - Finsupp.weight d I.1)),
      C u v (a + b) c = C u v a c + C u v b c := by
  classical
  intro F C u v a b c
  funext K
  dsimp only [C, F, HodgeAtoms.signedCoefficientFamily]
  apply Subtype.ext
  simp [Finset.sum_add_distrib, add_mul, smul_add]

/-- Assuming odd-degree pieces vanish and each variable's integer degree parity
agrees with its assigned parity, nonzero coordinates of the native signed family
have the resulting forced parity. -/
@[blueprint "change.b185e7e0e204bddac972c49b"]
theorem HodgeAtoms.coefficientRing_coefficientParity
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    ∀ (w : ℤ)
      (a : F.2.2.2.1 w)
      (I : F.2.2.1),
      (a I : R) ≠ 0 → (w : ZMod 2) = ∑ j, ε j * (I.1 j : ZMod 2) := by
  classical
  intro F w a I ha
  let n : ℤ := w - Finsupp.weight d I.1
  have hnotOdd : ¬ Odd n := by
    intro hn
    have hzero : (a I : R) = 0 := by
      let r : R := a I
      have hmem : r ∈ 𝒜 n := by
        dsimp [r, n]
        exact (a I).property
      rw [oddPieceZero n hn] at hmem
      change r = 0
      exact (Submodule.mem_bot 𝕜).mp hmem
    exact ha hzero
  have hEven : Even n := Int.not_odd_iff_even.mp hnotOdd
  have hnmod : (n : ZMod 2) = 0 := by
    rcases hEven with ⟨k, hk⟩
    rw [hk]
    push_cast
    calc
      ↑k + ↑k = (2 : ZMod 2) * ↑k := by ring
      _ = 0 := by
        have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [htwo, zero_mul]
  have hweight : (Finsupp.weight d I.1 : ZMod 2) =
      ∑ j, ε j * (I.1 j : ZMod 2) := by
    rw [Finsupp.weight_eq_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (((I.1 j : ℤ) * d j : ℤ) : ZMod 2) = ε j * (I.1 j : ZMod 2)
    rw [Int.cast_mul, Int.cast_natCast, degreeParity]
    ring
  have hdecomp : (w : ZMod 2) = (n : ZMod 2) + (Finsupp.weight d I.1 : ZMod 2) := by
    simp [n]
  rw [hnmod, zero_add, hweight] at hdecomp
  exact hdecomp


/-- Assuming odd-degree pieces vanish and each variable's integer degree has
parity `ε`, let `Piece` be the degree-indexed coefficient families from
`HodgeAtoms.signedCoefficientFamily`. For any `g : DirectSum.GRing Piece` whose
`GradedMonoid.GMul.mul` is that declaration's signed convolution, the products
of homogeneous elements of integer degrees `w` and `v` anticommute if
both degrees are odd, and commute otherwise. -/
@[blueprint "change.aec4c67029f8968fc567f907"]
theorem HodgeAtoms.coefficientRing_convolutionSupercommutativity
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Piece := F.2.2.2.1
    letI : ∀ w : ℤ, AddCommGroup (Piece w) := by
      dsimp only [Piece, F, HodgeAtoms.signedCoefficientFamily]
      infer_instance
    ∀ g : DirectSum.GRing Piece,
      letI : DirectSum.GRing Piece := g
      (∀ (w v : ℤ) (a : Piece w) (b : Piece v),
        GradedMonoid.GMul.mul (A := Piece) a b = F.2.2.2.2.2 w v a b) →
      ∀ (w v : ℤ) (a : Piece w) (b : Piece v),
        DirectSum.of Piece w a * DirectSum.of Piece v b =
          if Odd w ∧ Odd v then
            -(DirectSum.of Piece v b * DirectSum.of Piece w a)
          else DirectSum.of Piece v b * DirectSum.of Piece w a := by
  classical
  intro F Piece g hmul w v a b
  let : ∀ w : ℤ, AddCommGroup (Piece w) := by
    dsimp only [Piece, F, HodgeAtoms.signedCoefficientFamily]
    infer_instance
  dsimp only [Piece, F, HodgeAtoms.signedCoefficientFamily] at a b
  let C := F.2.2.2.2.2
  let lift := fun (n : ℤ)
      (x : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1))
      (I : J →₀ ℕ) => if h : ∀ j, ε j = 1 → I j ≤ 1 then (x ⟨I,h⟩ : R) else 0
  let e := fun (A B : J →₀ ℕ) => ∑ i : J, ∑ j : J,
    (if j < i then (ε i).val * (ε j).val else 0) * A i * B j
  let s := fun A B => (-1 : R) ^ e A B
  have hconv (n m : ℤ)
      (x : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1))
      (y : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (m - Finsupp.weight d I.1))
      (K : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}) :
      (C n m x y K : R) = ∑ I ∈ Finset.Iic K.1,
        s I (K.1-I) * lift n x I * lift m y (K.1-I) := by
    dsimp only [C, F, HodgeAtoms.signedCoefficientFamily]
    simp only [Submodule.coe_sum]
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro I _
    have hI : ∀ j, ε j = 1 → I.1 j ≤ 1 :=
      fun j hj => (Finset.mem_Iic.mp I.2 j).trans (K.2 j hj)
    have hL : ∀ j, ε j = 1 → (K.1-I.1) j ≤ 1 := by
      intro j hj
      rw [Finsupp.tsub_apply]
      exact (Nat.sub_le _ _).trans (K.2 j hj)
    dsimp only [lift]
    rw [dite_eq_left hI, dite_eq_left hL]
    simp [s, e, ite_mul, Algebra.smul_def, map_pow, mul_assoc]
  let t : R := if Odd w ∧ Odd v then -1 else 1
  have ht : (-1 : R) ^ ((w : ZMod 2) * (v : ZMod 2)).val = t := by
    have hw : (w : ZMod 2) = if Odd w then 1 else 0 := by
      split_ifs with h
      · exact h.intCast_zmod_two
      · exact (Int.not_odd_iff_even.mp h).intCast_zmod_two
    have hv : (v : ZMod 2) = if Odd v then 1 else 0 := by
      split_ifs with h
      · exact h.intCast_zmod_two
      · exact (Int.not_odd_iff_even.mp h).intCast_zmod_two
    rw [hw, hv]
    by_cases h : Odd w <;> by_cases h' : Odd v <;> simp [h, h', t]
    exact pow_one (-1 : R)
  have hraw (K : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}) :
      (C w v a b K : R) = t * (C v w b a K : R) := by
    rw [hconv w v a b K, hconv v w b a K, Finset.mul_sum]
    apply Finset.sum_bij (fun I _ => K.1-I)
    · intro I _
      exact Finset.mem_Iic.mpr tsub_le_self
    · intro I hI L hL h
      apply le_antisymm
      · intro j
        have hi := Finset.mem_Iic.mp hI j
        have hl := Finset.mem_Iic.mp hL j
        have hh := congrArg (fun f : J →₀ ℕ => f j) h
        simp only [Finsupp.tsub_apply] at hh
        omega
      · intro j
        have hi := Finset.mem_Iic.mp hI j
        have hl := Finset.mem_Iic.mp hL j
        have hh := congrArg (fun f : J →₀ ℕ => f j) h
        simp only [Finsupp.tsub_apply] at hh
        omega
    · intro L hL
      refine ⟨K.1-L, Finset.mem_Iic.mpr tsub_le_self, ?_⟩
      ext j
      have hh := Finset.mem_Iic.mp hL j
      simp only [Finsupp.tsub_apply]
      omega
    · intro I hI
      have hcancel : K.1-(K.1-I) = I := by
        ext j
        have hh := Finset.mem_Iic.mp hI j
        simp only [Finsupp.tsub_apply]
        omega
      rw [hcancel]
      by_cases ha : lift w a I = 0
      · simp [ha]
      by_cases hb : lift v b (K.1-I) = 0
      · simp [hb]
      have hIa : ∀ j, ε j = 1 → I j ≤ 1 :=
        fun j hj => (Finset.mem_Iic.mp hI j).trans (K.2 j hj)
      have hIb : ∀ j, ε j = 1 → (K.1-I) j ≤ 1 := by
        intro j hj
        rw [Finsupp.tsub_apply]
        exact (Nat.sub_le _ _).trans (K.2 j hj)
      have ha' : (a ⟨I,hIa⟩ : R) ≠ 0 := by
        simpa only [lift, dite_eq_left hIa] using ha
      have hb' : (b ⟨K.1-I,hIb⟩ : R) ≠ 0 := by
        simpa only [lift, dite_eq_left hIb] using hb
      have hpa := HodgeAtoms.coefficientRing_coefficientParity 𝒜 d ε oddPieceZero degreeParity w a ⟨I,hIa⟩ ha'
      have hpb := HodgeAtoms.coefficientRing_coefficientParity 𝒜 d ε oddPieceZero degreeParity v b ⟨K.1-I,hIb⟩ hb'
      have hadm : ∀ j, ε j = 1 → I j + (K.1-I) j ≤ 1 := by
        intro j hj
        have hh := Finset.mem_Iic.mp hI j
        have hk := K.2 j hj
        simp only [Finsupp.tsub_apply]
        omega
      have hsign : s I (K.1-I) * s (K.1-I) I = t := by
        have hh := crossing_sign_swap (R := R) ε I (K.1-I) hadm
        change s I (K.1-I) * s (K.1-I) I = _ at hh
        rw [← hpa, ← hpb] at hh
        exact hh.trans ht
      have hsq : s (K.1-I) I * s (K.1-I) I = 1 := by
        dsimp only [s]
        rw [← mul_pow]
        simp
      calc
        _ = s I (K.1-I) * (s (K.1-I) I * s (K.1-I) I) * lift w a I * lift v b (K.1-I) := by rw [hsq, mul_one]
        _ = (s I (K.1-I) * s (K.1-I) I) * (s (K.1-I) I * lift v b (K.1-I) * lift w a I) := by ring
        _ = _ := by rw [hsign]
  have hgraded :
      GradedMonoid.mk (A := Piece) (w+v) (C w v a b) =
        GradedMonoid.mk (A := Piece) (v+w)
          (if Odd w ∧ Odd v then -(C v w b a) else C v w b a) := by
    apply coefficientPiece_ext 𝒜 d ε (add_comm w v)
    intro K
    have hh := hraw K
    by_cases h : Odd w ∧ Odd v <;> simpa [t, h] using hh
  erw [DirectSum.of_mul_of (A := Piece) a b, DirectSum.of_mul_of (A := Piece) b a, hmul, hmul]
  have hh := DirectSum.of_eq_of_gradedMonoid_eq hgraded
  by_cases h : Odd w ∧ Odd v
  · rw [ite_eq_left h]
    erw [ite_eq_left h] at hh
    exact hh.trans (map_neg (DirectSum.of Piece (v + w)) _)
  · rw [ite_eq_right h]
    erw [ite_eq_right h] at hh
    exact hh

/-- The constant-coordinate map is a central ring homomorphism for the direct sum
ring carried by the native signed convolution. -/
@[blueprint "change.f442506378039c77837fbe73"]
theorem HodgeAtoms.coefficientRing_centralScalarHomomorphism
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Piece := F.2.2.2.1
    letI : ∀ w : ℤ, AddCommGroup (Piece w) := by
      dsimp only [Piece, F, HodgeAtoms.signedCoefficientFamily]
      infer_instance
    ∃ g : DirectSum.GRing Piece,
      letI : DirectSum.GRing Piece := g
      (∀ (w v : ℤ)
          (a : Piece w) (b : Piece v),
        GradedMonoid.GMul.mul (A := Piece) a b = F.2.2.2.2.2 w v a b) ∧
      let unit : ∀ n : ℤ, 𝒜 n → Piece n := fun n r => by
        classical
        exact Pi.single ⟨0, by intro j _; simp⟩ ⟨r.1, by simp⟩
      ∃ ι : R →+* DirectSum ℤ Piece,
        (∀ (n : ℤ) (r : 𝒜 n),
          ι r = DirectSum.of Piece n (unit n r)) ∧
        ∀ r x, ι r * x = x * ι r := by
  classical
  intro F Piece
  let : ∀ w : ℤ, AddCommGroup (Piece w) := by
    dsimp only [Piece, F, HodgeAtoms.signedCoefficientFamily]
    infer_instance
  let C := F.2.2.2.2.2
  let unit : ∀ n : ℤ, 𝒜 n → Piece n := fun n r I =>
    if h : I.1 = 0 then ⟨r.1, by rw [h, map_zero, sub_zero]; exact r.2⟩ else 0
  let unitPi : ∀ n : ℤ, 𝒜 n → Piece n := fun n r => by
    classical
    exact Pi.single ⟨0, by intro j hj; simp⟩ ⟨r.1, by simp⟩
  have hunit (n : ℤ) (r : 𝒜 n) : unit n r = unitPi n r := by
    funext I
    let z : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} := ⟨0, by intro j hj; simp⟩
    by_cases h : I = z
    · subst I
      simp [z, unit, unitPi, Pi.single]
    · have hv : I.1 ≠ 0 := fun hv => h (Subtype.ext hv)
      simp [z, unit, unitPi, Pi.single, h, hv]
  let : GradedMonoid.GMul Piece := ⟨fun {i j} => C i j⟩
  let : GradedMonoid.GOne Piece := ⟨unit 0 1⟩
  let g : DirectSum.GRing Piece := {
    mul := fun {i j} => C i j
    one := unit 0 1
    mul_zero := by
      intro i j a
      change C i j a (fun _ => 0) = fun _ => 0
      funext K
      apply Subtype.ext
      simp [Piece, C, F, HodgeAtoms.signedCoefficientFamily]
    zero_mul := by
      intro i j b
      change C i j (fun _ => 0) b = fun _ => 0
      funext K
      apply Subtype.ext
      simp [Piece, C, F, HodgeAtoms.signedCoefficientFamily]
    mul_add := by
      intro i j a b c
      exact HodgeAtoms.coefficientRing_convolutionLeftDistributivity 𝒜 d ε oddPieceZero degreeParity i j a b c
    add_mul := by
      intro i j a b c
      exact HodgeAtoms.coefficientRing_convolutionRightDistributivity 𝒜 d ε oddPieceZero degreeParity i j a b c
    one_mul := by
      rintro ⟨i,a⟩
      rw [hunit]
      exact HodgeAtoms.coefficientRing_convolutionLeftUnit 𝒜 d ε oddPieceZero degreeParity i a
    mul_one := by
      rintro ⟨i,a⟩
      change GradedMonoid.mk (i + 0) (C i 0 a (unit 0 1)) = GradedMonoid.mk i a
      rw [hunit]
      exact HodgeAtoms.coefficientRing_convolutionRightUnit 𝒜 d ε oddPieceZero degreeParity i a
    mul_assoc := by
      rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
      exact HodgeAtoms.coefficientRing_convolutionAssociativity 𝒜 d ε oddPieceZero degreeParity i j k a b c
    natCast := fun n => n • unit 0 1
    natCast_zero := by simp
    natCast_succ := by intro n; simp [add_nsmul]
    intCast := fun n => n • unit 0 1
    intCast_ofNat := by intro n; simp
    intCast_negSucc_ofNat := by intro n; simp }
  refine ⟨g, ?_⟩
  let : DirectSum.GRing Piece := g
  let : Ring (DirectSum ℤ Piece) := inferInstance
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  change ∃ ι : R →+* DirectSum ℤ Piece,
    (∀ (n : ℤ) (r : 𝒜 n), ι r = DirectSum.of Piece n (unitPi n r)) ∧
      ∀ r x, ι r * x = x * ι r
  simp_rw [← hunit]
  have huzero (n : ℤ) : unit n 0 = 0 := by
    funext K
    apply Subtype.ext
    change (unit n 0 K : R) = 0
    by_cases h : K.1 = 0 <;> simp [Piece, unit, h]
  have huadd (n : ℤ) (r s : 𝒜 n) : unit n (r+s) = unit n r + unit n s := by
    funext K
    apply Subtype.ext
    change (unit n (r + s) K : R) = (unit n r K : R) + (unit n s K : R)
    by_cases h : K.1 = 0 <;> simp [Piece, unit, h]
  have hconstant (n m : ℤ) (r : 𝒜 n) (s : 𝒜 m) :
      C n m (unit n r) (unit m s) = unit (n+m) (GradedMonoid.GMul.mul (A := fun i : ℤ => 𝒜 i) r s) := by
    funext K
    apply Subtype.ext
    simp [C, F, HodgeAtoms.signedCoefficientFamily, unit, Finsupp.tsub_apply]
    let z : ↥(Finset.Iic K.1) := ⟨0, Finset.mem_Iic.mpr zero_le⟩
    rw [Finset.sum_eq_single z]
    · by_cases h : K.1 = 0 <;> simp [z, h]
    · intro I _ hI
      have hne : I.1 ≠ 0 := fun h => hI (Subtype.ext h)
      simp [hne]
    · simp
  let f : ∀ n : ℤ, 𝒜 n →+ DirectSum ℤ Piece := fun n => {
    toFun := fun r => DirectSum.of Piece n (unit n r)
    map_zero' := by rw [huzero, map_zero]
    map_add' := by intro r s; rw [huadd, map_add] }
  have hfone : f 0 (GradedMonoid.GOne.one (A := fun i : ℤ => 𝒜 i)) = 1 := rfl
  have hfmul {n m : ℤ} (r : 𝒜 n) (s : 𝒜 m) :
      f (n+m) (GradedMonoid.GMul.mul (A := fun i : ℤ => 𝒜 i) r s) = f n r * f m s := by
    change DirectSum.of Piece (n+m) (unit (n+m) (GradedMonoid.GMul.mul (A := fun i : ℤ => 𝒜 i) r s)) = DirectSum.of Piece n (unit n r) * DirectSum.of Piece m (unit m s)
    rw [DirectSum.of_mul_of]
    change _ = DirectSum.of Piece (n+m) (C n m (unit n r) (unit m s))
    rw [hconstant]
  let φ := DirectSum.toSemiring f hfone (fun r s => hfmul r s)
  have hφ (n : ℤ) (r : 𝒜 n) : φ (DirectSum.of (fun i : ℤ => 𝒜 i) n r) = f n r :=
    DirectSum.toSemiring_of f hfone (fun r s => hfmul r s) n r
  let ι : R →+* DirectSum ℤ Piece := φ.comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom
  have hι (n : ℤ) (r : 𝒜 n) : ι r = DirectSum.of Piece n (unit n r) := by
    change φ (DirectSum.decompose 𝒜 (r : R)) = _
    rw [DirectSum.decompose_coe]
    exact DirectSum.toSemiring_of f hfone (fun r s => hfmul r s) n r
  refine ⟨ι, hι, ?_⟩
  have hcentral (n : ℤ) (r : 𝒜 n) (m : ℤ) (x : Piece m) :
      f n r * DirectSum.of Piece m x = DirectSum.of Piece m x * f n r := by
    have hs := HodgeAtoms.coefficientRing_convolutionSupercommutativity 𝒜 d ε oddPieceZero degreeParity g
      (fun _ _ _ _ => rfl) n m (unit n r) x
    by_cases hn : Odd n
    · have hr : r = 0 := by
        apply Subtype.ext
        let r0 : R := r
        have hh : r0 ∈ 𝒜 n := r.2
        rw [oddPieceZero n hn] at hh
        change r0 = 0
        exact (Submodule.mem_bot 𝕜).mp hh
      simp [f, hr, huzero]
    · simpa [Piece, f, hn] using hs
  intro r x
  change φ (DirectSum.decompose 𝒜 r) * x = x * φ (DirectSum.decompose 𝒜 r)
  generalize DirectSum.decompose 𝒜 r = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | of n r =>
    rw [hφ]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m x => exact hcentral n r m x
    | add x y hx hy =>
      rw [mul_add, add_mul, hx, hy]
  | add y z hy hz =>
    rw [map_add, add_mul, mul_add, hy, hz]

