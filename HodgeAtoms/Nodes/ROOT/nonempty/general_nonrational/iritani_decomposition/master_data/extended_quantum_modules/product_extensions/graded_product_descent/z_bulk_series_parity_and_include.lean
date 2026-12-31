module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_ring_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open scoped Classical DirectSum TensorProduct BigOperators

namespace HodgeAtoms

/-- Scalar multiplication on a signed series ring pulls out complex scalars componentwise. -/
theorem signedSeriesRingData_scalar_mul_apply
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (z : ℂ)
    (f : (HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1)
    (v : ℤ)
    (I : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1}) :
    let D := HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    let sc : ℂ →+* D.1 := D.2.1.1.comp (algebraMap ℂ R)
    let family := (HodgeAtoms.signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).2.2.2.1
    letI : ∀ v, AddCommMonoid (family v) := by
      intro v
      dsimp only [family, HodgeAtoms.signedCoefficientFamily]
      infer_instance
    (((sc z * f : DirectSum ℤ family) v I : pieces (v - Finsupp.weight d I.1)).1 : R) =
      z • (((f : DirectSum ℤ family) v I : pieces (v - Finsupp.weight d I.1)).1 : R) := by
  dsimp only
  let F := HodgeAtoms.signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let Index := {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}
  let family := fun v : ℤ => ∀ I : Index, pieces (v - Finsupp.weight d I.1)
  letI : ∀ v, AddCommGroup (family v) := by
    intro v
    dsimp only [family]
    infer_instance
  let completion :=
    gradedCompletionIdentification_coefficientRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  letI : DirectSum.GRing family := completion.choose
  let scalars := completion.choose_spec.2.1
  let sc' : ℂ →+* DirectSum ℤ family := scalars.choose.comp (algebraMap ℂ R)
  let zeroIndex : Index := ⟨0, by intro j _; simp⟩
  have hscalar_mem : ∀ z : ℂ, algebraMap ℂ R z ∈ pieces 0 := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (pieces 0) z (SetLike.one_mem_graded (A := pieces))
  have hscalar_of : ∀ z : ℂ,
      sc' z = DirectSum.of family 0 (Pi.single zeroIndex
        ⟨algebraMap ℂ R z, by simpa [zeroIndex] using hscalar_mem z⟩) := by
    intro z
    exact scalars.choose_spec.1 0 ⟨algebraMap ℂ R z, hscalar_mem z⟩
  have hadd : ∀ (f g : DirectSum ℤ family) (v : ℤ) (I : Index),
      ((f + g) v I : pieces _).1 = (f v I : pieces _).1 + (g v I : pieces _).1 := by
    intro f g v I
    rw [DirectSum.add_apply, Pi.add_apply]
    rfl
  have hzero : ∀ (v : ℤ) (I : Index),
      (((0 : DirectSum ℤ family) v I : pieces _).1 : R) = 0 := by
    intro v I
    rw [DirectSum.zero_apply, Pi.zero_apply]
    rfl
  have hsmul : ∀ (z : ℂ) (f : DirectSum ℤ family) (v : ℤ) (I : Index),
      (((sc' z * f) v I : pieces _).1 : R) = z • ((f v I : pieces _).1 : R) := by
    intro z f
    induction f using DirectSum.induction_on with
    | zero =>
      intro v I
      rw [mul_zero, hzero, smul_zero]
    | add f₁ f₂ ih₁ ih₂ =>
      intro v I
      rw [mul_add, hadd, ih₁, ih₂, hadd, smul_add]
    | of n b =>
      intro v I
      let u : family 0 := Pi.single zeroIndex
        ⟨algebraMap ℂ R z, by simpa [zeroIndex] using hscalar_mem z⟩
      have hmul_eq : sc' z * DirectSum.of family n b =
          DirectSum.of family (0 + n) (F.2.2.2.2.2 0 n u b) := by
        rw [hscalar_of z, DirectSum.of_mul_of]
        exact congrArg (DirectSum.of family (0 + n)) (completion.choose_spec.1 0 n u b)
      rw [hmul_eq]
      by_cases hn : n = v
      · subst hn
        have h0n : (0 : ℤ) + n = n := zero_add n
        have hlhs : ((DirectSum.of family (0 + n) (F.2.2.2.2.2 0 n u b) n I : pieces _).1 : R) =
            ((F.2.2.2.2.2 0 n u b I : pieces _).1 : R) := by
          have hcast : ∀ (m : ℤ) (hm : m = n) (a : family m),
              ((DirectSum.of family m a n I : pieces _).1 : R) = ((a I : pieces _).1 : R) := by
            rintro m rfl a
            rw [DirectSum.of_eq_same]
          exact hcast (0 + n) h0n (F.2.2.2.2.2 0 n u b)
        have hrhs : ((DirectSum.of family n b n I : pieces _).1 : R) =
            ((b I : pieces _).1 : R) := by
          rw [DirectSum.of_eq_same]
        rw [hlhs, hrhs, Algebra.smul_def]
        dsimp only [F, signedCoefficientFamily]
        refine (map_sum (pieces _).subtype _ _).trans ?_
        have h0mem : (0 : J →₀ ℕ) ∈ Finset.Iic I.1 :=
          Finset.mem_Iic.mpr zero_le
        rw [Finset.sum_eq_single ⟨0, h0mem⟩]
        · simp only [Submodule.coe_subtype, u, zeroIndex,
            Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_mul, ite_self,
            Finset.sum_const_zero, pow_zero, one_smul, Pi.single_eq_same]
          have hI0 : (⟨I.1 - 0, fun j hj => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le (I.1 j) ((0 : J →₀ ℕ) j)).trans (I.2 j hj)⟩ :
              Index) = I := Subtype.ext (tsub_zero I.1)
          exact congrArg (algebraMap ℂ R z * ·)
            (congrArg (fun K : Index => ((b K : pieces _).1 : R)) hI0)
        · intro J' _ hJne
          have hJ0 : (⟨J'.1, fun j hj => (Finset.mem_Iic.mp J'.2 j).trans (I.2 j hj)⟩ : Index) ≠
              zeroIndex := by
            intro heq
            apply hJne
            apply Subtype.ext
            exact congrArg (Subtype.val : Index → _) heq
          simp only [Submodule.coe_subtype, u, Pi.single_eq_of_ne hJ0, ZeroMemClass.coe_zero,
            zero_mul, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_attach _ ⟨0, h0mem⟩)).elim
      · have hn' : v ≠ (0 : ℤ) + n := by omega
        rw [DirectSum.of_eq_of_ne (0 + n) v _ hn', DirectSum.of_eq_of_ne n v _ (Ne.symm hn)]
        have hz0 : (((0 : family v) I : pieces _).1 : R) = 0 := rfl
        rw [hz0, smul_zero]
  exact hsmul z f v I

/-- The zero-z inclusion out of the signed series ring is complex-linear with respect
to the central complex scalar of the z-extended bulk series ring. -/
theorem zBulkSeriesOperations_include_mul_scalar
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (x : (HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity).1)
    (r : ℂ) :
    let Sdata := HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    let zData := HodgeAtoms.zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    let ops := HodgeAtoms.zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    ops.1 (x * Sdata.2.1.1 (algebraMap ℂ R r)) =
      zData.1.2.1.1 (algebraMap ℂ R r) * ops.1 x := by
  classical
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let Sdata := HodgeAtoms.signedSeriesRingData (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let zData := HodgeAtoms.zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let ops := HodgeAtoms.zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let F := signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let G := signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces dz εz hEven hParityZ
  let family := F.2.2.2.1
  let zFamily := G.2.2.2.1
  letI : ∀ w, AddCommGroup (family w) := by
    intro w
    dsimp only [family, F, signedCoefficientFamily]
    infer_instance
  letI : ∀ w, AddCommGroup (zFamily w) := by
    intro w
    dsimp only [zFamily, G, signedCoefficientFamily]
    infer_instance
  let dropZ (K : ↥G.2.2.1) : ↥F.2.2.1 :=
    ⟨K.1.comapDomain (fun j : J => (j : WithBot J)) WithBot.coe_injective.injOn,
      fun j hj => K.2 (j : WithBot J) hj⟩
  have weight_dropZ (K : ↥G.2.2.1) (hK : K.1 ⊥ = 0) :
      Finsupp.weight d (dropZ K).1 = Finsupp.weight dz K.1 := by
    have hs : (↑K.1.support : Set (WithBot J)) ⊆ Set.range (fun j : J => (j : WithBot J)) := by
      intro j hj
      cases j with
      | bot => exact (Finsupp.mem_support_iff.mp hj hK).elim
      | coe j => exact ⟨j, rfl⟩
    have he := Finsupp.mapDomain_comapDomain (fun j : J => (j : WithBot J))
      WithBot.coe_injective K.1 hs
    rw [← he, Finsupp.weight_mapDomain]
    rfl
  let includeCoeff (w : ℤ) (K : ↥G.2.2.1) : family w →+
      ↥(pieces (w - Finsupp.weight dz K.1)) :=
    if hK : K.1 ⊥ = 0 then
      { toFun := fun a => ⟨(a (dropZ K)).1, by
          rw [← weight_dropZ K hK]
          exact (a (dropZ K)).2⟩
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    else 0
  let includeWeight (w : ℤ) : family w →+ zFamily w :=
    { toFun := fun a K => includeCoeff w K a
      map_zero' := by
        funext K
        exact map_zero (includeCoeff w K)
      map_add' := by
        intro a b
        funext K
        exact map_add (includeCoeff w K) a b }
  have hops1 : ops.1 = DirectSum.map includeWeight := by
    dsimp only [ops, zBulkSeriesOperations, F, G, family, zFamily, includeWeight, includeCoeff,
      dropZ]
    rfl
  have hcoord : ∀ (y : DirectSum ℤ family) (v : ℤ) (K : ↥G.2.2.1),
      ((show DirectSum ℤ zFamily from ops.1 (y : Sdata.1)) v K).1 =
        (includeWeight v (y v) K).1 := by
    intro y v K
    rw [hops1]
    dsimp only
    change (includeWeight v (y v) K).1 = (includeWeight v (y v) K).1
    rfl
  change ops.1 (x * Sdata.2.1.1 (algebraMap ℂ R r)) =
    zData.1.2.1.1 (algebraMap ℂ R r) * ops.1 x
  apply DFinsupp.ext
  intro v
  funext K
  apply Subtype.ext
  have hinc : ∀ (a : family v),
      (includeWeight v a K).1 =
        if hK : K.1 ⊥ = 0 then ((a (dropZ K)).1 : R) else 0 := by
    intro a
    change (includeCoeff v K a).1 =
      if hK : K.1 ⊥ = 0 then ((a (dropZ K)).1 : R) else 0
    dsimp only [includeCoeff]
    split_ifs with hK
    · rfl
    · rfl
  have hzscalar : zData.1.2.1.1 (algebraMap ℂ R r) =
      ((signedSeriesRingData (𝕜 := ℂ) (R := R) pieces dz εz hEven hParityZ).2.1.1.comp
        (algebraMap ℂ R)) r := rfl
  have hstepZ := signedSeriesRingData_scalar_mul_apply (R := R) pieces dz εz hEven hParityZ
    r (ops.1 x) v K
  have hstepZ' :
      (((show DirectSum ℤ zFamily from
          (zData.1.2.1.1 (algebraMap ℂ R r) * ops.1 x)) v K).1 : R) =
        r • ((((show DirectSum ℤ zFamily from ops.1 x) v K) :
          pieces (v - Finsupp.weight dz K.1)).1 : R) := by
    rw [hzscalar]
    dsimp only at hstepZ
    exact hstepZ
  rw [hcoord (x * Sdata.2.1.1 (algebraMap ℂ R r) : DirectSum ℤ family) v K]
  rw [hstepZ']
  rw [hcoord (x : DirectSum ℤ family) v K]
  rw [hinc ((show DirectSum ℤ family from
        (x * Sdata.2.1.1 (algebraMap ℂ R r))) v),
      hinc ((show DirectSum ℤ family from x) v)]
  split_ifs with hK
  · have hcentral : x * Sdata.2.1.1 (algebraMap ℂ R r) =
        Sdata.2.1.1 (algebraMap ℂ R r) * x :=
      (Sdata.2.1.2 (algebraMap ℂ R r) x).symm
    have hEq : ((((show DirectSum ℤ family from
        (x * Sdata.2.1.1 (algebraMap ℂ R r))) v (dropZ K))).1 : R) =
        ((((show DirectSum ℤ family from
          (Sdata.2.1.1 (algebraMap ℂ R r) * x)) v (dropZ K))).1 : R) := by
      rw [hcentral]
    rw [hEq]
    have hstepS := signedSeriesRingData_scalar_mul_apply (R := R) pieces d ε hEven hParity
      r x v (dropZ K)
    simpa only [Sdata, RingHom.comp_apply] using hstepS
  · rw [smul_zero]

/-- Algebraic laws for the parity twist of the z-extended signed bulk series ring. -/
theorem zBulkSeriesOperations_twist_laws
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j) :
    let zData := HodgeAtoms.zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    let ops := HodgeAtoms.zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
    letI : Algebra ℂ zData.1.1 :=
      (zData.1.2.1.1.comp (algebraMap ℂ R)).toAlgebra'
        fun c x => zData.1.2.1.2 (algebraMap ℂ R c) x
    (∀ (p : ZMod 2) (c : ℂ) (x : zData.1.1), ops.2.2.2 p (c • x) = c • ops.2.2.2 p x) ∧
    (∀ (p : ZMod 2), ops.2.2.2 p 1 = 1) ∧
    (∀ (x : zData.1.1), ops.2.2.2 0 x = x) ∧
    Function.Involutive (ops.2.2.2 1) ∧
    (∀ (w : ℤ) (I : WithBot J →₀ ℕ)
        (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
        (x : zData.1.1),
      HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI
        (ops.2.2.2 1 x) =
      if Odd w then
        -HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI x
      else
        HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI x) := by
  classical
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  let hParityZ : ∀ j, (dz j : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let zData := HodgeAtoms.zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let ops := HodgeAtoms.zBulkSeriesOperations (𝕜 := ℂ) (R := R) pieces d ε hEven hParity
  let zFamily :=
    (signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces
      (fun j : WithBot J => Option.elim j 2 d)
      (fun j : WithBot J => Option.elim j 0 ε) hEven
      (by
        intro j
        cases j with
        | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
        | coe j => exact hParity j)).2.2.2.1
  letI : ∀ w, AddCommGroup (zFamily w) := by
    intro w
    dsimp only [zFamily, signedCoefficientFamily]
    infer_instance
  let completionZ :=
    gradedCompletionIdentification_coefficientRing (𝕜 := ℂ) (R := R) pieces
      (fun j : WithBot J => Option.elim j 2 d)
      (fun j : WithBot J => Option.elim j 0 ε) hEven
      (by
        intro j
        cases j with
        | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
        | coe j => exact hParity j)
  letI : DirectSum.GRing zFamily := completionZ.choose
  letI : Algebra ℂ zData.1.1 :=
    (zData.1.2.1.1.comp (algebraMap ℂ R)).toAlgebra'
      fun c x => zData.1.2.1.2 (algebraMap ℂ R c) x
  have htwist : ∀ p : ZMod 2,
      ops.2.2.2 p = gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w) := by
    intro p
    dsimp only [ops, zBulkSeriesOperations, zFamily]
    rfl
  have hsign_zero : ∀ (P : ℤ → Prop) [DecidablePred P] {w : ℤ} (hP : ¬ P w) (u : zFamily w),
      gradedSign (F := zFamily) P (DirectSum.of zFamily w u) =
        DirectSum.of zFamily w u := by
    intro P _ w hP u
    unfold gradedSign
    rw [DirectSum.map_of]
    simp [hP]
  let zeroIndex : ↥(signedCoefficientFamily (𝕜 := ℂ) (R := R) pieces
      (fun j : WithBot J => Option.elim j 2 d)
      (fun j : WithBot J => Option.elim j 0 ε) hEven
      (by
        intro j
        cases j with
        | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
        | coe j => exact hParity j)).2.2.1 :=
    ⟨0, by intro j _; simp⟩
  have hscalar_mem : ∀ c : ℂ, algebraMap ℂ R c ∈ pieces 0 := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (pieces 0) c (SetLike.one_mem_graded (A := pieces))
  have hscalar_z : ∀ c : ℂ, zData.1.2.1.1 (algebraMap ℂ R c) ∈ zData.1.2.2 0 := by
    intro c
    refine ⟨(Pi.single zeroIndex
      ⟨algebraMap ℂ R c, by simpa [zeroIndex] using hscalar_mem c⟩ : zFamily 0), ?_⟩
    dsimp only [zData, zBulkSeriesRing, zeroIndex]
    exact (completionZ.choose_spec.2.1.choose_spec.1 0
      ⟨algebraMap ℂ R c, hscalar_mem c⟩).symm
  change (∀ (p : ZMod 2) (c : ℂ) (x : zData.1.1), ops.2.2.2 p (c • x) = c • ops.2.2.2 p x) ∧
    (∀ (p : ZMod 2), ops.2.2.2 p 1 = 1) ∧
    (∀ (x : zData.1.1), ops.2.2.2 0 x = x) ∧
    Function.Involutive (ops.2.2.2 1) ∧
    (∀ (w : ℤ) (I : WithBot J →₀ ℕ)
        (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
        (x : zData.1.1),
      HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI
        (ops.2.2.2 1 x) =
      if Odd w then
        -HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI x
      else
        HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI x)
  constructor
  · intro p c x
    change ops.2.2.2 p (zData.1.2.1.1 (algebraMap ℂ R c) * x) =
      zData.1.2.1.1 (algebraMap ℂ R c) * ops.2.2.2 p x
    rw [htwist p]
    obtain ⟨u, hu⟩ := hscalar_z c
    let u' : zFamily 0 := u
    let s : DirectSum ℤ zFamily := DirectSum.of zFamily 0 u'
    have hsu : s = zData.1.2.1.1 (algebraMap ℂ R c) := hu
    have h : ∀ xr : DirectSum ℤ zFamily,
        gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w) (s * xr) =
          s * gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w) xr := by
      intro xr
      induction xr using DirectSum.induction_on with
      | zero =>
        simp only [mul_zero, map_zero]
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [mul_add, map_add, ih₁, ih₂]
      | of w v =>
        let vr : zFamily w := v
        set t : DirectSum ℤ zFamily := DirectSum.of zFamily w vr with ht
        change gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w) (s * t) =
          s * gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w) t
        have hcomm : s * t = t * s := by
          rw [hsu]
          exact zData.1.2.1.2 (algebraMap ℂ R c) t
        have hmem : t * s ∈ zData.1.2.2 w := by
          have h := (signedSeriesRingData_mul_mem_zero_right_and_span_eq_top (k := ℂ) (R := R)
            pieces dz εz hEven hParityZ).1 w t s
            ⟨vr, rfl⟩ ⟨u', rfl⟩
          exact h
        obtain ⟨v', hv'⟩ := hmem
        have hv'' : s * t = DirectSum.of zFamily w v' := by
          rw [hcomm]
          exact hv'.symm
        have hL : gradedSign (F := zFamily) (fun w => p = 1 ∧ Odd w)
            (DirectSum.of zFamily w v') =
            if p = 1 ∧ Odd w then -(DirectSum.of zFamily w v') else DirectSum.of zFamily w v' := by
          by_cases hP : p = 1 ∧ Odd w
          · rw [if_pos hP, gradedSign_of_pos (F := zFamily)
              (fun w => p = 1 ∧ Odd w) hP v']
          · rw [if_neg hP, hsign_zero (fun w => p = 1 ∧ Odd w) hP v']
        rw [hv'', ht, hL]
        split_ifs with hP
        · rw [gradedSign_of_pos (F := zFamily) (fun w => p = 1 ∧ Odd w) hP vr,
            mul_neg, ← ht, hv'']
        · rw [hsign_zero (fun w => p = 1 ∧ Odd w) hP vr, ← ht, hv'']
    rw [← hsu]
    exact h x
  · constructor
    · intro p
      obtain ⟨u, hu⟩ := hscalar_z (1 : ℂ)
      let u' : zFamily 0 := u
      have hu' : DirectSum.of zFamily 0 u' = zData.1.2.1.1 (algebraMap ℂ R 1) := hu
      have h1 : (1 : zData.1.1) = (DirectSum.of zFamily 0 u' : zData.1.1) := by
        rw [hu', map_one (algebraMap ℂ R), map_one zData.1.2.1.1]
      rw [h1]
      have hP : ¬ (p = 1 ∧ Odd (0 : ℤ)) := fun h => Int.not_odd_zero h.2
      rw [htwist p]
      exact hsign_zero (fun w => p = 1 ∧ Odd w) hP u'
    · constructor
      · intro x
        rw [htwist 0]
        have h0 : ∀ xr : DirectSum ℤ zFamily,
            gradedSign (F := zFamily) (fun w => (0 : ZMod 2) = 1 ∧ Odd w) xr = xr := by
          intro xr
          induction xr using DirectSum.induction_on with
          | zero => exact map_zero _
          | add x₁ x₂ ih₁ ih₂ =>
            rw [map_add, ih₁, ih₂]
          | of w v =>
            have hP : ¬ ((0 : ZMod 2) = 1 ∧ Odd w) := by simp
            exact hsign_zero (fun w => (0 : ZMod 2) = 1 ∧ Odd w) hP v
        exact h0 x
      · constructor
        · intro x
          rw [htwist 1]
          have h1 : ∀ xr : DirectSum ℤ zFamily,
              gradedSign (F := zFamily) (fun w => (1 : ZMod 2) = 1 ∧ Odd w)
                (gradedSign (F := zFamily) (fun w => (1 : ZMod 2) = 1 ∧ Odd w) xr) = xr := by
            intro xr
            induction xr using DirectSum.induction_on with
            | zero =>
              change gradedSign (F := zFamily) (fun w => (1 : ZMod 2) = 1 ∧ Odd w)
                (gradedSign (F := zFamily) (fun w => (1 : ZMod 2) = 1 ∧ Odd w) 0) = 0
              rw [map_zero, map_zero]
            | add x₁ x₂ ih₁ ih₂ =>
              rw [map_add, map_add, ih₁, ih₂]
            | of w v =>
              by_cases hw : Odd w
              · have hP : (1 : ZMod 2) = 1 ∧ Odd w := ⟨rfl, hw⟩
                have hinner : gradedSign (F := zFamily)
                    (fun w => (1 : ZMod 2) = 1 ∧ Odd w)
                    (DirectSum.of zFamily w v) = -(DirectSum.of zFamily w v) :=
                  gradedSign_of_pos (F := zFamily)
                    (fun w => (1 : ZMod 2) = 1 ∧ Odd w) hP v
                rw [hinner, map_neg, hinner, neg_neg]
              · have hP : ¬ ((1 : ZMod 2) = 1 ∧ Odd w) := fun h => hw h.2
                rw [hsign_zero (fun w => (1 : ZMod 2) = 1 ∧ Odd w) hP v,
                  hsign_zero (fun w => (1 : ZMod 2) = 1 ∧ Odd w) hP v]
          exact h1 x
        · intro w I hI x
          rw [htwist 1]
          have hval : ∀ y : zData.1.1,
              HodgeAtoms.zBulkSeriesCoefficient (𝕜 := ℂ) (R := R) pieces d ε hEven hParity w I hI y =
                (((show DirectSum ℤ zFamily from y) w ⟨I, hI⟩ :
                  pieces (w - Finsupp.weight (fun j : WithBot J => Option.elim j 2 d)
                    I))).1 := by
            intro y
            rfl
          have hsign_apply : ∀ (P : ℤ → Prop) [DecidablePred P] (y : DirectSum ℤ zFamily),
              (gradedSign (F := zFamily) P y) w = if P w then -(y w) else y w := by
            intro P _ y
            dsimp only [gradedSign]
            rw [DirectSum.map_apply]
            split_ifs with hP
            · simp [negAddMonoidHom_apply]
            · rfl
          rw [hval, hval]
          let y : DirectSum ℤ zFamily := x
          change (((gradedSign (F := zFamily) (fun w' => (1 : ZMod 2) = 1 ∧ Odd w') y) w
              ⟨I, hI⟩ : pieces _).1) = _
          rw [hsign_apply (fun w' => (1 : ZMod 2) = 1 ∧ Odd w') y]
          by_cases hw : Odd w
          · have hP : (1 : ZMod 2) = 1 ∧ Odd w := ⟨rfl, hw⟩
            rw [if_pos hP, if_pos hw]
            rfl
          · have hP : ¬ ((1 : ZMod 2) = 1 ∧ Odd w) := fun h => hw h.2
            rw [if_neg hP, if_neg hw]

end HodgeAtoms
