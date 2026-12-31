module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
public import Mathlib.LinearAlgebra.Pi

public section

open DirectSum

/-- Coefficient-shift operator `D_j` on families of coefficients, R-linear. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension.coordinate_shift"]
noncomputable def HodgeAtoms.coordinateShift
    {R : Type*} [CommRing R]
    {J : Type*} [Fintype J] [LinearOrder J]
    (ε : J → ZMod 2) (j : J) :
    ({I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1} → R) →ₗ[R]
      ({I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1} → R) :=
  let Index := {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1}
  LinearMap.pi fun (I : Index) =>
    let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
    (if h : ∀ t : J, ε t = 1 → Iplus t ≤ 1 then
      let exp : ℕ :=
        (ε j).val * ∑ k : J, if k < j then (ε k).val * I.val k else 0
      let scalar : R := (-1 : R) ^ exp * ((I.val j + 1 : ℕ) : R)
      scalar • (LinearMap.proj (⟨Iplus, h⟩ : Index) : (Index → R) →ₗ[R] R)
    else
      0 : (Index → R) →ₗ[R] R)

/-- Homogeneous restriction of `D_j`, sending `S_w` into `S_{w - d(j)}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension.homogeneous_restriction"]
noncomputable def HodgeAtoms.coordinateShiftHomog
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (j : J) (w : ℤ) :
    (∀ I : {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1},
      𝒜 (w - Finsupp.weight d I.1)) →ₗ[𝕜]
    (∀ I : {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1},
      𝒜 (w - d j - Finsupp.weight d I.1)) :=
  LinearMap.pi fun I =>
    LinearMap.codRestrict (𝒜 (w - d j - Finsupp.weight d I.1))
      { toFun := fun a => HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I
        map_add' := fun x y => by
          change HodgeAtoms.coordinateShift ε j
              ((fun K => (x K : R)) + fun K => (y K : R)) I =
            HodgeAtoms.coordinateShift ε j (fun K => (x K : R)) I +
              HodgeAtoms.coordinateShift ε j (fun K => (y K : R)) I
          rw [map_add]
          rfl
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]
          have hx :
              (fun K => (c • (x K : R))) =
                (algebraMap 𝕜 R c) • fun K => (x K : R) := by
            funext K
            simp [Algebra.smul_def]
          rw [hx, map_smul]
          simp [Pi.smul_apply, smul_eq_mul, Algebra.smul_def] }
      (fun a => by
        let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
        have happly :
            HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I =
              if h : ∀ t : J, ε t = 1 → Iplus t ≤ 1 then
                let exp : ℕ :=
                  (ε j).val * ∑ k : J, if k < j then (ε k).val * I.val k else 0
                (-1 : R) ^ exp *
                  ((I.val j + 1 : ℕ) : R) * (a ⟨Iplus, h⟩ : R)
              else 0 := by
          simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
          split_ifs with h
          · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          · rfl
        change HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I ∈
          𝒜 (w - d j - Finsupp.weight d I.1)
        rw [happly]
        have hdeg :
            w - Finsupp.weight d Iplus = w - d j - Finsupp.weight d I.1 := by
          dsimp [Iplus]
          rw [map_add, Finsupp.weight_single, one_nsmul]
          omega
        split_ifs with h
        · let n : ℕ := I.val j + 1
          let s : 𝕜 := (-1 : 𝕜) ^ ((ε j).val *
            ∑ k : J, if k < j then (ε k).val * I.val k else 0)
          have hbase : (a ⟨Iplus, h⟩ : R) ∈ 𝒜 (w - Finsupp.weight d Iplus) :=
            (a ⟨Iplus, h⟩).property
          have hn : n • (a ⟨Iplus, h⟩ : R) ∈ 𝒜 (w - Finsupp.weight d Iplus) :=
            nsmul_mem hbase n
          have hmul :
              algebraMap 𝕜 R s * (n • (a ⟨Iplus, h⟩ : R)) ∈
                𝒜 (0 + (w - Finsupp.weight d Iplus)) :=
            SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded 𝒜 s) hn
          have hmem : algebraMap 𝕜 R s * ((n : R) * (a ⟨Iplus, h⟩ : R)) ∈
              𝒜 (w - Finsupp.weight d Iplus) := by
            simpa [nsmul_eq_mul, zero_add] using hmul
          dsimp
          have hval :
              (-1 : R) ^ ((ε j).val *
                  ∑ k : J, if k < j then (ε k).val * I.val k else 0) *
                ((I.val j + 1 : ℕ) : R) * (a ⟨Iplus, h⟩ : R) =
              algebraMap 𝕜 R s * ((n : R) * (a ⟨Iplus, h⟩ : R)) := by
            simp [s, n, mul_assoc, map_pow, map_neg, map_one]
          rw [hval]
          exact hdeg ▸ hmem
        · exact zero_mem _)

/-- The assembled operator `D_j : S → S` on `S = ⊕_w S_w` from
`HodgeAtoms.signedCoefficientFamily` is additive and `𝕜`-linear, sends `S_w`
into `S_{w-d(j)}`, shifts parity by `ε(j)`, agrees with the stated left
monomial derivative, and satisfies `D_j(τ^k)=δ_j^k`. The coefficient-family
shift itself is `R`-linear. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension"]
theorem HodgeAtoms.gradedCompletionExtension
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j)
    (j : J) :
    let fam := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Index := {I : J →₀ ℕ // ∀ t : J, ε t = 1 → I t ≤ 1}
    let piece : ℤ → Type _ :=
      fun w => ∀ I : Index, 𝒜 (w - Finsupp.weight d I.1)
    let S := DirectSum ℤ piece
    let tauI {w : ℤ} (I : Index) (hw : w = Finsupp.weight d I.1) : piece w :=
      fun K =>
        if h : K.val = I.val then
          ⟨(1 : R), by
            rw [h, hw, sub_self]
            exact SetLike.one_mem_graded 𝒜⟩
        else
          0
    let tau (k : J) : piece (d k) := fun I =>
      if h : I.val = Finsupp.single k (1 : ℕ) then
        ⟨(1 : R), by
          rw [h, Finsupp.weight_single, one_nsmul, sub_self]
          exact SetLike.one_mem_graded 𝒜⟩
      else
        0
    let oneFam : piece 0 := fun I =>
      if h : I.val = 0 then
        ⟨(1 : R), by
          rw [h, map_zero, sub_zero]
          exact SetLike.one_mem_graded 𝒜⟩
      else
        0
    let Ipred (I : Index) (_hI : I.val j ≠ 0) : Index :=
      ⟨I.val - Finsupp.single j (1 : ℕ), fun t ht =>
        (Nat.sub_le _ _).trans (I.property t ht)⟩
    let hdegI (I : Index) (hI : I.val j ≠ 0) :
        Finsupp.weight d (Ipred I hI).1 = Finsupp.weight d I.1 - d j := by
      have hle : Finsupp.single j (1 : ℕ) ≤ I.val := by
        intro t
        simp only [Finsupp.single_apply]
        split_ifs with ht
        · subst ht
          exact Nat.one_le_iff_ne_zero.mpr hI
        · exact Nat.zero_le _
      have hadd : (Ipred I hI).1 + Finsupp.single j (1 : ℕ) = I.val := by
        change (I.val - Finsupp.single j (1 : ℕ)) + Finsupp.single j (1 : ℕ) = I.val
        exact tsub_add_cancel_of_le hle
      have hw := congrArg (Finsupp.weight d) hadd
      rw [map_add, Finsupp.weight_single, one_nsmul] at hw
      omega
    let D : S →ₗ[𝕜] S :=
      DirectSum.toModule 𝕜 ℤ S fun w =>
        (DirectSum.lof 𝕜 ℤ piece (w - d j)).comp
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w)
    -- real objects from signedCoefficientFamily
    fam.2.2.1 = {I : J →₀ ℕ | ∀ t : J, ε t = 1 → I t ≤ 1} ∧
    fam.2.2.2.1 = piece ∧
    fam.2.2.2.2.1 = S ∧
    -- (1) assembled D : S → S is additive and 𝕜-linear
    (∀ (x y : S), D (x + y) = D x + D y) ∧
    (∀ (c : 𝕜) (x : S), D (c • x) = c • D x) ∧
    (∀ (c : R) (a : Index → R),
      HodgeAtoms.coordinateShift ε j (c • a) = c • HodgeAtoms.coordinateShift ε j a) ∧
    -- (2) D sends S_w into S_{w-d(j)}
    (∀ (w : ℤ) (a : piece w),
      D (DirectSum.lof 𝕜 ℤ piece w a) =
        DirectSum.lof 𝕜 ℤ piece (w - d j)
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a)) ∧
    -- (3) D shifts parity by ε(j)
    (∀ w : ℤ, ((w - d j : ℤ) : ZMod 2) = (w : ZMod 2) - ε j) ∧
    -- (4) D agrees with the stated left monomial derivative
    (∀ (w : ℤ) (a : piece w) (I : Index),
      (D (DirectSum.lof 𝕜 ℤ piece w a) (w - d j) I : R) =
        HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I) ∧
    (∀ (w : ℤ) (a : piece w) (I : Index),
      (D (DirectSum.lof 𝕜 ℤ piece w a) (w - d j) I : R) =
        let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
        if h : ∀ t : J, ε t = 1 → Iplus t ≤ 1 then
          (-1 : R) ^ ((ε j).val *
              ∑ k : J, if k < j then (ε k).val * I.val k else 0) *
            ((I.val j + 1 : ℕ) : R) * (a ⟨Iplus, h⟩ : R)
        else 0) ∧
    (∀ (I : Index),
      D (DirectSum.lof 𝕜 ℤ piece (Finsupp.weight d I.1) (tauI I rfl)) =
        if hI : I.val j = 0 then 0
        else
          ((-1 : 𝕜) ^ ((ε j).val *
              ∑ k : J, if k < j then (ε k).val * I.val k else 0) *
            (I.val j : 𝕜)) •
            DirectSum.lof 𝕜 ℤ piece (Finsupp.weight d I.1 - d j)
              (tauI (Ipred I hI) (Eq.symm (hdegI I hI)))) ∧
    -- (5) D_j(τ^k) = δ_j^k
    ∀ k : J,
      D (DirectSum.lof 𝕜 ℤ piece (d k) (tau k)) =
        if k = j then DirectSum.lof 𝕜 ℤ piece 0 oneFam else 0 := by
  intro fam Index piece S tauI tau oneFam Ipred hdegI D
  refine ⟨rfl, rfl, rfl, ?Dadd, ?Dsmul, ?Rcoeff, ?homog, ?par,
    ?Dcoe, ?Dformula, ?mono, ?delta⟩
  · intro x y
    exact map_add D x y
  · intro c x
    exact map_smul D c x
  · intro c a
    exact map_smul (HodgeAtoms.coordinateShift ε j) c a
  · intro w a
    dsimp [D]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
  · intro w
    simp [degreeParity j]
  · intro w a I
    have hcomp :
        D (DirectSum.lof 𝕜 ℤ piece w a) =
          DirectSum.lof 𝕜 ℤ piece (w - d j)
            (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) := by
      dsimp [D]
      rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    rw [hcomp, DirectSum.lof_apply]
    simp [HodgeAtoms.coordinateShiftHomog, LinearMap.pi_apply,
      LinearMap.codRestrict_apply]
  · intro w a I
    have hcomp :
        D (DirectSum.lof 𝕜 ℤ piece w a) =
          DirectSum.lof 𝕜 ℤ piece (w - d j)
            (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) := by
      dsimp [D]
      rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hcoe :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a I : R) =
          HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I := by
      simp [HodgeAtoms.coordinateShiftHomog, LinearMap.pi_apply,
        LinearMap.codRestrict_apply]
    rw [hcomp, DirectSum.lof_apply, hcoe]
    let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
    simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
    split_ifs with h
    · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    · rfl
  · intro I
    dsimp [D]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hcoe (w : ℤ) (a : piece w) (K : Index) :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a K : R) =
          HodgeAtoms.coordinateShift ε j (fun T => (a T : R)) K := by
      simp [HodgeAtoms.coordinateShiftHomog, LinearMap.pi_apply,
        LinearMap.codRestrict_apply]
    by_cases hI0 : I.val j = 0
    · simp only [hI0, ↓reduceDIte]
      have hzero :
          HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (Finsupp.weight d I.1)
            (tauI I rfl) = 0 := by
        funext K
        apply Subtype.ext
        rw [hcoe]
        simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
        split_ifs with hadm
        · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          have hne :
              (K.val + Finsupp.single j (1 : ℕ)) ≠ I.val := by
            intro hEq
            have hj := congrArg (fun f : J →₀ ℕ => f j) hEq
            simp [Finsupp.add_apply, hI0] at hj
          have htau :
              ((tauI I rfl ⟨K.val + Finsupp.single j (1 : ℕ), hadm⟩ :
                  𝒜 (Finsupp.weight d I.1 - Finsupp.weight d _)) : R) = 0 := by
            simp [tauI, hne]
          rw [htau, mul_zero]
          simp
        · simp
      rw [hzero, map_zero]
    · simp only [hI0, ↓reduceDIte]
      rw [← LinearMap.map_smul]
      congr 1
      funext K
      apply Subtype.ext
      rw [hcoe]
      simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
      have hle : Finsupp.single j (1 : ℕ) ≤ I.val := by
        intro t
        simp only [Finsupp.single_apply]
        split_ifs with ht
        · subst ht
          exact Nat.one_le_iff_ne_zero.mpr hI0
        · exact Nat.zero_le _
      have hplus :
          K.val + Finsupp.single j (1 : ℕ) = I.val ↔
            K.val = (Ipred I hI0).1 := by
        constructor
        · intro hEq
          refine Finsupp.ext ?_
          intro t
          have ht := congrArg (fun f : J →₀ ℕ => f t) hEq
          dsimp [Ipred]
          rw [Finsupp.single_apply]
          rw [Finsupp.add_apply, Finsupp.single_apply] at ht
          by_cases htj : t = j
          · subst htj
            simp only [↓reduceIte] at ht ⊢
            omega
          · have hjn : ¬ j = t := fun h => htj h.symm
            simp only [hjn, ↓reduceIte] at ht ⊢
            exact ht
        · intro hK
          rw [hK]
          change (I.val - Finsupp.single j (1 : ℕ)) + Finsupp.single j (1 : ℕ) =
            I.val
          exact tsub_add_cancel_of_le hle
      let scalar : 𝕜 :=
        (-1 : 𝕜) ^ ((ε j).val *
            ∑ k : J, if k < j then (ε k).val * I.val k else 0) * (I.val j : 𝕜)
      have hsmul (f : piece (Finsupp.weight d I.1 - d j)) :
          ((scalar • f) K : R) = algebraMap 𝕜 R scalar * (f K : R) := by
        rw [Pi.smul_apply]
        simp [Algebra.smul_def]
      split_ifs with hadm
      · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        by_cases hK : K.val = (Ipred I hI0).1
        · have hIplus : K.val + Finsupp.single j (1 : ℕ) = I.val := hplus.mpr hK
          have htau :
              ((tauI I rfl ⟨K.val + Finsupp.single j (1 : ℕ), hadm⟩ :
                  𝒜 (Finsupp.weight d I.1 - Finsupp.weight d _)) : R) = 1 := by
            simp [tauI, hIplus]
          have hexp :
              (ε j).val * ∑ t : J, (if t < j then (ε t).val * K.val t else 0) =
                (ε j).val * ∑ t : J, (if t < j then (ε t).val * I.val t else 0) := by
            apply congrArg
            refine Finset.sum_congr rfl ?_
            intro t _
            by_cases htj : t < j
            · have ht : K.val t = I.val t := by
                have ht' := congrArg (fun f : J →₀ ℕ => f t) hK
                have hne : j ≠ t := (ne_of_lt htj).symm
                simp only [Ipred, Finsupp.tsub_apply, Finsupp.single_apply,
                  hne, ↓reduceIte] at ht'
                exact ht'
              simp [htj, ht]
            · simp [htj]
          have hn : ((K.val j + 1 : ℕ) : R) = (I.val j : R) := by
            have hj := congrArg (fun f : J →₀ ℕ => f j) hK
            simp only [Ipred, Finsupp.tsub_apply, Finsupp.single_apply,
              ↓reduceIte] at hj
            have : K.val j + 1 = I.val j := by
              omega
            exact congrArg (fun n : ℕ => (n : R)) this
          rw [htau, hexp, hn, mul_one, hsmul]
          simp [tauI, hK, scalar, map_mul, map_pow, map_neg, map_one,
            map_natCast]
        · have hne : K.val + Finsupp.single j (1 : ℕ) ≠ I.val := by
            intro hEq
            exact hK (hplus.mp hEq)
          have htau :
              ((tauI I rfl ⟨K.val + Finsupp.single j (1 : ℕ), hadm⟩ :
                  𝒜 (Finsupp.weight d I.1 - Finsupp.weight d _)) : R) = 0 := by
            simp [tauI, hne]
          rw [htau, mul_zero, hsmul]
          simp [tauI, hK]
      · have hne : K.val ≠ (Ipred I hI0).1 := by
          intro hK
          have : ∀ t : J, ε t = 1 → (K.val + Finsupp.single j (1 : ℕ)) t ≤ 1 := by
            intro t ht
            have hIadm := I.property t ht
            have hEq : K.val + Finsupp.single j (1 : ℕ) = I.val := hplus.mpr hK
            rw [hEq]
            exact hIadm
          exact hadm this
        rw [hsmul]
        simp [tauI, hne]
  · intro k
    dsimp [D]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hplus {I : Index} :
        I.val + Finsupp.single j (1 : ℕ) = Finsupp.single k (1 : ℕ) ↔
          j = k ∧ I.val = 0 := by
      constructor
      · intro h
        have hj : I.val j + 1 = (Finsupp.single k (1 : ℕ) : J →₀ ℕ) j := by
          simpa [Finsupp.add_apply, Finsupp.single_apply] using
            congrArg (fun f : J →₀ ℕ => f j) h
        by_cases hjk : j = k
        · refine ⟨hjk, Finsupp.ext ?_⟩
          intro t
          have ht := congrArg (fun f : J →₀ ℕ => f t) h
          simp only [Finsupp.add_apply, Finsupp.single_apply] at ht
          rw [show k = j from hjk.symm] at ht
          by_cases htj : t = j
          · subst htj
            simpa using ht
          · simpa [htj] using ht
        · have : (Finsupp.single k (1 : ℕ) : J →₀ ℕ) j = 0 :=
            Finsupp.single_eq_of_ne hjk
          rw [this] at hj
          exact (Nat.succ_ne_zero (I.val j) hj).elim
      · rintro ⟨hjk, hI⟩
        rw [hjk, hI]
        simp
    have hcoe (w : ℤ) (a : piece w) (I : Index) :
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a I : R) =
          HodgeAtoms.coordinateShift ε j (fun T => (a T : R)) I := by
      simp [HodgeAtoms.coordinateShiftHomog, LinearMap.pi_apply,
        LinearMap.codRestrict_apply]
    by_cases hjk : k = j
    · simp only [hjk, ↓reduceIte]
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      apply DFinsupp.single_eq_of_sigma_eq
      have hdeg : d k - d j = (0 : ℤ) := by
        rw [hjk, sub_self]
      refine Sigma.ext hdeg ?_
      apply Function.hfunext rfl
      intro I I' hII
      have hIeq : I = I' := eq_of_heq hII
      cases hIeq
      have hdegI' :
          d k - d j - Finsupp.weight d I.1 =
            (0 : ℤ) - Finsupp.weight d I.1 := by
        omega
      have hmem : ∀ r : R,
          r ∈ 𝒜 (d k - d j - Finsupp.weight d I.1) ↔
            r ∈ 𝒜 (0 - Finsupp.weight d I.1) := by
        intro r
        rw [hdegI']
      refine (Subtype.heq_iff_coe_eq hmem).2 ?_
      rw [hcoe]
      let Iplus : J →₀ ℕ := I.val + Finsupp.single j (1 : ℕ)
      simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
      by_cases h0 : I.val = 0
      · have hadm : ∀ t : J, ε t = 1 → Iplus t ≤ 1 := by
          intro t ht
          dsimp [Iplus]
          rw [h0]
          simp [Finsupp.single_apply]
          split_ifs <;> omega
        split_ifs with h
        · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          have hexp :
              (ε j).val * ∑ t : J, (if t < j then (ε t).val * I.val t else 0) =
                0 := by
            simp [h0]
          have hn : ((I.val j + 1 : ℕ) : R) = 1 := by simp [h0]
          have hIplusk :
              I.val + Finsupp.single j (1 : ℕ) = Finsupp.single k (1 : ℕ) := by
            rw [h0, hjk]
            simp
          have htau :
              ((tau k ⟨I.val + Finsupp.single j (1 : ℕ), h⟩ :
                  𝒜 (d k - Finsupp.weight d _)) : R) = 1 := by
            simp [tau, hIplusk]
          have hone : (oneFam I : R) = 1 := by
            simp [oneFam, h0]
          rw [hexp, hn, pow_zero, one_mul, htau, one_mul, hone]
        · exact (h hadm).elim
      · have hone : (oneFam I : R) = 0 := by
          simp [oneFam, h0]
        split_ifs with h
        · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          have hne :
              I.val + Finsupp.single j (1 : ℕ) ≠ Finsupp.single k (1 : ℕ) := by
            intro hh
            exact h0 (hplus.mp hh).2
          have htau :
              ((tau k ⟨I.val + Finsupp.single j (1 : ℕ), h⟩ :
                  𝒜 (d k - Finsupp.weight d _)) : R) = 0 := by
            simp [tau, hne]
          rw [htau, mul_zero, hone]
        · exact hone.symm
    · simp only [hjk, ↓reduceIte]
      have hzero :
          HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (d k) (tau k) = 0 := by
        funext I
        apply Subtype.ext
        rw [hcoe]
        simp only [HodgeAtoms.coordinateShift, LinearMap.pi_apply]
        split_ifs with h
        · rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          have hne :
              I.val + Finsupp.single j (1 : ℕ) ≠ Finsupp.single k (1 : ℕ) := by
            intro hh
            exact hjk (hplus.mp hh).1.symm
          have htau :
              ((tau k ⟨I.val + Finsupp.single j (1 : ℕ), h⟩ :
                  𝒜 (d k - Finsupp.weight d _)) : R) = 0 := by
            simp [tau, hne]
          rw [htau, mul_zero]
          simp
        · simp
      rw [hzero, map_zero]
