module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.completed_super_leibniz
public import Mathlib.Algebra.Module.GradedModule

public section

open scoped Classical

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.signedCoefficientFamily

/-- The coordinate derivative on the provider's graded completion, with the
coefficient action constructed by Mathlib's finite graded-sum action and
transported along the decomposition of the coefficient algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations"]
theorem HodgeAtoms.coordinateDerivations
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (𝒜 : ℤ → Submodule 𝕜 R) [GradedAlgebra 𝒜]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j)
    (j : J) :
    let fam := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let Index := ↥fam.2.2.1
    let piece := fam.2.2.2.1
    let S := fam.2.2.2.2.1
    let D : S →ₗ[𝕜] S :=
      DirectSum.toModule 𝕜 ℤ S fun w =>
        (DirectSum.lof 𝕜 ℤ piece (w - d j)).comp
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w)
  (    let tauI {w : ℤ} (I : Index) (hw : w = Finsupp.weight d I.1) : piece w :=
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
    -- real objects from signedCoefficientFamily
    fam.2.2.1 = {I : J →₀ ℕ | ∀ t : J, ε t = 1 → I t ≤ 1} ∧
    fam.2.2.2.1 = piece ∧
    fam.2.2.2.2.1 = S ∧
    -- (1) additive and 𝕜-linear structure, and coefficient identities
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
        if k = j then DirectSum.lof 𝕜 ℤ piece 0 oneFam else 0) ∧
  (    let conv : ∀ w v : ℤ, piece w → piece v → piece (w + v) := fam.2.2.2.2.2
    (piece = fam.2.2.2.1 ∧ S = fam.2.2.2.2.1) ∧
    (∀ (iw : ℤ) (x : piece iw),
      D (DirectSum.lof 𝕜 ℤ piece iw x) =
        DirectSum.lof 𝕜 ℤ piece (iw - d j)
          (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j iw x)) ∧
    ∀ (w v : ℤ) (a : piece w) (b : piece v) (K : Index),
      (D (DirectSum.lof 𝕜 ℤ piece (w + v) (conv w v a b)) (w + v - d j) K : R) =
        (conv (w - d j) v (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) b K : R) +
          algebraMap 𝕜 R ((-1 : 𝕜) ^ ((ε j).val * (w : ZMod 2).val)) *
            (conv w (v - d j) a (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j v b) K : R)) ∧
  (
    ∃ action : Module R S,
      letI := action
      (∀ (n w : ℤ) (c : 𝒜 n) (a : piece w),
       (c : R) • DirectSum.lof 𝕜 ℤ piece w a =
         DirectSum.lof 𝕜 ℤ piece (n + w) (fun I =>
           ⟨(c : R) * (a I : R), by
             have h := SetLike.mul_mem_graded c.property (a I).property
             convert h using 1; congr 1; omega⟩)) ∧
      (∀ (c : R) (x : S),
       c • x = ∑ n ∈ (DirectSum.decompose 𝒜 c).support, ∑ w ∈ x.support,
         DirectSum.lof 𝕜 ℤ piece (n + w) (fun I =>
           ⟨(DirectSum.decompose 𝒜 c n : R) * (x w I : R), by
             have h := SetLike.mul_mem_graded
               (DirectSum.decompose 𝒜 c n).property (x w I).property
             convert h using 1; congr 1; omega⟩)) ∧
     (∀ (c : R) (x : S), D (c • x) = c • D x)) := by
  classical
  refine ⟨HodgeAtoms.gradedCompletionExtension 𝒜 d ε oddPieceZero degreeParity j,
    ⟨⟨rfl, rfl⟩, HodgeAtoms.completedSuperLeibniz 𝒜 d ε oddPieceZero degreeParity j⟩, ?_⟩
  dsimp only
  let fam := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
  let Index := ↥fam.2.2.1
  let piece := fam.2.2.2.1
  let S := fam.2.2.2.2.1
  let homogeneousAction : GradedMonoid.GSMul (fun n => 𝒜 n) piece := {
    smul := fun {n w} c a I =>
      ⟨(c : R) * (a I : R), by
        change (c : R) * (a I : R) ∈ 𝒜 ((n + w) - Finsupp.weight d I.1)
        have h := SetLike.mul_mem_graded c.property (a I).property
        convert h using 1; congr 1; omega⟩
  }
  have hExt {u v : ℤ} (a : piece u) (b : piece v) (huv : u = v)
      (hab : ∀ I, (a I : R) = (b I : R)) :
      GradedMonoid.mk u a = GradedMonoid.mk v b := by
    subst v
    apply congrArg (GradedMonoid.mk u)
    funext I
    exact Subtype.ext (hab I)
  have hOne (a : GradedMonoid piece) :
      (1 : GradedMonoid (fun n => 𝒜 n)) • a = a := by
    rcases a with ⟨w, a⟩
    change GradedMonoid.mk (0 + w) (homogeneousAction.smul
      (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) a) = GradedMonoid.mk w a
    apply hExt _ _ (zero_add w)
    intro I
    exact one_mul _
  have hMul (c b : GradedMonoid (fun n => 𝒜 n)) (a : GradedMonoid piece) :
      (c * b) • a = c • b • a := by
    rcases c with ⟨n, c⟩
    rcases b with ⟨m, b⟩
    rcases a with ⟨w, a⟩
    change GradedMonoid.mk ((n + m) + w)
        (homogeneousAction.smul (⟨(c : R) * (b : R),
          SetLike.mul_mem_graded c.property b.property⟩ : 𝒜 (n + m)) a) =
      GradedMonoid.mk (n + (m + w))
        (homogeneousAction.smul c (homogeneousAction.smul b a))
    apply hExt _ _ (add_assoc n m w)
    intro I
    exact mul_assoc _ _ _
  let gradedAction : DirectSum.Gmodule (fun n => 𝒜 n) piece := {
    toGSMul := homogeneousAction
    one_smul := hOne
    mul_smul := hMul
    smul_add := by
      intro n w c a b
      funext I
      apply Subtype.ext
      exact mul_add _ _ _
    smul_zero := by
      intro n w c
      funext I
      apply Subtype.ext
      exact mul_zero _
    add_smul := by
      intro n w c b a
      funext I
      apply Subtype.ext
      exact add_mul _ _ _
    zero_smul := by
      intro n w a
      funext I
      apply Subtype.ext
      exact zero_mul _ }
  let D : S →ₗ[𝕜] S :=
    DirectSum.toModule 𝕜 ℤ S fun w =>
      (DirectSum.lof 𝕜 ℤ piece (w - d j)).comp
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w)
  have hDof (w : ℤ) (a : piece w) :
      D (DirectSum.of piece w a) = DirectSum.of piece (w - d j)
        (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a) := by
    change D (DirectSum.lof 𝕜 ℤ piece w a) = _
    dsimp only [D]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    rfl
  have hShiftCoe (w : ℤ) (a : piece w)
      (I : Index) :
      (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a I : R) =
        HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I := by
    have h := HodgeAtoms.gradedCompletionExtension 𝒜 d ε oddPieceZero degreeParity j
    rcases h with ⟨_, _, _, _, _, _, hplace, _, hcoe, _, _, _⟩
    have he := hcoe w a I
    rw [hplace, DirectSum.lof_apply] at he
    exact he
  have hDsingle (n w : ℤ) (c : 𝒜 n) (a : piece w) :
      D (DirectSum.of (fun n => 𝒜 n) n c • DirectSum.of piece w a) =
        DirectSum.of (fun n => 𝒜 n) n c • D (DirectSum.of piece w a) := by
    rw [DirectSum.Gmodule.of_smul_of, hDof, hDof, DirectSum.Gmodule.of_smul_of]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    apply hExt _ _ (by change n + w - d j = n + (w - d j); omega)
    intro I
    change (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j (n + w)
      (homogeneousAction.smul c a) I : R) =
        (c : R) * (HodgeAtoms.coordinateShiftHomog 𝒜 d ε j w a I : R)
    rw [hShiftCoe, hShiftCoe]
    change HodgeAtoms.coordinateShift ε j (fun K => (c : R) * (a K : R)) I =
      (c : R) * HodgeAtoms.coordinateShift ε j (fun K => (a K : R)) I
    exact congrFun
      ((HodgeAtoms.coordinateShift ε j).map_smul (c : R) (fun K => (a K : R))) I
  have hDaction (r : DirectSum ℤ (fun n => 𝒜 n)) (x : S) :
      D (r • x) = r • D x := by
    induction r using DirectSum.induction_on with
    | zero => simp
    | of n c =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | of w a => exact hDsingle n w c a
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add r s hr hs => simp only [add_smul, map_add, hr, hs]
  let action : Module R S :=
    Module.compHom S (DirectSum.decomposeRingEquiv 𝒜).toRingHom
  refine ⟨action, ?_, ?_, ?_⟩
  · intro n w c a
    change DirectSum.decompose 𝒜 (c : R) • DirectSum.of piece w a = _
    rw [DirectSum.decompose_coe, DirectSum.Gmodule.of_smul_of]
    rfl
  · intro c x
    change DirectSum.decompose 𝒜 c • x = _
    conv_lhs =>
      rw [← DirectSum.sum_support_of (DirectSum.decompose 𝒜 c),
        ← DirectSum.sum_support_of x]
    simp only [Finset.sum_smul, Finset.smul_sum, DirectSum.Gmodule.of_smul_of]
    rw [Finset.sum_comm]
    rfl
  · intro c x
    exact hDaction (DirectSum.decompose 𝒜 c) x

#print axioms HodgeAtoms.coordinateDerivations
