module
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_tmul_homogeneous
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_grading_supercomm
import StacksFrontier.Algebra.DifferentialGraded.TensorProductGradedCommutative

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_pairing_graded_comm
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear_mem

public noncomputable section

namespace HodgeAtoms.EquivariantLoop

private def sg (n : ℤ) : ℂ := ((n.negOnePow : ℤ) : ℂ)

private lemma sg_add (a b : ℤ) : sg (a+b) = sg a * sg b := by
  simp only [sg, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

private lemma sign_borel (r : ℤ) (l : ℕ) :
    (if (r : ZMod 2) = 1 then (-1 : ℂ)^l else 1) = sg (r*l) := by
  by_cases hr : (r : ZMod 2) = 1
  · have ho : Odd r := ZMod.intCast_eq_one_iff_odd.mp hr
    obtain ⟨a, ha⟩ := ho
    have he : (r * (l : ℤ)).negOnePow = (l : ℤ).negOnePow := by
      apply (Int.negOnePow_eq_iff _ _).2
      refine ⟨a * l, ?_⟩
      rw [ha]
      ring
    simp only [hr, ite_true, sg, he, Int.cast_negOnePow_natCast]
  · have heven : Even r := Int.not_odd_iff_even.mp (fun ho => hr (ZMod.intCast_eq_one_iff_odd.mpr ho))
    have he : Even (r * (l : ℤ)) := heven.mul_right _
    simp only [hr, ite_false, sg, Int.negOnePow_even _ he, Units.val_one, Int.cast_one]

private lemma sign_bulk (r s : ℤ) :
    (if (r : ZMod 2) = 1 ∧ (s : ZMod 2) = 1 then (-1 : ℂ) else 1) = sg (r*s) := by
  by_cases h : (r : ZMod 2) = 1 ∧ (s : ZMod 2) = 1
  · rw [ite_eq_left h]
    have ho : Odd (r*s) := Int.odd_mul.mpr ⟨ZMod.intCast_eq_one_iff_odd.mp h.1, ZMod.intCast_eq_one_iff_odd.mp h.2⟩
    simp only [sg, Int.negOnePow_odd _ ho, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  · have he : Even (r*s) := Int.not_odd_iff_even.mp (fun ho => h ⟨ZMod.intCast_eq_one_iff_odd.mpr (Int.odd_mul.mp ho).1, ZMod.intCast_eq_one_iff_odd.mpr (Int.odd_mul.mp ho).2⟩)
    simp only [h, ite_false, sg, Int.negOnePow_even _ he, Units.val_one, Int.cast_one]

open HodgeAtoms HodgeAtoms.EquivariantLoop CategoryTheory
open scoped TensorProduct

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
  (d : ℕ+ → ℕ)

private lemma pure_symm (k l : ℕ)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y k)
    (b : borelCohomology (ModuleCat.of ℂ ℂ) Y l)
    (r s : ℤ) (p q : ConeBulkSuperPoly ℂ d)
    (hp : p ∈ (coneBulkSuperGrading ℂ d).piece r)
    (hq : q ∈ (coneBulkSuperGrading ℂ d).piece s) :
    borelBulkBilinear (borelPoincarePairing m hY) d
      (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) k a ⊗ₜ[ℂ] p)
      (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) l b ⊗ₜ[ℂ] q) =
    (((k : ℤ) + r) * ((l : ℤ) + s)).negOnePow •
    borelBulkBilinear (borelPoincarePairing m hY) d
      (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) l b ⊗ₜ[ℂ] q)
      (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) k a ⊗ₜ[ℂ] p) := by
  classical
  let A : BorelCohomologyRing Y ℂ := DirectSum.lof ℂ ℕ _ k a
  let B : BorelCohomologyRing Y ℂ := DirectSum.lof ℂ ℕ _ l b
  let h := borelPoincarePairing m hY
  have hab : h A B = sg ((k:ℤ)*l) • h B A := by
    have hs := borelPoincarePairing_lof_gradedComm m hY l k b a
    simp only [mul_comm l k, ← Int.cast_negOnePow_natCast ℂ, Int.cast_smul_eq_zsmul, sg] at hs ⊢
    exact hs
  have hpq : p*q = sg (r*s) • (q*p) := by
    rw [← sign_bulk]
    have hs := coneBulkSuperGrading_supercomm d r s p q hp hq
    by_cases hc : (r : ZMod 2) = 1 ∧ (s : ZMod 2) = 1
    · rw [ite_eq_left hc] at hs ⊢
      rw [neg_one_smul ℂ (q*p)]
      exact hs
    · rw [ite_eq_right hc] at hs ⊢
      simpa only [one_smul] using hs
  change borelBulkBilinear h d (A ⊗ₜ[ℂ] p) (B ⊗ₜ[ℂ] q) =
    (((k : ℤ) + r) * ((l : ℤ) + s)).negOnePow • borelBulkBilinear h d (B ⊗ₜ[ℂ] q) (A ⊗ₜ[ℂ] p)
  rw [borelBulkBilinear_tmul_homogeneous h d A l b r p q hp,
    borelBulkBilinear_tmul_homogeneous h d B k a s q p hq,
    sign_borel, sign_borel, hab, hpq]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  change (sg (r*l) * (sg (r*s) * sg ((k:ℤ)*l))) • (h B A ⊗ₜ[ℂ] (q*p)) =
    (sg (((k:ℤ)+r)*((l:ℤ)+s)) * sg (s*k)) • (h B A ⊗ₜ[ℂ] (q*p))
  congr 1
  calc
    sg (r*l) * (sg (r*s) * sg ((k:ℤ)*l)) =
        sg (r*l) * sg ((k:ℤ)*l) * sg (r*s) := by ring
    _ = sg (((k:ℤ)+r)*((l:ℤ)+s)) * sg (s*k) := by
      simpa only [sg, Units.val_mul, Int.cast_mul] using
        congrArg (fun t : ℤˣ => ((t : ℤ) : ℂ))
          (Stacks.DifferentialGradedAlgebra.negOnePow_tensorProduct_comm (k : ℤ) r (l : ℤ) s)

/-- The polynomial Borel-bulk Poincaré pairing is graded symmetric. -/
theorem borelBulkPoincarePairing_symmetric (u v : ℤ)
    (x y : BorelCohomologyRing Y ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)
    (hx : x ∈ borelBulkDegreePiece Y d u) (hy : y ∈ borelBulkDegreePiece Y d v) :
    borelBulkBilinear (borelPoincarePairing m hY) d x y =
      (u*v).negOnePow • borelBulkBilinear (borelPoincarePairing m hY) d y x := by
  classical
  letI : AddCommGroup (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) := inferInstance
  letI : Module ℂ (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) := inferInstance
  letI : AddCommGroup ((BorelCohomologyRing Y ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) →ₗ[ℂ] (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)) := inferInstance
  letI : Module ℂ ((BorelCohomologyRing Y ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) →ₗ[ℂ] (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)) := inferInstance
  let B := borelBulkBilinear (borelPoincarePairing m hY) d
  let L := B - ((u*v).negOnePow : ℂ) • B.flip
  have hz : L x y ∈ (⊥ : Submodule ℂ (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d)) := by
    have h1 : borelBulkDegreePiece Y d u ≤ (⊥ : Submodule ℂ _).comap (L.flip y) := by
      refine gradedTensorDegreePiece_le _ _ _ fun k a p hp => ?_
      have h2 : borelBulkDegreePiece Y d v ≤ (⊥ : Submodule ℂ _).comap
          (L (DirectSum.lof ℂ ℕ _ k a ⊗ₜ[ℂ] p)) := by
        refine gradedTensorDegreePiece_le _ _ _ fun l b q hq => ?_
        change L (DirectSum.lof ℂ ℕ _ k a ⊗ₜ[ℂ] p) (DirectSum.lof ℂ ℕ _ l b ⊗ₜ[ℂ] q) ∈ (⊥ : Submodule ℂ (BorelCohomologyRing PUnit.{1} ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d))
        rw [Submodule.mem_bot]
        have ht := pure_symm m hY d k l a b (u-k) (v-l) p q hp hq
        have hk : (k:ℤ) + (u-k) = u := by ring
        have hl : (l:ℤ) + (v-l) = v := by ring
        rw [hk, hl] at ht
        simpa only [L, B, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
          Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, sub_eq_zero] using ht
      exact h2 hy
    exact h1 hx
  have hz' := (Submodule.mem_bot ℂ).mp hz
  simpa only [L, B, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, sub_eq_zero] using hz'

end HodgeAtoms.EquivariantLoop
