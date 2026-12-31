module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeAtoms

universe u

/-- The negative twist has the prescribed signed frames and transition factors. -/
@[blueprint "projective_space_negative_twist_frames"]
theorem projectiveSpaceNegativeTwistFrames
    {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (A : ℕ → σ) [GradedRing A] (n : ℕ)
    (x : Fin (n + 1) → B) (hx : ∀ i, x i ∈ A 1) :
    let P := Proj A
    let U (i : Fin (n + 1)) := Proj.basicOpen A (x i)
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let t (i : Fin (n + 1)) : T.val.obj (op (U i)) :=
      let U := U i
      let generator := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
        SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
        U (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])
      (-1 : ℤ) ^ (i : ℕ) • generator
    (∀ i (V : P.Opens) (f : V ⟶ U i),
      Function.Bijective (fun a : P.ringCatSheaf.obj.obj (op V) => a • T.val.map f.op (t i))) ∧
    (∀ i j : Fin (n + 1),
      let V := U i ⊓ U j
      let fi : V ⟶ U i := homOfLE inf_le_left
      let fj : V ⟶ U j := homOfLE inf_le_right
      let r : Γ(P, U i) := Proj.awayToSection A (x i)
        (HomogeneousLocalization.Away.mk A (hx i) 1 (x j) (by simpa using hx j))
      let a : Γ(P, V) := (-1) ^ ((i : ℕ) + (j : ℕ)) * (P.presheaf.map fi.op r) ^ (n + 1)
      T.val.map fi.op (t i) = a • T.val.map fj.op (t j)) := by
  intro P U T t
  constructor
  · intro i V f
    have ht : T.val.map f.op (t i) = (-1 : ℤ) ^ (i : ℕ) • Proj.twistingSheaf.chartGenerator
        (-(n + 1 : ℤ)) (x i) (hx i) V f.le := by
      show ((Proj.twistingSheaf A (-(n + 1 : ℤ))).presheaf.map f.op ((-1 : ℤ) ^ (i : ℕ) •
        Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
        (by push_cast; omega) 1 (x i ^ (n + 1)) SetLike.GradedOne.one_mem
        (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
        (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]))) =
        (-1 : ℤ) ^ (i : ℕ) • Proj.twistingSheaf.chartGenerator (-(n + 1 : ℤ)) (x i) (hx i) V f.le
      apply Proj.twistingSheaf.ext
      intro y
      rw [Proj.twistingSheaf.res_apply]
      have e1 : ((((-1 : ℤ) ^ (i : ℕ) •
          (Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
            (by push_cast; omega) 1 (x i ^ (n + 1)) SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]))).val (f y))) =
          (-1 : ℤ) ^ (i : ℕ) • ((Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
            SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])).val (f y)) := rfl
      have e2 : ((((-1 : ℤ) ^ (i : ℕ) •
          (Proj.twistingSheaf.chartGenerator (-(n + 1 : ℤ)) (x i) (hx i) V f.le)).val y)) =
          (-1 : ℤ) ^ (i : ℕ) • ((Proj.twistingSheaf.chartGenerator (-(n + 1 : ℤ)) (x i)
            (hx i) V f.le).val y) := rfl
      rw [e1, e2]
      rw [Proj.twistingSheaf.const_apply, Proj.twistingSheaf.chartGenerator_apply]
      have h1 : (-((n : ℤ) + 1)).toNat = 0 := by
        apply Int.toNat_of_nonpos
        omega
      have h2 : (- -((n : ℤ) + 1)).toNat = n + 1 := by simp
      rw [h1, h2, pow_zero]
    have hcomp : (fun a : P.ringCatSheaf.obj.obj (op V) => a • T.val.map f.op (t i)) =
        (fun s : T.val.obj (op V) => (-1 : ℤ) ^ (i : ℕ) • s) ∘
          (Proj.twistingSheaf.chartSectionsLinearEquiv (-(n + 1 : ℤ)) (x i) (hx i) V f.le) := by
      funext a
      simp only [ht]
      have h1 := Proj.twistingSheaf.chartSectionsLinearEquiv_apply (-(n + 1 : ℤ)) (x i) (hx i) V
        f.le a
      have hb : (((fun s : T.val.obj (op V) => (-1 : ℤ) ^ (i : ℕ) • s) ∘
          (Proj.twistingSheaf.chartSectionsLinearEquiv (-(n + 1 : ℤ)) (x i) (hx i) V f.le)) a) =
          (-1 : ℤ) ^ (i : ℕ) • ((Proj.twistingSheaf.chartSectionsLinearEquiv (-(n + 1 : ℤ)) (x i)
            (hx i) V f.le) a) := rfl
      rw [hb, h1]
      exact smul_comm (M := Γ(Proj A, V)) (N := ℤ) a ((-1 : ℤ) ^ (i : ℕ))
        (Proj.twistingSheaf.chartGenerator (-(n + 1 : ℤ)) (x i) (hx i) V f.le)
    have hbij : Function.Bijective (fun a : P.ringCatSheaf.obj.obj (op V) =>
        a • T.val.map f.op (t i)) := by
      rw [hcomp]
      apply Function.Bijective.comp
      · refine ⟨?_, ?_⟩
        · intro s u hsu
          have hsu' : (-1 : ℤ) ^ (i : ℕ) • s = (-1 : ℤ) ^ (i : ℕ) • u := hsu
          have hc : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
            simp [← pow_add]
          have hss : (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • s) = s := by
            rw [← mul_smul, hc, one_smul]
          have hss' : (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • u) = u := by
            rw [← mul_smul, hc, one_smul]
          have h1 : (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • s) =
              (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • u) := by
            rw [hsu']
          rwa [hss, hss'] at h1
        · intro s
          have hc : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
            simp [← pow_add]
          have hss : (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • s) = s := by
            rw [← mul_smul, hc, one_smul]
          exact ⟨(-1 : ℤ) ^ (i : ℕ) • s, hss⟩
      · exact LinearEquiv.bijective _
    exact hbij
  · intro i j
    have htr : let V := U i ⊓ U j
               let fi : V ⟶ U i := homOfLE inf_le_left
               let fj : V ⟶ U j := homOfLE inf_le_right
               let r : Γ(P, U i) := Proj.awayToSection A (x i)
                 (HomogeneousLocalization.Away.mk A (hx i) 1 (x j) (by simpa using hx j))
               let a : Γ(P, V) := (-1) ^ ((i : ℕ) + (j : ℕ)) * (P.presheaf.map fi.op r) ^ (n + 1)
               T.val.map fi.op (t i) = a • T.val.map fj.op (t j) := by
      intro V fi fj r a
      show ((Proj.twistingSheaf A (-(n + 1 : ℤ))).presheaf.map fi.op ((-1 : ℤ) ^ (i : ℕ) •
        Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
          (by push_cast; omega) 1 (x i ^ (n + 1)) SetLike.GradedOne.one_mem
          (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
          (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]))) =
        a • ((Proj.twistingSheaf A (-(n + 1 : ℤ))).presheaf.map fj.op ((-1 : ℤ) ^ (j : ℕ) •
        Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
          (by push_cast; omega) 1 (x j ^ (n + 1)) SetLike.GradedOne.one_mem
          (by simpa using SetLike.pow_mem_graded (n + 1) (hx j)) (U j)
          (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])))
      apply Proj.twistingSheaf.ext
      intro y
      rw [Proj.twistingSheaf.res_apply]
      rw [Proj.twistingSheaf.smul_apply]
      rw [Proj.twistingSheaf.res_apply]
      have ha : a = (-1) ^ ((i : ℕ) + (j : ℕ)) * (P.presheaf.map fi.op r) ^ (n + 1) := rfl
      rw [ha]
      have ei : ((((-1 : ℤ) ^ (i : ℕ) •
          (Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
            (by push_cast; omega) 1 (x i ^ (n + 1)) SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]))).val (fi y))) =
          (-1 : ℤ) ^ (i : ℕ) • ((Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
            SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx i)) (U i)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])).val (fi y)) := rfl
      have ej : ((((-1 : ℤ) ^ (j : ℕ) •
          (Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) (i := n + 1) (j := 0)
            (by push_cast; omega) 1 (x j ^ (n + 1)) SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx j)) (U j)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)]))).val (fj y))) =
          (-1 : ℤ) ^ (j : ℕ) • ((Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
            (i := n + 1) (j := 0) (by push_cast; omega) 1 (x j ^ (n + 1))
            SetLike.GradedOne.one_mem
            (by simpa using SetLike.pow_mem_graded (n + 1) (hx j)) (U j)
            (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])).val (fj y)) := rfl
      rw [ei, ej]
      rw [Proj.twistingSheaf.const_apply]
      rw [Proj.twistingSheaf.const_apply]
      have hmul : ∀ (s t : Γ(P, V)), ((s * t).val y) = (s.val y) * (t.val y) := fun s t => rfl
      have hpow : ∀ (s : Γ(P, V)) (k : ℕ), ((s ^ k).val y) = (s.val y) ^ k := fun s k => rfl
      have er : ((P.presheaf.map fi.op r).val y) = r.val (fi y) := rfl
      have hr : r = Proj.awayToSection A (x i)
          (HomogeneousLocalization.Away.mk A (hx i) 1 (x j) (by simpa using hx j)) := rfl
      rw [hmul, hpow, hpow, er, hr]
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
      have hval : (((Proj.awayToSection A (x i)
          (HomogeneousLocalization.Away.mk A (hx i) 1 (x j) (by simpa using hx j))).val (fi y)).val) =
          Localization.mk (x j) ⟨x i ^ 1, fun h ↦ (fi y).property
            ((fi y).val.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
      have hneg : (HomogeneousLocalization.val (((-1 : Γ(P, V)).val y))) = -1 := by
        have h1 : (((-1 : Γ(P, V)).val y)) = (-1) := rfl
        rw [h1]
        simp
      rw [zsmul_eq_mul]
      rw [zsmul_eq_mul]
      rw [hneg]
      rw [HomogeneousLocalization.val_pow]
      rw [hval]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [Localization.mk_pow]
      ring_nf
      rw [Localization.mk_mul]
      have hev : Even ((j : ℕ) * 2) := ⟨(j : ℕ), by ring⟩
      rw [Even.neg_one_pow hev]
      simp only [mul_one]
      congr 1
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      ring
    exact htr

end HodgeAtoms
