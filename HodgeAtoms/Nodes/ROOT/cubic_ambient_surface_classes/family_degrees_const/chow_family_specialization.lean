module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_diagonal_self_intersection
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.SmoothRelativeDimensionShift
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ExcessIntersection
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalGysinClass
import StacksFrontier.AlgebraicGeometry.Chow.DiagonalGysinClassUnit
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IsomorphismBaseChange
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ExteriorProductIntersection
import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosedPointGeneration

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open Stacks.WeilCohomology

namespace HodgeAtoms

/-- The test morphism `(sT ≫ t, id_T) : T ⟶ T ×_{Spec ℂ} T` associated to a section `t` of
`sT : T ⟶ Spec ℂ`. -/
def sectionDiagonalTest {T : Scheme.{0}} (sT : T ⟶ (fieldChowSituation ℂ).S)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) :
    T ⟶ Limits.pullback sT sT :=
  pullback.lift (sT ≫ t) (𝟙 T) (by rw [Category.assoc, htC, Category.comp_id, Category.id_comp])

/-- The canonical morphism `Spec ℂ ⟶ T ×_{T × T} T` from the point into the pullback of the
diagonal `Δ_T` along `sectionDiagonalTest`. -/
def sectionDiagonalPullback {T : Scheme.{0}} (sT : T ⟶ (fieldChowSituation ℂ).S)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) :
    (fieldChowSituation ℂ).S ⟶ Limits.pullback (pullback.diagonal sT) (sectionDiagonalTest sT t htC) :=
  pullback.lift t t (by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, sectionDiagonalTest,
        pullback.lift_fst]
      rw [← Category.assoc, htC, Category.id_comp]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, sectionDiagonalTest,
        pullback.lift_snd])

/-- The square relating `sectionDiagonalTest` and `pullback.fst sT sT` to the section `t` is
cartesian. -/
theorem isPullback_sectionDiagonalTest {T : Scheme.{0}} (sT : T ⟶ (fieldChowSituation ℂ).S)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) :
    IsPullback (sectionDiagonalTest sT t htC) sT (pullback.fst sT sT) t := by
  have hw : sectionDiagonalTest sT t htC ≫ pullback.fst sT sT = sT ≫ t :=
    pullback.lift_fst _ _ _
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux' (PullbackCone.mk (sectionDiagonalTest sT t htC) sT hw) fun s => ?_)
  have h1 : s.fst ≫ pullback.snd sT sT ≫ sT = s.snd := by
    have := congrArg (· ≫ sT) s.condition
    simpa [Category.assoc, htC, pullback.condition] using this
  refine ⟨s.fst ≫ pullback.snd sT sT, ?_, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, sectionDiagonalTest, pullback.lift_fst, ← Category.assoc,
        Category.assoc s.fst, h1]
      exact s.condition.symm
    · simp [sectionDiagonalTest]
  · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
    exact h1
  · intro k hk1 _
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst] at hk1
    have := congrArg (· ≫ pullback.snd sT sT) hk1
    simpa [sectionDiagonalTest, Category.assoc] using this

/-- `sectionDiagonalPullback` is an isomorphism `Spec ℂ ≅ T ×_{T × T} T`. -/
theorem isIso_sectionDiagonalPullback {T : Scheme.{0}} (sT : T ⟶ (fieldChowSituation ℂ).S)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) :
    IsIso (sectionDiagonalPullback sT t htC) := by
  let wt := sectionDiagonalTest sT t htC
  refine ⟨⟨pullback.snd (pullback.diagonal sT) wt ≫ sT, ?_, ?_⟩⟩
  · rw [sectionDiagonalPullback, pullback.lift_snd_assoc, htC]
  · have h1 : pullback.fst (pullback.diagonal sT) wt =
        pullback.snd (pullback.diagonal sT) wt ≫ sT ≫ t := by
      have := congrArg (· ≫ pullback.fst sT sT)
        (pullback.condition (f := pullback.diagonal sT) (g := wt))
      simpa [wt, sectionDiagonalTest, Category.assoc] using this
    have h2 : pullback.snd (pullback.diagonal sT) wt =
        pullback.fst (pullback.diagonal sT) wt := by
      have := congrArg (· ≫ pullback.snd sT sT)
        (pullback.condition (f := pullback.diagonal sT) (g := wt))
      simpa [wt, sectionDiagonalTest, Category.assoc] using this.symm
    apply pullback.hom_ext
    · rw [Category.assoc, sectionDiagonalPullback, pullback.lift_fst, Category.assoc, ← h1,
        Category.id_comp]
    · rw [Category.assoc, sectionDiagonalPullback, pullback.lift_snd, Category.assoc, ← h1, ← h2,
        Category.id_comp]

/-- Capping the diagonal Gysin class of a smooth separated `ℂ`-scheme `T` of relative dimension `m`
against `[T]_m` via a section test morphism `sectionDiagonalTest sT t htC` yields the pushforward
of `[Spec ℂ]_0` along the isomorphism `sectionDiagonalPullback sT t htC`. -/
theorem sectionDiagonal_cap_fundamentalChowClass {T : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) :
    let wt := sectionDiagonalTest sT t htC
    let et := sectionDiagonalPullback sT t htC
    haveI : LocallyOfFiniteType t := by
      have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
    haveI : LocallyOfFiniteType wt := by
      have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
        simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
    haveI : IsIso et := isIso_sectionDiagonalPullback sT t htC
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    (diagonalGysinClass (fieldChowSituation ℂ) sT sT hTm).cap wt m
      (chowGroupCongr (fieldChowSituation ℂ) hwt_s.symm m
        (fundamentalChowClass (fieldChowSituation ℂ) sT m)) =
    chowGroupDegreeEquiv (fieldChowSituation ℂ)
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (by ring : (0 : ℤ) = (m : ℤ) - m)
      (chowPushforwardOfIso (fieldChowSituation ℂ) (t ≫ sT)
        (pullback.fst (pullback.diagonal sT) wt ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) et
        (by
          simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
            pullback.diagonal_fst_assoc]) 0
        (chowGroupCongr (fieldChowSituation ℂ) htC.symm 0
          (fundamentalChowClass (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0))) := by
  intro wt et
  dsimp only
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  have : IsIso et := isIso_sectionDiagonalPullback sT t htC
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  let C := fieldChowSituation ℂ
  let DT := diagonalGysinClass C sT sT hTm
  have hsq_wt := isPullback_sectionDiagonalTest sT t htC
  have hunit := BivariantClass.CompFlatPullbackEqOne.cap_flatPullbackChow
    (hpr := rfl) (hr := relativeDimension_pullback_fst_self sT hTm)
    (diagonalGysinClass_compFlatPullbackEqOne_fst C sT sT hTm)
    t wt sT hsq_wt hTm (by rw [htC, Category.comp_id, hwt_s]) et
    (by simp [et, wt, sectionDiagonalPullback])
    (by simp only [et, wt, sectionDiagonalPullback, pullback.lift_snd_assoc, htC]) 0
    (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0))
  have hfp : flatPullbackChow C (wt ≫ (pullback.fst sT sT ≫ sT)) (t ≫ sT) sT
      (by rw [htC, Category.comp_id, hwt_s]) m hTm 0
      (flatPullbackDescends C _ _ _ _ _ _ _)
      (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0)) ≍
      chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m) := by
    have htr_dim : ∀ {s₁ s₂ : C.S ⟶ C.S} [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂],
        s₁ = s₂ → schemeDeltaDimension C s₁ = schemeDeltaDimension C s₂ := by
      rintro _ _ _ _ rfl; rfl
    have hbase_le : schemeDeltaDimension C (t ≫ sT) ≤ ((0 : ℤ) : EInt) := by
      rw [htr_dim htC, Stacks.WeilDeRham.schemeDeltaDimension_id_fieldChowSituation]
    have hf1 : chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0) =
        fundamentalChowClass C (t ≫ sT) 0 :=
      eq_of_heq ((chowGroupCongr_heq _ _ _ _).trans (fundamentalChowClass_heq_base htC.symm rfl))
    rw [hf1, flatPullbackChow_fundamentalChowClass C _ _ _ _ _ _ _ _ hbase_le]
    exact (fundamentalChowClass_heq_base hwt_s (zero_add (m : ℤ))).trans
      (chowGroupCongr_heq _ _ _ _).symm
  have hcap_heq := BivariantClass.cap_heq_of_heq_degree DT wt (zero_add (m : ℤ)) hfp
  refine eq_of_heq (hcap_heq.symm.trans ((heq_of_eq hunit).trans ?_))
  exact (chowGroupDegreeEquiv_heq _ _ _ _).trans (chowGroupDegreeEquiv_heq _ _ _ _).symm

/-- Capping the diagonal Gysin class of `T` against `c • [T]_m` via a section test morphism has
zero-cycle degree `c`. -/
theorem zeroDegree_sectionDiagonal_cap_zsmul {T : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S) (c : ℤ) :
    let wt := sectionDiagonalTest sT t htC
    haveI : LocallyOfFiniteType wt := by
      have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
        simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
    haveI : IsProper (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
      let et := sectionDiagonalPullback sT t htC
      have : IsIso et := isIso_sectionDiagonalPullback sT t htC
      have hcomp : inv et ≫ 𝟙 (fieldChowSituation ℂ).S =
          pullback.fst (pullback.diagonal sT) wt ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
        rw [← cancel_epi et, IsIso.hom_inv_id_assoc]
        symm
        simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
          pullback.diagonal_fst_assoc, htC]
      exact hcomp ▸ (inferInstance : IsProper (inv et ≫ 𝟙 (fieldChowSituation ℂ).S))
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
      ((diagonalGysinClass (fieldChowSituation ℂ) sT sT hTm).cap wt m
        (chowGroupCongr (fieldChowSituation ℂ) hwt_s.symm m
          (c • fundamentalChowClass (fieldChowSituation ℂ) sT m))) = c := by
  intro wt
  dsimp only
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  let et := sectionDiagonalPullback sT t htC
  have : IsIso et := isIso_sectionDiagonalPullback sT t htC
  have : IsProper (pullback.fst (pullback.diagonal sT) wt ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
    have hcomp : inv et ≫ 𝟙 (fieldChowSituation ℂ).S =
        pullback.fst (pullback.diagonal sT) wt ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
      rw [← cancel_epi et, IsIso.hom_inv_id_assoc]
      symm
      simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
        pullback.diagonal_fst_assoc, htC]
    exact hcomp ▸ (inferInstance : IsProper (inv et ≫ 𝟙 (fieldChowSituation ℂ).S))
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  let C := fieldChowSituation ℂ
  have hDT := sectionDiagonal_cap_fundamentalChowClass sT hTm t htC
  dsimp only at hDT
  rw [map_zsmul, map_zsmul, map_zsmul, hDT]
  have : IsProper (t ≫ sT) := by rw [htC]; infer_instance
  have h1 : zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
      (chowGroupDegreeEquiv C _ (by ring : (0 : ℤ) = (m : ℤ) - m)
        (chowPushforwardOfIso C (t ≫ sT)
          (pullback.fst (pullback.diagonal sT) wt ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) et
          (by simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
            pullback.diagonal_fst_assoc]) 0
          (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0)))) = 1 := by
    have h2 : zeroDegree ℂ
        (pullback.fst (pullback.diagonal sT) wt ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
        (chowGroupDegreeEquiv C _ (by ring : (0 : ℤ) = (m : ℤ) - m)
          (chowPushforwardOfIso C (t ≫ sT)
            (pullback.fst (pullback.diagonal sT) wt ≫
              (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) et
            (by simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
              pullback.diagonal_fst_assoc]) 0
            (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0)))) =
        zeroDegree ℂ
          (pullback.fst (pullback.diagonal sT) wt ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) rfl
          (chowPushforwardOfIso C (t ≫ sT)
            (pullback.fst (pullback.diagonal sT) wt ≫
              (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) et
            (by simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
              pullback.diagonal_fst_assoc]) 0
            (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0))) :=
      zeroDegree_heq rfl _ rfl (chowGroupDegreeEquiv_heq _ _ _ _)
    rw [h2, zeroDegree_chowPushforwardOfIso]
    have h3 : zeroDegree ℂ (t ≫ sT) rfl
        (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0)) =
        zeroDegree ℂ (𝟙 C.S) rfl (fundamentalChowClass C (𝟙 C.S) 0) :=
      zeroDegree_heq htC rfl rfl (chowGroupCongr_heq _ _ _ _)
    rw [h3, zeroDegree_fundamentalChowClass_spec]
  rw [h1, smul_eq_mul, mul_one]

/-- Capping the diagonal Gysin class of `T` against the flat pullback `q^*[T]_m` along
`q ≫ sectionDiagonalTest` yields the pushforward of the fiber's fundamental class `[WW_t]_d`
along the cartesian fiber isomorphism `WW_t ≅ T ×_{T × T} WW`. -/
theorem sectionDiagonal_cap_flatPullback_fundamental
    {T WW WWt : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (q : WW ⟶ T) [Flat q] [LocallyOfFiniteType q]
    (hq : Stacks.AlgebraicGeometry.RelativeDimension q d)
    (hWW : WWt ⟶ WW) (sWW : WWt ⟶ (fieldChowSituation ℂ).S)
    (hsq_WW : IsPullback hWW sWW q t)
    (hsq_dt : IsPullback (sWW ≫ t) hWW (pullback.diagonal sT) (q ≫ sectionDiagonalTest sT t htC)) :
    let C := fieldChowSituation ℂ
    let wt := sectionDiagonalTest sT t htC
    haveI : LocallyOfFiniteType t := by
      have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
    haveI : LocallyOfFiniteType wt := by
      have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
        simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
    haveI : LocallyOfFiniteType sWW :=
      MorphismProperty.of_isPullback hsq_WW (P := @LocallyOfFiniteType) inferInstance
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    (diagonalGysinClass C sT sT hTm).cap (q ≫ wt) ((m : ℤ) + d)
      (flatPullbackChow C ((q ≫ wt) ≫ (pullback.fst sT sT ≫ sT))
        (wt ≫ (pullback.fst sT sT ≫ sT)) q (by simp [Category.assoc]) d hq m
        (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m))) ≍
    chowPushforwardOfIso C sWW
      (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
      hsq_dt.isoPullback.hom
      (by
        dsimp only [wt]
        rw [pullback.diagonal_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, Category.assoc,
          htC, Category.comp_id]) d
      (fundamentalChowClass C sWW d) := by
  intro C wt
  dsimp only
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  have : LocallyOfFiniteType sWW :=
    MorphismProperty.of_isPullback hsq_WW (P := @LocallyOfFiniteType) inferInstance
  have : Flat sWW := MorphismProperty.of_isPullback hsq_WW (P := @Flat) inferInstance
  have hWWd : Stacks.AlgebraicGeometry.RelativeDimension sWW d :=
    Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback hsq_WW hq
  let et := sectionDiagonalPullback sT t htC
  have : IsIso et := isIso_sectionDiagonalPullback sT t htC
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  let DT := diagonalGysinClass C sT sT hTm
  let eWW_dt := hsq_dt.isoPullback
  let q' : Limits.pullback (pullback.diagonal sT) (q ≫ wt) ⟶
      Limits.pullback (pullback.diagonal sT) wt :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ q)
      (by rw [pullback.condition, Category.assoc])
  have hsq_q' : IsPullback (pullback.snd (pullback.diagonal sT) (q ≫ wt)) q' q
      (pullback.snd (pullback.diagonal sT) wt) :=
    isPullback_bivariantBaseChange (pullback.diagonal sT) wt q
  have hq'_fst : q' ≫ pullback.fst (pullback.diagonal sT) wt =
      pullback.fst (pullback.diagonal sT) (q ≫ wt) := pullback.lift_fst _ _ _
  have : LocallyOfFiniteType q' :=
    MorphismProperty.of_isPullback hsq_q' (P := @LocallyOfFiniteType) inferInstance
  have : Flat q' := MorphismProperty.of_isPullback hsq_q' (P := @Flat) inferInstance
  have hcap_fp := DT.cap_flatPullbackChow wt q d hq q' hsq_q' hq'_fst m
    (chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m))
  have hDT_fund := sectionDiagonal_cap_fundamentalChowClass sT hTm t htC
  dsimp only at hDT_fund
  rw [hDT_fund] at hcap_fp
  refine hcap_fp.trans ?_
  have hsq_et : eWW_dt.hom ≫ q' = sWW ≫ et := by
    apply pullback.hom_ext
    · simp [eWW_dt, q', et, wt, sectionDiagonalPullback, Category.assoc]
    · simp [eWW_dt, q', et, wt, sectionDiagonalPullback, hsq_WW.w, Category.assoc]
  have heWW_dt_s :
      eWW_dt.hom ≫ (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) = sWW := by
    dsimp only [eWW_dt, wt]
    rw [pullback.diagonal_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, Category.assoc,
      htC, Category.comp_id]
  have hfp_iso := flatPullbackChow_chowPushforwardOfIso C (t ≫ sT) sWW
    (pullback.fst (pullback.diagonal sT) wt ≫ (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
    (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫ (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
    et (by simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
      pullback.diagonal_fst_assoc])
    eWW_dt.hom heWW_dt_s
    sWW (by rw [htC, Category.comp_id]) q' (by rw [← Category.assoc, hq'_fst])
    hsq_et.symm d hWWd
    (Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback hsq_q' hq) 0
    (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
    (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
    (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0))
  have hfp_spec :
      flatPullbackChow C sWW (t ≫ sT) sWW (by rw [htC, Category.comp_id]) d hWWd 0
        (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0)) ≍
      fundamentalChowClass C sWW d := by
    have htr_dim : ∀ {s₁ s₂ : C.S ⟶ C.S} [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂],
        s₁ = s₂ → schemeDeltaDimension C s₁ = schemeDeltaDimension C s₂ := by
      rintro _ _ _ _ rfl; rfl
    have hbase_le : schemeDeltaDimension C (t ≫ sT) ≤ ((0 : ℤ) : EInt) := by
      rw [htr_dim htC, Stacks.WeilDeRham.schemeDeltaDimension_id_fieldChowSituation]
    have hf1 : chowGroupCongr C htC.symm 0 (fundamentalChowClass C (𝟙 C.S) 0) =
        fundamentalChowClass C (t ≫ sT) 0 :=
      eq_of_heq ((chowGroupCongr_heq _ _ _ _).trans (fundamentalChowClass_heq_base htC.symm rfl))
    rw [hf1, flatPullbackChow_fundamentalChowClass C _ _ _ _ _ _ _ _ hbase_le]
    exact fundamentalChowClass_heq_base rfl (zero_add (d : ℤ))
  refine (flatPullbackChow_heq_of_heq _ _ q' _ d _ (by ring : (m : ℤ) - m = 0) _
    (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
    (chowGroupDegreeEquiv_heq _ _ _ _)).trans ?_
  rw [hfp_iso]
  have hcongr_p : ∀ {n₁ n₂ : ℤ} (hn : n₁ = n₂)
      {x₁ : chowGroup C sWW n₁} {x₂ : chowGroup C sWW n₂}, x₁ ≍ x₂ →
      chowPushforwardOfIso C sWW
        (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        eWW_dt.hom heWW_dt_s n₁ x₁ ≍
      chowPushforwardOfIso C sWW
        (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        eWW_dt.hom heWW_dt_s n₂ x₂ := by
    rintro _ _ rfl _ _ hx; obtain rfl := eq_of_heq hx; rfl
  exact hcongr_p (zero_add (d : ℤ)) hfp_spec

/-- The bivariant restriction of the diagonal Gysin class `Δ_T^!` along
`qY ≫ sectionDiagonalTest sT t htC : Y ⟶ T × T`, transported to base morphism `sY : Y ⟶ Spec ℂ`. -/
noncomputable def sectionDiagonalRestriction
    {T Y : Scheme.{0}} (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (qY : Y ⟶ T) [LocallyOfFiniteType qY]
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (hqY_s : qY ≫ sT = sY) :
    BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      (pullback.snd (pullback.diagonal sT) (qY ≫ sectionDiagonalTest sT t htC) ≫ sY)
      sY (pullback.snd (pullback.diagonal sT) (qY ≫ sectionDiagonalTest sT t htC)) rfl m := by
  let C := fieldChowSituation ℂ
  let wt := sectionDiagonalTest sT t htC
  let qY_w : Y ⟶ Limits.pullback sT sT := qY ≫ wt
  let fT : Limits.pullback (pullback.diagonal sT) qY_w ⟶ Y :=
    pullback.snd (pullback.diagonal sT) qY_w
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  have hqY_w_s : qY_w ≫ (pullback.fst sT sT ≫ sT) = sY := by
    rw [Category.assoc, hwt_s, hqY_s]
  have hfT_s : fT ≫ sY =
      pullback.fst (pullback.diagonal sT) qY_w ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
    rw [← hqY_w_s, ← Category.assoc, ← pullback.condition, Category.assoc]
  exact bivariantClassCongrBase C (gysinSystemOfInvertible C) fT hfT_s.symm hqY_w_s
    (hv := pullbackSnd_comp_structureMorphism_eq C _ _ (pullback.diagonal sT) rfl qY_w)
    (hv' := rfl) m
    (bivariantRestriction C (gysinSystemOfInvertible C)
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) (pullback.fst sT sT ≫ sT)
      (pullback.diagonal sT) rfl qY_w m (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C)
      (diagonalGysinClass C sT sT hTm))

/-- Restricting the diagonal Gysin class `Δ_T^!` along `qY ≫ sectionDiagonalTest : Y ⟶ T × T`
and capping against `q^*[T]_m` via `ii : WW ⟶ Y` (`ii ≫ qY = q`) yields the pushforward of the
fiber fundamental class `[WW_t]_d` along `eWW_fT : WW_t ≅ (T ×_{T × T} Y) ×_Y WW`. -/
theorem bivariantRestriction_sectionDiagonal_cap_flatPullback
    {T Y WW WWt : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (qY : Y ⟶ T) [LocallyOfFiniteType qY]
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (hqY_s : qY ≫ sT = sY)
    (q : WW ⟶ T) [Flat q] [LocallyOfFiniteType q]
    (hq : Stacks.AlgebraicGeometry.RelativeDimension q d)
    (ii : WW ⟶ Y) [LocallyOfFiniteType ii] (hii_q : ii ≫ qY = q)
    (hWW : WWt ⟶ WW) (sWW : WWt ⟶ (fieldChowSituation ℂ).S)
    (hsq_WW : IsPullback hWW sWW q t)
    (hsq_dt : IsPullback (sWW ≫ t) hWW (pullback.diagonal sT) (q ≫ sectionDiagonalTest sT t htC)) :
    let C := fieldChowSituation ℂ
    let wt := sectionDiagonalTest sT t htC
    let qY_w : Y ⟶ Limits.pullback sT sT := qY ≫ wt
    let fT : Limits.pullback (pullback.diagonal sT) qY_w ⟶ Y :=
      pullback.snd (pullback.diagonal sT) qY_w
    haveI : LocallyOfFiniteType sWW :=
      MorphismProperty.of_isPullback hsq_WW (P := @LocallyOfFiniteType) inferInstance
    have hii_s : ii ≫ sY = q ≫ sT := by
      rw [← hqY_s, ← Category.assoc, hii_q]
    have hqWW_wt : ii ≫ qY_w = q ≫ wt := by
      simp only [qY_w, ← Category.assoc, hii_q]
    let αWW : chowGroup C (ii ≫ sY) ((m : ℤ) + d) :=
      chowGroupCongr C hii_s.symm ((m : ℤ) + d)
        (flatPullbackChow C (q ≫ sT) sT q rfl d hq m
          (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
          (fundamentalChowClass C sT m))
    let eWW_fT : WWt ≅ Limits.pullback fT ii :=
      hsq_dt.isoPullback ≪≫ pullback.congrHom rfl hqWW_wt.symm ≪≫
        (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).symm
    have heWW_fT_s : eWW_fT.hom ≫ (pullback.fst fT ii ≫ (fT ≫ sY)) = sWW := by
      have h1 : eWW_fT.hom ≫ pullback.snd fT ii = hWW := by
        simp [eWW_fT, fT, wt, pullbackLeftPullbackSndIso_inv_snd_snd]
      have hcomp : eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT) = hWW ≫ ii := by
        rw [pullback.condition, ← Category.assoc, h1]
      rw [← Category.assoc, ← Category.assoc, Category.assoc eWW_fT.hom, hcomp, Category.assoc,
        hii_s, ← Category.assoc, hsq_WW.w, Category.assoc, htC, Category.comp_id]
    (sectionDiagonalRestriction sT hTm t htC qY sY hqY_s).cap ii ((m : ℤ) + d) αWW =
    chowGroupDegreeEquiv C (pullback.fst fT ii ≫ (fT ≫ sY))
      (by ring : (d : ℤ) = ((m : ℤ) + d) - m)
      (chowPushforwardOfIso C sWW (pullback.fst fT ii ≫ (fT ≫ sY)) eWW_fT.hom heWW_fT_s
        d (fundamentalChowClass C sWW d)) := by
  intro C wt qY_w fT
  dsimp only
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  have : LocallyOfFiniteType sWW :=
    MorphismProperty.of_isPullback hsq_WW (P := @LocallyOfFiniteType) inferInstance
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  have hqY_w_s : qY_w ≫ (pullback.fst sT sT ≫ sT) = sY := by
    rw [Category.assoc, hwt_s, hqY_s]
  have hfT_s : fT ≫ sY =
      pullback.fst (pullback.diagonal sT) qY_w ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
    rw [← hqY_w_s, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hii_s : ii ≫ sY = q ≫ sT := by
    rw [← hqY_s, ← Category.assoc, hii_q]
  have hqWW_wt : ii ≫ qY_w = q ≫ wt := by
    simp only [qY_w, ← Category.assoc, hii_q]
  let DT := diagonalGysinClass C sT sT hTm
  let DT_Y_raw := bivariantRestriction C (gysinSystemOfInvertible C)
    (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) (pullback.fst sT sT ≫ sT)
    (pullback.diagonal sT) rfl qY_w m (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) DT
  let αWW : chowGroup C (ii ≫ sY) ((m : ℤ) + d) :=
    chowGroupCongr C hii_s.symm ((m : ℤ) + d)
      (flatPullbackChow C (q ≫ sT) sT q rfl d hq m
        (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (fundamentalChowClass C sT m))
  let eWW_dt := hsq_dt.isoPullback
  let eWW_fT : WWt ≅ Limits.pullback fT ii :=
    eWW_dt ≪≫ pullback.congrHom rfl hqWW_wt.symm ≪≫
      (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).symm
  have heWW_dt_s :
      eWW_dt.hom ≫ (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) = sWW := by
    dsimp only [eWW_dt, wt]
    rw [pullback.diagonal_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, Category.assoc,
      htC, Category.comp_id]
  have hdt_fund := sectionDiagonal_cap_flatPullback_fundamental sT hTm t htC q hq hWW sWW
    hsq_WW hsq_dt
  dsimp only at hdt_fund
  refine eq_of_heq ?_
  have hDT_Y_eval :
      (sectionDiagonalRestriction sT hTm t htC qY sY hqY_s).cap ii ((m : ℤ) + d) αWW ≍
      DT_Y_raw.cap ii ((m : ℤ) + d)
        (chowGroupCongr C (congrArg (ii ≫ ·) hqY_w_s.symm) ((m : ℤ) + d) αWW) := by
    dsimp only [sectionDiagonalRestriction]
    exact bivariantClassCongrBase_cap C (gysinSystemOfInvertible C) fT hfT_s.symm hqY_w_s
      (hv := pullbackSnd_comp_structureMorphism_eq C _ _ (pullback.diagonal sT) rfl qY_w)
      (hv' := rfl) m DT_Y_raw ii ((m : ℤ) + d)
      (chowGroupCongr C (congrArg (ii ≫ ·) hqY_w_s.symm) ((m : ℤ) + d) αWW) αWW
      (chowGroupCongr_heq C (congrArg (ii ≫ ·) hqY_w_s.symm) ((m : ℤ) + d) αWW)
  refine hDT_Y_eval.trans ?_
  rw [bivariantRestriction_cap]
  dsimp only [bivariantRestrictionCap]
  have hcomp_ii_q :
      DT.cap (ii ≫ qY_w) ((m : ℤ) + d)
        (chowGroupCongr C (Category.assoc ii qY_w (pullback.fst sT sT ≫ sT)).symm ((m : ℤ) + d)
          (chowGroupCongr C (congrArg (ii ≫ ·) hqY_w_s.symm) ((m : ℤ) + d) αWW)) =
      chowPushforwardOfIso C
        (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (pullback.fst (pullback.diagonal sT) (ii ≫ qY_w) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (pullback.congrHom rfl hqWW_wt.symm).hom (by simp) (((m : ℤ) + d) - m)
        (DT.cap (q ≫ wt) ((m : ℤ) + d)
          (flatPullbackChow C ((q ≫ wt) ≫ (pullback.fst sT sT ≫ sT))
            (wt ≫ (pullback.fst sT sT ≫ sT)) q (by simp [Category.assoc]) d hq m
            (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
            (chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m)))) := by
    have harg :
        chowGroupCongr C (Category.assoc ii qY_w (pullback.fst sT sT ≫ sT)).symm ((m : ℤ) + d)
          (chowGroupCongr C (congrArg (ii ≫ ·) hqY_w_s.symm) ((m : ℤ) + d) αWW) ≍
        flatPullbackChow C ((q ≫ wt) ≫ (pullback.fst sT sT ≫ sT))
          (wt ≫ (pullback.fst sT sT ≫ sT)) q (by simp [Category.assoc]) d hq m
          (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
          (chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m)) := by
      refine (chowGroupCongr_heq _ _ _ _).trans ((chowGroupCongr_heq _ _ _ _).trans
        ((chowGroupCongr_heq _ _ _ _).trans ?_))
      have hfp_congr : ∀ (s₁ s₂ : WW ⟶ C.S) (t₁ t₂ : T ⟶ C.S)
          [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂]
          [LocallyOfFiniteType t₁] [LocallyOfFiniteType t₂]
          (hs : s₁ = s₂) (ht' : t₁ = t₂)
          (hf1 : q ≫ t₁ = s₁) (hf2 : q ≫ t₂ = s₂)
          (x₁ : chowGroup C t₁ m) (x₂ : chowGroup C t₂ m),
          x₁ ≍ x₂ →
          flatPullbackChow C s₁ t₁ q hf1 d hq m
            (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _) x₁ ≍
          flatPullbackChow C s₂ t₂ q hf2 d hq m
            (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _) x₂ := by
        rintro _ _ _ _ _ _ _ _ rfl rfl _ _ _ _ hx
        obtain rfl := eq_of_heq hx
        rfl
      exact hfp_congr _ _ _ _ (by rw [Category.assoc, hwt_s]) hwt_s.symm rfl
        (by simp [Category.assoc]) _ _ (chowGroupCongr_heq _ _ _ _).symm
    have hcap_tr : ∀ (g₁ g₂ : WW ⟶ Limits.pullback sT sT)
        [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂] (hg : g₁ = g₂)
        (β₁ : chowGroup C (g₁ ≫ (pullback.fst sT sT ≫ sT)) ((m : ℤ) + d))
        (β₂ : chowGroup C (g₂ ≫ (pullback.fst sT sT ≫ sT)) ((m : ℤ) + d)),
        β₁ ≍ β₂ →
        DT.cap g₁ ((m : ℤ) + d) β₁ =
          chowPushforwardOfIso C
            (pullback.fst (pullback.diagonal sT) g₂ ≫
              (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
            (pullback.fst (pullback.diagonal sT) g₁ ≫
              (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
            (pullback.congrHom rfl hg.symm).hom (by simp) (((m : ℤ) + d) - m)
            (DT.cap g₂ ((m : ℤ) + d) β₂) := by
      rintro _ _ _ _ rfl _ _ hβ
      obtain rfl := eq_of_heq hβ
      simp [chowPushforwardOfIso_id]
    exact hcap_tr _ _ hqWW_wt _ _ harg
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hcomp_ii_q, chowPushforwardOfIso_comp_apply]
  have hcomp_heq :
      chowPushforwardOfIso C
        (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (pullback.fst fT ii ≫
          (pullback.fst (pullback.diagonal sT) qY_w ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))))
        ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
          (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv)
        (by simp [fT]) (((m : ℤ) + d) - m)
        (DT.cap (q ≫ wt) ((m : ℤ) + d)
          (flatPullbackChow C ((q ≫ wt) ≫ (pullback.fst sT sT ≫ sT))
            (wt ≫ (pullback.fst sT sT ≫ sT)) q (by simp [Category.assoc]) d hq m
            (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
            (chowGroupCongr C hwt_s.symm m (fundamentalChowClass C sT m)))) ≍
      chowPushforwardOfIso C
        (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (pullback.fst fT ii ≫ (fT ≫ sY))
        ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
          (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv)
        (by simp [fT, hfT_s]) d
        (chowPushforwardOfIso C sWW
          (pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
          eWW_dt.hom heWW_dt_s d
          (fundamentalChowClass C sWW d)) := by
    have hbase_fT :
        pullback.fst fT ii ≫
          (pullback.fst (pullback.diagonal sT) qY_w ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) =
        pullback.fst fT ii ≫ (fT ≫ sY) := by
      rw [hfT_s]
    let sA₀ : Limits.pullback (pullback.diagonal sT) (q ≫ wt) ⟶ C.S :=
      pullback.fst (pullback.diagonal sT) (q ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))
    have hpf_tr : ∀ (sB₁ sB₂ : Limits.pullback fT ii ⟶ C.S)
        [LocallyOfFiniteType sB₁] [LocallyOfFiniteType sB₂] (hsB : sB₁ = sB₂)
        (hf1 : ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
            (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv) ≫ sB₁ = sA₀)
        (hf2 : ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
            (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv) ≫ sB₂ = sA₀)
        {k₁ k₂ : ℤ} (hk : k₁ = k₂)
        (x₁ : chowGroup C sA₀ k₁) (x₂ : chowGroup C sA₀ k₂), x₁ ≍ x₂ →
        chowPushforwardOfIso C sA₀ sB₁
          ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
            (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv) hf1 k₁ x₁ ≍
        chowPushforwardOfIso C sA₀ sB₂
          ((pullback.congrHom rfl hqWW_wt.symm).hom ≫
            (pullbackLeftPullbackSndIso (pullback.diagonal sT) qY_w ii).inv) hf2 k₂ x₂ := by
      rintro _ _ _ _ rfl _ _ _ _ rfl _ _ hx
      obtain rfl := eq_of_heq hx
      rfl
    exact hpf_tr _ _ hbase_fT (by simp [sA₀, fT]) (by simp [sA₀, fT, hfT_s]) (by ring) _ _ hdt_fund
  refine hcomp_heq.trans ?_
  rw [chowPushforwardOfIso_comp_apply]
  exact (chowGroupDegreeEquiv_heq _ _ _ _).symm

/-- For a cartesian fiber square `IsPullback hWW sWW q t` over a section `t` of `sT : T ⟶ Spec ℂ`,
the square formed by `sWW ≫ t`, `hWW`, `pullback.diagonal sT`, and `q ≫ sectionDiagonalTest` is
cartesian. -/
theorem isPullback_sectionDiagonal_flatFiber
    {T WW WWt : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (q : WW ⟶ T) (hWW : WWt ⟶ WW) (sWW : WWt ⟶ (fieldChowSituation ℂ).S)
    (hsq_WW : IsPullback hWW sWW q t) :
    IsPullback (sWW ≫ t) hWW (pullback.diagonal sT) (q ≫ sectionDiagonalTest sT t htC) := by
  let wt := sectionDiagonalTest sT t htC
  have hw : (sWW ≫ t) ≫ pullback.diagonal sT = hWW ≫ (q ≫ wt) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, wt,
        sectionDiagonalTest, pullback.lift_fst]
      rw [← Category.assoc hWW q, hsq_WW.w, Category.assoc, ← Category.assoc t sT, htC,
        Category.id_comp]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, wt,
        sectionDiagonalTest, pullback.lift_snd]
      exact hsq_WW.w.symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (sWW ≫ t) hWW hw) fun s => ?_)
  have hs_eq : s.snd ≫ q = (s.snd ≫ q ≫ sT) ≫ t := by
    have h1 := congrArg (· ≫ pullback.fst sT sT) s.condition
    have h2 := congrArg (· ≫ pullback.snd sT sT) s.condition
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.diagonal_snd,
      wt, sectionDiagonalTest, pullback.lift_fst, pullback.lift_snd] at h1 h2
    rw [← h2, h1]
    simp only [Category.assoc]
  let u := hsq_WW.lift s.snd (s.snd ≫ q ≫ sT) (by simpa [Category.assoc] using hs_eq)
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
    have hu_s : u ≫ sWW = s.snd ≫ q ≫ sT := hsq_WW.lift_snd _ _ _
    have h2 := congrArg (· ≫ pullback.snd sT sT) s.condition
    simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, wt, sectionDiagonalTest,
      pullback.lift_snd] at h2
    rw [← Category.assoc, hu_s, ← hs_eq, h2]
  · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
    exact hsq_WW.lift_fst _ _ _
  · intro k _ hk2
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd] at hk2
    refine hsq_WW.hom_ext ?_ ?_
    · simpa [u] using hk2
    · rw [hsq_WW.lift_snd]
      have := congrArg (· ≫ q ≫ sT) hk2
      rw [Category.assoc, ← Category.assoc hWW q, hsq_WW.w, Category.assoc, htC,
        Category.comp_id] at this
      exact this

/-- Commuting specialization at a section `t : Spec ℂ ⟶ T` past proper pushforward along
`hproj : pullback Δ_p ii ⟶ T`. -/
theorem zeroDegree_sectionDiagonal_cap_pushforward
    {T U WW : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (p : U ⟶ T) [Smooth p] [IsProper p]
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (ii : WW ⟶ Limits.pullback p p) [IsProper ii]
    (α : chowGroup (fieldChowSituation ℂ) (ii ≫ (pullback.fst p p ≫ (p ≫ sT))) ((m : ℤ) + d))
    [LocallyOfFiniteType (sectionDiagonalTest sT t htC)]
    [IsProper (pullback.fst (pullback.diagonal sT) (sectionDiagonalTest sT t htC) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))]
    [IsProper (pullback.fst (pullback.diagonal sT)
      ((pullback.fst (pullback.diagonal p) ii ≫ p) ≫ sectionDiagonalTest sT t htC) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))] :
    let C := fieldChowSituation ℂ
    let sU := p ≫ sT
    let Dp := diagonalGysinClass C sU p hp
    let DT := diagonalGysinClass C sT sT hTm
    let wt := sectionDiagonalTest sT t htC
    let hproj : Limits.pullback (pullback.diagonal p) ii ⟶ T :=
      pullback.fst (pullback.diagonal p) ii ≫ p
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    have hproj_s : hproj ≫ sT =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
    have hwt_hproj : (hproj ≫ wt) ≫ (pullback.fst sT sT ≫ sT) =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      rw [Category.assoc, hwt_s, hproj_s]
    let θ : chowGroup C sT m :=
      chowGroupDegreeEquiv C sT (by ring : ((m : ℤ) + d) - d = m)
        (properChowPushforward C
          (pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))
          sT hproj hproj_s (((m : ℤ) + d) - d)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (Dp.cap ii ((m : ℤ) + d) α))
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
      (DT.cap wt m (chowGroupCongr C hwt_s.symm m θ)) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) (hproj ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
      (by ring : (((m : ℤ) + d) - d) - m = 0)
      (DT.cap (hproj ≫ wt) (((m : ℤ) + d) - d)
        (chowGroupCongr C hwt_hproj.symm (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α))) := by
  intro C sU Dp DT wt hproj
  dsimp only
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  have hproj_s : hproj ≫ sT =
      pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
    simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  have hwt_hproj : (hproj ≫ wt) ≫ (pullback.fst sT sT ≫ sT) =
      pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
    rw [Category.assoc, hwt_s, hproj_s]
  let θ : chowGroup C sT m :=
    chowGroupDegreeEquiv C sT (by ring : ((m : ℤ) + d) - d = m)
      (properChowPushforward C
        (pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))
        sT hproj hproj_s (((m : ℤ) + d) - d)
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (Dp.cap ii ((m : ℤ) + d) α))
  have hθ_eq : chowGroupCongr C hwt_s.symm m θ ≍
      properChowPushforward C ((hproj ≫ wt) ≫ (pullback.fst sT sT ≫ sT))
        (wt ≫ (pullback.fst sT sT ≫ sT)) hproj (by simp [Category.assoc])
        (((m : ℤ) + d) - d)
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (chowGroupCongr C hwt_hproj.symm (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α)) := by
    refine (chowGroupCongr_heq _ _ _ _).trans ((chowGroupDegreeEquiv_heq _ _ _ _).trans ?_)
    have htr : ∀ (sA sA' : (Limits.pullback (pullback.diagonal p) ii : Scheme.{0}) ⟶ C.S)
        (sB sB' : T ⟶ C.S)
        [LocallyOfFiniteType sA] [LocallyOfFiniteType sA']
        [LocallyOfFiniteType sB] [LocallyOfFiniteType sB']
        (hsA : sA = sA') (hsB : sB = sB')
        (hf1 : hproj ≫ sB = sA) (hf2 : hproj ≫ sB' = sA')
        (β₁ : chowGroup C sA (((m : ℤ) + d) - d)) (β₂ : chowGroup C sA' (((m : ℤ) + d) - d)),
        β₁ ≍ β₂ →
        properChowPushforward C sA sB hproj hf1 (((m : ℤ) + d) - d)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _) β₁ ≍
        properChowPushforward C sA' sB' hproj hf2 (((m : ℤ) + d) - d)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _) β₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl _ _ _ _ hβ
      obtain rfl := eq_of_heq hβ
      rfl
    exact htr _ _ _ _ hwt_hproj.symm hwt_s.symm hproj_s (by simp [Category.assoc]) _ _
      (chowGroupCongr_heq _ _ _ _).symm
  have hcap_heq := BivariantClass.cap_heq_of_heq_degree DT wt
    (by ring : (m : ℤ) = ((m : ℤ) + d) - d) hθ_eq
  refine (zeroDegree_heq rfl (sub_self (m : ℤ)) (by ring : (((m : ℤ) + d) - d) - m = 0)
    hcap_heq).trans ?_
  exact zeroDegree_cap_properPushforward _ _ (pullback.diagonal sT) rfl m DT wt hproj
    (((m : ℤ) + d) - d) (by ring) _

/-- Identifying the zero-cycle degree of `Δ_T^! ∩ (Δ_p^! ∩ α)` tested along `hproj ≫ wt` with the
iterated cap product of `sectionDiagonalRestriction` and `Δ_p^!`. -/
theorem zeroDegree_sectionDiagonal_cap_bivariantRestriction
    {T U WW : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (p : U ⟶ T) [Smooth p] [IsProper p]
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (ii : WW ⟶ Limits.pullback p p) [IsProper ii]
    (α : chowGroup (fieldChowSituation ℂ) (ii ≫ (pullback.fst p p ≫ (p ≫ sT))) ((m : ℤ) + d))
    [LocallyOfFiniteType (sectionDiagonalTest sT t htC)]
    [IsProper (pullback.fst (pullback.diagonal sT)
      ((pullback.fst (pullback.diagonal p) ii ≫ p) ≫ sectionDiagonalTest sT t htC) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))]
    [IsProper (pullback.fst
      (pullback.snd (pullback.diagonal sT) ((pullback.fst p p ≫ p) ≫ sectionDiagonalTest sT t htC))
      (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
      (pullback.snd (pullback.diagonal sT) ((pullback.fst p p ≫ p) ≫ sectionDiagonalTest sT t htC) ≫
        (pullback.fst p p ≫ (p ≫ sT))))] :
    let C := fieldChowSituation ℂ
    let sU := p ≫ sT
    let Dp := diagonalGysinClass C sU p hp
    let DT := diagonalGysinClass C sT sT hTm
    let wt := sectionDiagonalTest sT t htC
    let hproj : Limits.pullback (pullback.diagonal p) ii ⟶ T :=
      pullback.fst (pullback.diagonal p) ii ≫ p
    let qUU : Limits.pullback p p ⟶ T := pullback.fst p p ≫ p
    let qUU_w : Limits.pullback p p ⟶ Limits.pullback sT sT := qUU ≫ wt
    let fT : Limits.pullback (pullback.diagonal sT) qUU_w ⟶ Limits.pullback p p :=
      pullback.snd (pullback.diagonal sT) qUU_w
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    have hproj_s : hproj ≫ sT =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
    have hwt_hproj : (hproj ≫ wt) ≫ (pullback.fst sT sT ≫ sT) =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      rw [Category.assoc, hwt_s, hproj_s]
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) (hproj ≫ wt) ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
      (by ring : (((m : ℤ) + d) - d) - m = 0)
      (DT.cap (hproj ≫ wt) (((m : ℤ) + d) - d)
        (chowGroupCongr C hwt_hproj.symm (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α))) =
    zeroDegree ℂ
      (pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
        (fT ≫ (pullback.fst p p ≫ sU)))
      (by ring : (((m : ℤ) + d) - d) - m = 0)
      (bivariantIteratedCap C (gysinSystemOfInvertible C) (pullback.fst p p ≫ sU)
        fT (pullback.diagonal p) m d
        (sectionDiagonalRestriction sT hTm t htC qUU (pullback.fst p p ≫ sU)
          (by simp [qUU, sU, Category.assoc]))
        Dp ii ((m : ℤ) + d) α) := by
  intro C sU Dp DT wt hproj qUU qUU_w fT
  dsimp only
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  have hproj_s : hproj ≫ sT =
      pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
    simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  have hwt_hproj : (hproj ≫ wt) ≫ (pullback.fst sT sT ≫ sT) =
      pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
    rw [Category.assoc, hwt_s, hproj_s]
  have hqUU_w_s : qUU_w ≫ (pullback.fst sT sT ≫ sT) = pullback.fst p p ≫ sU := by
    simp only [qUU_w, Category.assoc, hwt_s, qUU, sU]
  have hfT_s : fT ≫ (pullback.fst p p ≫ sU) =
      pullback.fst (pullback.diagonal sT) qUU_w ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
    rw [← hqUU_w_s, ← Category.assoc, ← pullback.condition, Category.assoc]
  have htest_eq : (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w =
      hproj ≫ wt := by
    simp only [qUU_w, qUU, hproj, pullback.diagonal_fst_assoc, Category.assoc]
  have : IsProper (pullback.fst (pullback.diagonal sT)
      ((pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
    rw [htest_eq]; infer_instance
  let DT_UU_raw := bivariantRestriction C (gysinSystemOfInvertible C)
    (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) (pullback.fst sT sT ≫ sT)
    (pullback.diagonal sT) rfl qUU_w m (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) DT
  let DT_UU := sectionDiagonalRestriction sT hTm t htC qUU (pullback.fst p p ≫ sU)
    (by simp [qUU, sU, Category.assoc])
  symm
  change zeroDegree ℂ _ _ (DT_UU.cap (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p)
    (((m : ℤ) + d) - d)
    (chowGroupCongr C
      (Category.assoc (pullback.fst (pullback.diagonal p) ii) (pullback.diagonal p)
        (pullback.fst p p ≫ sU)).symm (((m : ℤ) + d) - d)
      (Dp.cap ii ((m : ℤ) + d) α))) = _
  have : IsProper (pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
      (pullback.fst (pullback.diagonal sT) qUU_w ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))) := by
    have h := congrArg (pullback.fst fT
      (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ ·) hfT_s
    rw [← h]; infer_instance
  have h1_eq :
      pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) =
      (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
        (qUU_w ≫ (pullback.fst sT sT ≫ sT)) := by
    rw [Category.assoc, hqUU_w_s]
  have h1 : zeroDegree ℂ
      (pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
        (fT ≫ (pullback.fst p p ≫ sU)))
      (by ring : (((m : ℤ) + d) - d) - m = 0)
      (DT_UU.cap (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p)
        (((m : ℤ) + d) - d)
        (chowGroupCongr C
          (Category.assoc (pullback.fst (pullback.diagonal p) ii) (pullback.diagonal p)
            (pullback.fst p p ≫ sU)).symm (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α))) =
      zeroDegree ℂ
      (pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
        (pullback.fst (pullback.diagonal sT) qUU_w ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))))
      (by ring : (((m : ℤ) + d) - d) - m = 0)
      (DT_UU_raw.cap (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p)
        (((m : ℤ) + d) - d)
        (chowGroupCongr C h1_eq (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α))) := by
    refine zeroDegree_heq (congrArg (pullback.fst fT
      (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ ·) hfT_s) _ _ ?_
    dsimp only [DT_UU, sectionDiagonalRestriction]
    exact bivariantClassCongrBase_cap C (gysinSystemOfInvertible C) fT hfT_s.symm hqUU_w_s
      (hv := pullbackSnd_comp_structureMorphism_eq C _ _ (pullback.diagonal sT) rfl qUU_w)
      (hv' := rfl) m DT_UU_raw
      (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) (((m : ℤ) + d) - d)
      (chowGroupCongr C h1_eq (((m : ℤ) + d) - d) (Dp.cap ii ((m : ℤ) + d) α))
      (chowGroupCongr C
        (Category.assoc (pullback.fst (pullback.diagonal p) ii) (pullback.diagonal p)
          (pullback.fst p p ≫ sU)).symm (((m : ℤ) + d) - d)
        (Dp.cap ii ((m : ℤ) + d) α))
      ((chowGroupCongr_heq C h1_eq (((m : ℤ) + d) - d) (Dp.cap ii ((m : ℤ) + d) α)).trans
        (chowGroupCongr_heq C
          (Category.assoc (pullback.fst (pullback.diagonal p) ii) (pullback.diagonal p)
            (pullback.fst p p ≫ sU)).symm (((m : ℤ) + d) - d)
          (Dp.cap ii ((m : ℤ) + d) α)).symm)
  rw [h1, zeroDegree_bivariantRestriction_cap]
  have htr_g : ∀ (g₁ g₂ : Limits.pullback (pullback.diagonal p) ii ⟶ Limits.pullback sT sT)
      [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
      [IsProper (pullback.fst (pullback.diagonal sT) g₁ ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))]
      [IsProper (pullback.fst (pullback.diagonal sT) g₂ ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))]
      (hg : g₁ = g₂)
      (β₁ : chowGroup C (g₁ ≫ (pullback.fst sT sT ≫ sT)) (((m : ℤ) + d) - d))
      (β₂ : chowGroup C (g₂ ≫ (pullback.fst sT sT ≫ sT)) (((m : ℤ) + d) - d)),
      β₁ ≍ β₂ →
      zeroDegree ℂ (pullback.fst (pullback.diagonal sT) g₁ ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (by ring : (((m : ℤ) + d) - d) - m = 0) (DT.cap g₁ (((m : ℤ) + d) - d) β₁) =
      zeroDegree ℂ (pullback.fst (pullback.diagonal sT) g₂ ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))
        (by ring : (((m : ℤ) + d) - d) - m = 0) (DT.cap g₂ (((m : ℤ) + d) - d) β₂) := by
    rintro _ _ _ _ _ _ rfl _ _ hβ
    obtain rfl := eq_of_heq hβ
    rfl
  refine htr_g ((pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w)
    (hproj ≫ wt) htest_eq _ _ ?_
  have hβ1 := chowGroupCongr_heq C
    (Category.assoc (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) qUU_w
      (pullback.fst sT sT ≫ sT)).symm (((m : ℤ) + d) - d)
    (chowGroupCongr C h1_eq (((m : ℤ) + d) - d) (Dp.cap ii ((m : ℤ) + d) α))
  have hβ2 := chowGroupCongr_heq C h1_eq (((m : ℤ) + d) - d) (Dp.cap ii ((m : ℤ) + d) α)
  have hβ3 := chowGroupCongr_heq C hwt_hproj.symm (((m : ℤ) + d) - d)
    (Dp.cap ii ((m : ℤ) + d) α)
  exact hβ1.trans (hβ2.trans hβ3.symm)

/-- Commuting specialization at a section `t : Spec ℂ ⟶ T` with pushforward along `p : U ⟶ T`
and capping with `Δ_p^!`, for an arbitrary class `α` on a proper test scheme `ii : WW ⟶ U ×_T U`. -/
theorem zeroDegree_iteratedDiagonalCap_commute_general
    {T U WW : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (p : U ⟶ T) [Smooth p] [IsProper p]
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (ii : WW ⟶ Limits.pullback p p) [IsProper ii]
    (α : chowGroup (fieldChowSituation ℂ) (ii ≫ (pullback.fst p p ≫ (p ≫ sT))) ((m : ℤ) + d))
    [LocallyOfFiniteType (sectionDiagonalTest sT t htC)]
    [IsProper (pullback.fst (pullback.diagonal sT) (sectionDiagonalTest sT t htC) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)))]
    [IsProper (pullback.fst (pullback.diagonal p)
      (pullback.fst (pullback.snd (pullback.diagonal sT) ((pullback.fst p p ≫ p) ≫ sectionDiagonalTest sT t htC)) ii ≫
        pullback.snd (pullback.diagonal sT) ((pullback.fst p p ≫ p) ≫ sectionDiagonalTest sT t htC)) ≫
      (pullback.diagonal p ≫ (pullback.fst p p ≫ (p ≫ sT))))] :
    let C := fieldChowSituation ℂ
    let sU := p ≫ sT
    let Dp := diagonalGysinClass C sU p hp
    let DT := diagonalGysinClass C sT sT hTm
    let wt := sectionDiagonalTest sT t htC
    let hproj : Limits.pullback (pullback.diagonal p) ii ⟶ T :=
      pullback.fst (pullback.diagonal p) ii ≫ p
    let qUU : Limits.pullback p p ⟶ T := pullback.fst p p ≫ p
    let qUU_w : Limits.pullback p p ⟶ Limits.pullback sT sT := qUU ≫ wt
    let fT : Limits.pullback (pullback.diagonal sT) qUU_w ⟶ Limits.pullback p p :=
      pullback.snd (pullback.diagonal sT) qUU_w
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    have hproj_s : hproj ≫ sT =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
    let θ : chowGroup C sT m :=
      chowGroupDegreeEquiv C sT (by ring : ((m : ℤ) + d) - d = m)
        (properChowPushforward C
          (pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))
          sT hproj hproj_s (((m : ℤ) + d) - d)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (Dp.cap ii ((m : ℤ) + d) α))
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
      (DT.cap wt m (chowGroupCongr C hwt_s.symm m θ)) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal p) (pullback.fst fT ii ≫ fT) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))
      (by ring : (((m : ℤ) + d) - m) - d = 0)
      (Dp.cap (pullback.fst fT ii ≫ fT) (((m : ℤ) + d) - m)
        (chowGroupCongr C
          (Category.assoc (pullback.fst fT ii) fT (pullback.fst p p ≫ sU)).symm
          (((m : ℤ) + d) - m)
          ((sectionDiagonalRestriction sT hTm t htC qUU (pullback.fst p p ≫ sU)
            (by simp [qUU, sU, Category.assoc])).cap ii ((m : ℤ) + d) α))) := by
  intro C sU Dp DT wt hproj qUU qUU_w fT
  dsimp only
  have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
    simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
      Category.comp_id]
  have hqUU_w_s : qUU_w ≫ (pullback.fst sT sT ≫ sT) = pullback.fst p p ≫ sU := by
    simp only [qUU_w, Category.assoc, hwt_s, qUU, sU]
  have hfT_s : fT ≫ (pullback.fst p p ≫ sU) =
      pullback.fst (pullback.diagonal sT) qUU_w ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
    rw [← hqUU_w_s, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hprop_hproj_wt : IsProper (pullback.fst (pullback.diagonal sT) (hproj ≫ wt) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
    let m' : Limits.pullback (pullback.diagonal sT) (hproj ≫ wt) ⟶
        Limits.pullback (pullback.diagonal sT) wt :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ hproj)
        (by rw [pullback.condition]; simp only [hproj, Category.assoc])
    have sq' : IsPullback (pullback.snd (pullback.diagonal sT) (hproj ≫ wt)) m' hproj
        (pullback.snd (pullback.diagonal sT) wt) :=
      isPullback_bivariantBaseChange (pullback.diagonal sT) wt hproj
    have : IsProper m' := MorphismProperty.of_isPullback sq' (P := @IsProper) inferInstance
    have hm' : m' ≫ (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) =
        pullback.fst (pullback.diagonal sT) (hproj ≫ wt) ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
      simp [m']
    exact hm' ▸ (inferInstance : IsProper (m' ≫ _))
  have htest_eq : (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w =
      hproj ≫ wt := by
    simp only [qUU_w, qUU, hproj, pullback.diagonal_fst_assoc, Category.assoc]
  have : IsProper (pullback.fst (pullback.diagonal sT)
      ((pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w) ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) :=
    htest_eq.symm ▸ hprop_hproj_wt
  have hprop_iter1 : IsProper
      (pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
        (fT ≫ (pullback.fst p p ≫ sU))) := by
    have hcomp_s :
        pullback.fst fT (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫
          (fT ≫ (pullback.fst p p ≫ sU)) =
        (pullbackLeftPullbackSndIso (pullback.diagonal sT) qUU_w
          (pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p)).hom ≫
          (pullback.fst (pullback.diagonal sT)
            ((pullback.fst (pullback.diagonal p) ii ≫ pullback.diagonal p) ≫ qUU_w) ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
      simp [fT, ← Category.assoc, hfT_s]
    rw [hcomp_s]
    infer_instance
  let DT_UU := sectionDiagonalRestriction sT hTm t htC qUU (pullback.fst p p ≫ sU)
    (by simp [qUU, sU, Category.assoc])
  have hcomm : BivariantCommute C (gysinSystemOfInvertible C) (pullback.fst p p ≫ sU)
      (pullback.diagonal p) fT d m Dp DT_UU :=
    diagonalGysinClass_bivariantCommute C sU p hp fT m DT_UU
  have hstep1 := zeroDegree_sectionDiagonal_cap_pushforward sT hTm t htC p hp ii α
  dsimp only at hstep1
  have hstep2 := zeroDegree_sectionDiagonal_cap_bivariantRestriction sT hTm t htC p hp ii α
  dsimp only at hstep2
  exact hstep1.trans (hstep2.trans
    (zeroDegree_bivariantCommute (pullback.fst p p ≫ sU) (pullback.diagonal p) fT
      d m Dp DT_UU hcomm ii ((m : ℤ) + d) (by ring) (by ring) α).symm)

/-- Commuting specialization at a section `t : Spec ℂ ⟶ T` with pushforward along `p : U ⟶ T`
and capping with `Δ_p^!`: for a flat proper family `q : WW ⟶ T` of relative dimension `d` equipped
with a proper `T`-morphism `ii : WW ⟶ U ×_T U` and cartesian fiber `hWW : WW_t ⟶ WW` over `t`,
specializing `p_*(Δ_p^! ∩ q^*[T]_m)` at `t` has the same zero-cycle degree as
`Δ_p^! ∩ [WW_t]_d` tested along `hWW ≫ ii`. -/
theorem zeroDegree_iteratedDiagonalCap_commute
    {T U WW WWt : Scheme.{0}}
    (sT : T ⟶ (fieldChowSituation ℂ).S) [Smooth sT] [IsSeparated sT]
    {m d : ℕ} (hTm : Stacks.AlgebraicGeometry.RelativeDimension sT m)
    (t : (fieldChowSituation ℂ).S ⟶ T) (htC : t ≫ sT = 𝟙 (fieldChowSituation ℂ).S)
    (p : U ⟶ T) [Smooth p] [IsProper p]
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (q : WW ⟶ T) [Flat q] [IsProper q]
    (hq : Stacks.AlgebraicGeometry.RelativeDimension q d)
    (ii : WW ⟶ Limits.pullback p p) [IsProper ii]
    (hii_q : ii ≫ (pullback.fst p p ≫ p) = q)
    (hWW : WWt ⟶ WW) (sWW : WWt ⟶ (fieldChowSituation ℂ).S)
    (hsq_WW : IsPullback hWW sWW q t) :
    let C := fieldChowSituation ℂ
    let sU := p ≫ sT
    let Dp := diagonalGysinClass C sU p hp
    let DT := diagonalGysinClass C sT sT hTm
    let wt := sectionDiagonalTest sT t htC
    let hproj : Limits.pullback (pullback.diagonal p) ii ⟶ T :=
      pullback.fst (pullback.diagonal p) ii ≫ p
    haveI : LocallyOfFiniteType t := by
      have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
    haveI : LocallyOfFiniteType wt := by
      have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
        simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
    haveI : LocallyOfFiniteType hWW :=
      MorphismProperty.of_isPullback hsq_WW.flip (P := @LocallyOfFiniteType) inferInstance
    haveI : IsProper (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
      let et := sectionDiagonalPullback sT t htC
      have : IsIso et := isIso_sectionDiagonalPullback sT t htC
      have hcomp : inv et ≫ 𝟙 C.S =
          pullback.fst (pullback.diagonal sT) wt ≫
            (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
        rw [← cancel_epi et, IsIso.hom_inv_id_assoc]
        symm
        simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
          pullback.diagonal_fst_assoc, htC]
        rfl
      exact hcomp ▸ (inferInstance : IsProper (inv et ≫ 𝟙 C.S))
    haveI : IsProper (pullback.fst (pullback.diagonal p) (hWW ≫ ii) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) := by
      have : IsProper sWW := MorphismProperty.of_isPullback hsq_WW (P := @IsProper) inferInstance
      have hcomp : pullback.snd (pullback.diagonal p) (hWW ≫ ii) ≫ sWW =
          pullback.fst (pullback.diagonal p) (hWW ≫ ii) ≫
            (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
        have h1 : (hWW ≫ ii) ≫ (pullback.fst p p ≫ sU) = sWW := by
          rw [Category.assoc, show ii ≫ (pullback.fst p p ≫ sU) = q ≫ sT by
            simp only [sU, ← Category.assoc, hii_q], ← Category.assoc, hsq_WW.w, Category.assoc,
            htC, Category.comp_id]
        rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc]
      rw [← hcomp]
      infer_instance
    have hwt_s : wt ≫ (pullback.fst sT sT ≫ sT) = sT := by
      simp only [wt, sectionDiagonalTest, pullback.lift_fst_assoc, Category.assoc, htC,
        Category.comp_id]
    have hii_s : ii ≫ (pullback.fst p p ≫ sU) = q ≫ sT := by
      simp only [sU, ← Category.assoc, hii_q]
    have hproj_s : hproj ≫ sT =
        pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      simp only [hproj, sU, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
    let αWW : chowGroup C (ii ≫ (pullback.fst p p ≫ sU)) ((m : ℤ) + d) :=
      chowGroupCongr C hii_s.symm ((m : ℤ) + d)
        (flatPullbackChow C (q ≫ sT) sT q rfl d hq m
          (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
          (fundamentalChowClass C sT m))
    let θ : chowGroup C sT m :=
      chowGroupDegreeEquiv C sT (by ring : ((m : ℤ) + d) - d = m)
        (properChowPushforward C
          (pullback.fst (pullback.diagonal p) ii ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))
          sT hproj hproj_s (((m : ℤ) + d) - d)
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (Dp.cap ii ((m : ℤ) + d) αWW))
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal sT) wt ≫
        (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) (sub_self (m : ℤ))
      (DT.cap wt m (chowGroupCongr C hwt_s.symm m θ)) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal p) (hWW ≫ ii) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) (sub_self (d : ℤ))
      (Dp.cap (hWW ≫ ii) d
        (fundamentalChowClass C ((hWW ≫ ii) ≫ (pullback.fst p p ≫ sU)) d)) := by
  intro C sU Dp DT wt hproj
  dsimp only
  have : LocallyOfFiniteType t := by
    have : LocallyOfFiniteType (t ≫ sT) := by rw [htC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp t sT
  have : LocallyOfFiniteType wt := by
    have : LocallyOfFiniteType (wt ≫ pullback.snd sT sT) := by
      simp only [wt, sectionDiagonalTest, pullback.lift_snd]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp wt (pullback.snd sT sT)
  have : LocallyOfFiniteType hWW :=
    MorphismProperty.of_isPullback hsq_WW.flip (P := @LocallyOfFiniteType) inferInstance
  have : IsProper sWW := MorphismProperty.of_isPullback hsq_WW (P := @IsProper) inferInstance
  have hii_s : ii ≫ (pullback.fst p p ≫ sU) = q ≫ sT := by
    simp only [sU, ← Category.assoc, hii_q]
  let αWW : chowGroup C (ii ≫ (pullback.fst p p ≫ sU)) ((m : ℤ) + d) :=
    chowGroupCongr C hii_s.symm ((m : ℤ) + d)
      (flatPullbackChow C (q ≫ sT) sT q rfl d hq m
        (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (fundamentalChowClass C sT m))
  let qUU : Limits.pullback p p ⟶ T := pullback.fst p p ≫ p
  let qUU_w : Limits.pullback p p ⟶ Limits.pullback sT sT := qUU ≫ wt
  let fT : Limits.pullback (pullback.diagonal sT) qUU_w ⟶ Limits.pullback p p :=
    pullback.snd (pullback.diagonal sT) qUU_w
  have hqWW_wt : ii ≫ qUU_w = q ≫ wt := by
    simp only [qUU_w, qUU, ← Category.assoc, hii_q]
  have hsq_dt_WW : IsPullback (sWW ≫ t) hWW (pullback.diagonal sT) (q ≫ wt) :=
    isPullback_sectionDiagonal_flatFiber sT t htC q hWW sWW hsq_WW
  let eWW_dt : WWt ≅ Limits.pullback (pullback.diagonal sT) (q ≫ wt) := hsq_dt_WW.isoPullback
  let eWW_fT : WWt ≅ Limits.pullback fT ii :=
    eWW_dt ≪≫ pullback.congrHom rfl hqWW_wt.symm ≪≫
      (pullbackLeftPullbackSndIso (pullback.diagonal sT) qUU_w ii).symm
  have heWW_fT_comp : eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT) = hWW ≫ ii := by
    have h1 : eWW_fT.hom ≫ pullback.snd fT ii = hWW := by
      simp [eWW_fT, eWW_dt, fT, wt, pullbackLeftPullbackSndIso_inv_snd_snd]
    rw [pullback.condition, ← Category.assoc, h1]
  have : IsProper (pullback.fst (pullback.diagonal sT) wt ≫
      (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT))) := by
    let et := sectionDiagonalPullback sT t htC
    have : IsIso et := isIso_sectionDiagonalPullback sT t htC
    have hcomp : inv et ≫ 𝟙 C.S =
        pullback.fst (pullback.diagonal sT) wt ≫
          (pullback.diagonal sT ≫ (pullback.fst sT sT ≫ sT)) := by
      rw [← cancel_epi et, IsIso.hom_inv_id_assoc]
      symm
      simp only [et, wt, sectionDiagonalPullback, pullback.lift_fst_assoc,
        pullback.diagonal_fst_assoc, htC]
      rfl
    exact hcomp ▸ (inferInstance : IsProper (inv et ≫ 𝟙 C.S))
  have hprop_eWW : IsProper (pullback.fst (pullback.diagonal p)
      (eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) ≫
      (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) := by
    rw [heWW_fT_comp]
    have hcomp : pullback.snd (pullback.diagonal p) (hWW ≫ ii) ≫ sWW =
        pullback.fst (pullback.diagonal p) (hWW ≫ ii) ≫
          (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      have h1 : (hWW ≫ ii) ≫ (pullback.fst p p ≫ sU) = sWW := by
        rw [Category.assoc, hii_s, ← Category.assoc, hsq_WW.w, Category.assoc, htC, Category.comp_id]
      rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc]
    rw [← hcomp]
    infer_instance
  have : IsProper (pullback.fst (pullback.diagonal p) (hWW ≫ ii) ≫
      (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) :=
    heWW_fT_comp ▸ hprop_eWW
  have : IsProper (pullback.fst (pullback.diagonal p) (pullback.fst fT ii ≫ fT) ≫
      (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) := by
    let ePb : Limits.pullback (pullback.diagonal p) (pullback.fst fT ii ≫ fT) ≅
        Limits.pullback (pullback.diagonal p) (eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) :=
      { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eWW_fT.inv)
          (by
            rw [Category.assoc, eWW_fT.inv_hom_id_assoc]
            exact pullback.condition (f := pullback.diagonal p) (g := pullback.fst fT ii ≫ fT))
        inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eWW_fT.hom)
          (by
            rw [Category.assoc]
            exact pullback.condition (f := pullback.diagonal p)
              (g := eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)))
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply pullback.hom_ext <;> simp }
    have hePb : ePb.hom ≫ (pullback.fst (pullback.diagonal p)
        (eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) =
        pullback.fst (pullback.diagonal p) (pullback.fst fT ii ≫ fT) ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)) := by
      simp [ePb]
    rw [← hePb]
    infer_instance
  have hcomm_gen := zeroDegree_iteratedDiagonalCap_commute_general sT hTm t htC p hp ii αWW
  dsimp only at hcomm_gen
  refine hcomm_gen.trans ?_
  have hDT_WW_fund := bivariantRestriction_sectionDiagonal_cap_flatPullback sT hTm t htC
    qUU (pullback.fst p p ≫ sU) (by simp [qUU, sU, Category.assoc]) q hq ii hii_q hWW sWW
    hsq_WW hsq_dt_WW
  dsimp only at hDT_WW_fund
  have harg_push :
      chowGroupCongr C (Category.assoc (pullback.fst fT ii) fT (pullback.fst p p ≫ sU)).symm
        (((m : ℤ) + d) - m)
        ((sectionDiagonalRestriction sT hTm t htC qUU (pullback.fst p p ≫ sU)
          (by simp [qUU, sU, Category.assoc])).cap ii ((m : ℤ) + d) αWW) ≍
      properChowPushforward C ((eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) ≫ (pullback.fst p p ≫ sU))
        ((pullback.fst fT ii ≫ fT) ≫ (pullback.fst p p ≫ sU)) eWW_fT.hom
        (by simp [Category.assoc]) d
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (fundamentalChowClass C
          ((eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) ≫ (pullback.fst p p ≫ sU)) d) := by
    refine (chowGroupCongr_heq _ _ _ _).trans ((heq_of_eq hDT_WW_fund).trans
      ((chowGroupDegreeEquiv_heq _ _ _ _).trans ?_))
    have hs_eq : sWW = (eWW_fT.hom ≫ (pullback.fst fT ii ≫ fT)) ≫ (pullback.fst p p ≫ sU) := by
      rw [heWW_fT_comp, Category.assoc, hii_s, ← Category.assoc, hsq_WW.w, Category.assoc, htC,
        Category.comp_id]
    have hs_eq2 : pullback.fst fT ii ≫ (fT ≫ (pullback.fst p p ≫ sU)) =
        (pullback.fst fT ii ≫ fT) ≫ (pullback.fst p p ≫ sU) :=
      (Category.assoc _ _ _).symm
    have htr : ∀ (sA sA' : WWt ⟶ C.S) (sB sB' : Limits.pullback fT ii ⟶ C.S)
        [LocallyOfFiniteType sA] [LocallyOfFiniteType sA']
        [LocallyOfFiniteType sB] [LocallyOfFiniteType sB']
        (hsA : sA = sA') (hsB : sB = sB')
        (hf1 : eWW_fT.hom ≫ sB = sA) (hf2 : eWW_fT.hom ≫ sB' = sA'),
        chowPushforwardOfIso C sA sB eWW_fT.hom hf1 d (fundamentalChowClass C sA d) ≍
        properChowPushforward C sA' sB' eWW_fT.hom hf2 d
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
          (fundamentalChowClass C sA' d) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl _ _
      rfl
    exact htr _ _ _ _ hs_eq hs_eq2 _ _
  have hcap_heq := BivariantClass.cap_heq_of_heq_degree Dp (pullback.fst fT ii ≫ fT)
    (by ring : ((m : ℤ) + d) - m = d) harg_push
  refine (zeroDegree_heq rfl (by ring : (((m : ℤ) + d) - m) - d = 0) (sub_self (d : ℤ))
    hcap_heq).trans ?_
  rw [zeroDegree_cap_properPushforward _ _ (pullback.diagonal p) rfl d Dp
    (pullback.fst fT ii ≫ fT) eWW_fT.hom d (sub_self (d : ℤ))]
  have htr_final : ∀ (g₁ g₂ : WWt ⟶ Limits.pullback p p)
      [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
      [IsProper (pullback.fst (pullback.diagonal p) g₁ ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))]
      [IsProper (pullback.fst (pullback.diagonal p) g₂ ≫
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sU)))]
      (hg : g₁ = g₂),
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal p) g₁ ≫
          (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) (sub_self (d : ℤ))
        (Dp.cap g₁ d (fundamentalChowClass C (g₁ ≫ (pullback.fst p p ≫ sU)) d)) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal p) g₂ ≫
          (pullback.diagonal p ≫ (pullback.fst p p ≫ sU))) (sub_self (d : ℤ))
        (Dp.cap g₂ d (fundamentalChowClass C (g₂ ≫ (pullback.fst p p ≫ sU)) d)) := by
    rintro _ _ _ _ _ _ rfl; rfl
  exact htr_final _ _ heWW_fT_comp

end HodgeAtoms
