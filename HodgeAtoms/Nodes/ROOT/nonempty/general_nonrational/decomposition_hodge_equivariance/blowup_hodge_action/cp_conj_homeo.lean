module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

public section

noncomputable section

namespace HodgeAtoms

noncomputable def conjSphere (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  fun v => ⟨WithLp.toLp 2 (fun i => starRingEnd ℂ (v.val i)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (fun i => starRingEnd ℂ (v.val i))‖ = ‖v.val‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp
    rw [hsq]
    exact norm_eq_of_mem_sphere v⟩

theorem conjSphere_smul (n : ℕ) (c : Metric.sphere (0 : ℂ) 1)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    TauCeti.ComplexProjectiveSpace.mk n (conjSphere n (c • x)) =
      TauCeti.ComplexProjectiveSpace.mk n (conjSphere n x) := by
  let c' : Metric.sphere (0 : ℂ) 1 := ⟨starRingEnd ℂ c.val, by
    rw [mem_sphere_zero_iff_norm]
    have hc : ‖starRingEnd ℂ c.val‖ = 1 := by
      have h1 : ‖starRingEnd ℂ c.val‖ = ‖c.val‖ := by
        rw [starRingEnd_apply]
        exact Complex.norm_conj c.val
      exact h1.trans (norm_eq_of_mem_sphere c)
    exact hc⟩
  have h : conjSphere n (c • x) = c' • conjSphere n x := by
    apply Subtype.ext
    ext i
    simp [conjSphere, c', PiLp.smul_apply, map_mul]
  rw [h, TauCeti.ComplexProjectiveSpace.mk_smul]

noncomputable def cpConjHomeo (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n ≃ₜ TauCeti.ComplexProjectiveSpace n := by
  classical
  have hconjSphere_inv : ∀ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      conjSphere n (conjSphere n v) = v := by
    intro v
    apply Subtype.ext
    ext i
    simp [conjSphere]
  have hconjSphere_cont : Continuous (conjSphere n) := by
    apply Continuous.subtype_mk (f := fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 =>
      WithLp.toLp 2 (fun i => starRingEnd ℂ (v.val i)))
    · have hstar : Continuous (starRingEnd ℂ) := by
        simpa [starRingEnd_apply] using Complex.continuous_conj
      have hvec : Continuous (fun v : EuclideanSpace ℂ (Fin (n + 1)) =>
          WithLp.toLp 2 (fun i => starRingEnd ℂ (v i))) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp ?_
        refine continuous_pi fun i => ?_
        exact hstar.comp (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℂ) i)
      exact hvec.comp continuous_subtypeVal
  let conjCPFun : TauCeti.ComplexProjectiveSpace n → TauCeti.ComplexProjectiveSpace n :=
    TauCeti.ComplexProjectiveSpace.lift n (fun v =>
      TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v)) (conjSphere_smul n)
  have hconjCPFun_mk : ∀ v,
      conjCPFun (TauCeti.ComplexProjectiveSpace.mk n v) =
        TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v) := fun v =>
    TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v
  have hconjCPFun_inv : ∀ p, conjCPFun (conjCPFun p) = p := by
    intro p
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h v =>
      rw [hconjCPFun_mk, hconjCPFun_mk, hconjSphere_inv]
  have hconjCPFun_cont : Continuous conjCPFun := by
    refine (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 ?_
    have hcomp : conjCPFun ∘ TauCeti.ComplexProjectiveSpace.mk n =
        fun v => TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v) := by
      funext v
      exact hconjCPFun_mk v
    rw [hcomp]
    exact (TauCeti.ComplexProjectiveSpace.continuous_mk n).comp hconjSphere_cont
  exact
    { toFun := conjCPFun
      invFun := conjCPFun
      left_inv := hconjCPFun_inv
      right_inv := hconjCPFun_inv
      continuous_toFun := hconjCPFun_cont
      continuous_invFun := hconjCPFun_cont }

theorem cpConjHomeo_mk (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    cpConjHomeo n (TauCeti.ComplexProjectiveSpace.mk n v) =
      TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v) := by
  unfold cpConjHomeo
  dsimp only
  change TauCeti.ComplexProjectiveSpace.lift n
      (fun v => TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v))
      (conjSphere_smul n) (TauCeti.ComplexProjectiveSpace.mk n v) =
    TauCeti.ComplexProjectiveSpace.mk n (conjSphere n v)
  exact TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v

theorem cpConjHomeo_ratio (n : ℕ) (k j : Fin (n + 1))
    (p : TauCeti.ComplexProjectiveSpace n) :
    TauCeti.ComplexProjectiveSpace.ratio k j (cpConjHomeo n p) =
      starRingEnd ℂ (TauCeti.ComplexProjectiveSpace.ratio k j p) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [cpConjHomeo_mk, TauCeti.ComplexProjectiveSpace.ratio_mk,
      TauCeti.ComplexProjectiveSpace.ratio_mk]
    change starRingEnd ℂ (v.val j) / starRingEnd ℂ (v.val k) =
      starRingEnd ℂ (v.val j / v.val k)
    exact (map_div₀ (starRingEnd ℂ) (v.val j) (v.val k)).symm

theorem cpConjHomeo_mem_affineOpen (n : ℕ) (k : Fin (n + 1))
    (p : TauCeti.ComplexProjectiveSpace n) :
    cpConjHomeo n p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k ↔
      p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k := by
  rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
    TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff, cpConjHomeo_ratio n k k p]
  constructor
  · intro h hr
    apply h
    rw [hr, map_zero]
  · intro h hz
    apply h
    have := congrArg (starRingEnd ℂ) hz
    simpa [starRingEnd_self_apply] using this


end HodgeAtoms
