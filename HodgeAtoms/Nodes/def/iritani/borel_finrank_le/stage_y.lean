module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public noncomputable section

open CategoryTheory

namespace HodgeAtoms


attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The `Y`-coordinate of a finite Borel model point `[v, y]` after scaling the
representative so that its `k`-th coordinate is `1`, defined for every class by a
chosen representative (the value is the stated one whenever `v k ≠ 0`). -/
noncomputable def borelStageYAt (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s : ℕ) (k : Fin (s + 1)) (b : borelApproximation Y s) : Y :=
  (borelUnit ((Classical.choose (Quotient.exists_rep
    (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y
      from b))).1.1 k))⁻¹ •
    (Classical.choose (Quotient.exists_rep
      (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y
        from b))).2

/-- The projective ratio at the class of a representative is the ratio of the
representative's coordinates. -/
theorem ratio_finiteModelProjectiveProjection_mk (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ)
    (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (y : Y) (k i : Fin (s + 1)) :
    TauCeti.ComplexProjectiveSpace.ratio k i
      (finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v y)) =
      v.val i / v.val k := by
  have hmk : finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v y) =
      TauCeti.ComplexProjectiveSpace.mk s
        (TauCeti.normalizeToSphere
          (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
            WithLp.toLp 2 p.1.val)
          ((PiLp.continuous_toLp 2 (fun _ : Fin (s + 1) => ℂ)).comp
            (continuous_subtypeVal.comp continuous_fst))
          (fun p h => p.1.property (congrArg WithLp.ofLp h)) (v, y)) := rfl
  rw [hmk, TauCeti.ComplexProjectiveSpace.ratio_mk]
  have hc : ((‖WithLp.toLp 2 v.val‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero
      (norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero (p := 2)).not.mpr v.property))
  simp only [TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize, PiLp.smul_apply]
  exact mul_div_mul_left _ _ hc

/-- On a class whose representative has nonzero `k`-th coordinate, the chosen
stage `Y`-coordinate is scaling that representative's `Y`-coordinate by the
inverse of its `k`-th coordinate. -/
theorem borelStageYAt_mk (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    (s : ℕ) (k : Fin (s + 1)) (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (y : Y)
    (hv : v.val k ≠ 0) :
    borelStageYAt Y s k (TauCeti.BalancedProduct.mk ℂˣ v y) =
      (borelUnit (v.val k))⁻¹ • y := by
  unfold borelStageYAt
  set r := Classical.choose (Quotient.exists_rep
    (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y
      from (TauCeti.BalancedProduct.mk ℂˣ v y))) with hr
  have hrmk : TauCeti.BalancedProduct.mk ℂˣ r.1 r.2 =
      TauCeti.BalancedProduct.mk ℂˣ v y :=
    Classical.choose_spec (Quotient.exists_rep
      (show TauCeti.BalancedProduct ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) Y
        from (TauCeti.BalancedProduct.mk ℂˣ v y)))
  obtain ⟨t, htv, hty⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hrmk
  have hval : r.1.val k = (t : ℂ) * v.val k := by
    have h := congrFun (congrArg Subtype.val htv) k
    simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using h.symm
  have htk : r.1.val k ≠ 0 := by
    rw [hval]
    exact mul_ne_zero t.ne_zero hv
  have hunit : borelUnit (r.1.val k) = t * borelUnit (v.val k) := by
    apply Units.ext
    rw [borelUnit_val htk, hval, Units.val_mul, borelUnit_val hv]
  rw [hunit, ← hty, mul_inv_rev, mul_smul, inv_smul_smul]

/-- The chosen stage `Y`-coordinate is continuous on the locus where the
projective class lies in the `k`-th affine chart. -/
theorem continuousOn_borelStageYAt (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (k : Fin (s + 1)) :
    ContinuousOn (borelStageYAt Y s k)
      {b : borelApproximation Y s |
        finiteModelProjectiveProjection Y s b ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k} := by
  have haff : ∀ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (y : Y),
      finiteModelProjectiveProjection Y s (TauCeti.BalancedProduct.mk ℂˣ v y) ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k ↔ v.val k ≠ 0 := by
    intro v y
    rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
      ratio_finiteModelProjectiveProjection_mk Y s v y k k]
    by_cases hk : v.val k = 0 <;> simp [hk]
  have hq : IsOpenQuotientMap (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)) :=
    isOpenQuotientMap_balancedProductMk
  set U : Set (borelApproximation Y s) := {b : borelApproximation Y s |
    finiteModelProjectiveProjection Y s b ∈
      TauCeti.ComplexProjectiveSpace.affineOpen k} with hUdef
  let Qc : C((fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)) ⁻¹' U, U) :=
    ⟨U.restrictPreimage (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)),
      hq.continuous.restrictPreimage⟩
  have hQ : IsOpenQuotientMap Qc := by
    refine ⟨?_, Qc.continuous, hq.isOpenMap.restrictPreimage U⟩
    intro x
    obtain ⟨p, hp⟩ := hq.surjective x.1
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    change (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s) ∈ U
    change (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s) = x.1 at hp
    rw [hp]
    exact x.2
  have hne : ∀ p : (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)) ⁻¹' U,
      p.1.1.val k ≠ 0 := by
    intro p
    exact (haff p.1.1 p.1.2).mp p.2
  have hrep : Continuous (fun p : (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
      (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)) ⁻¹' U =>
      (borelUnit (p.1.1.val k))⁻¹ • p.1.2) := by
    refine Continuous.smul ?_ (continuous_snd.comp continuous_subtypeVal)
    refine Continuous.inv (continuousOn_borelUnit.comp_continuous ?_ ?_)
    · exact (continuous_apply k).comp (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_subtypeVal))
    · intro p
      exact hne p
  rw [continuousOn_iff_continuous_domRestrict]
  refine hQ.isQuotientMap.continuous_iff.mpr ?_
  have hcomp : (U.domRestrict (borelStageYAt Y s k)) ∘ Qc =
      (fun p : (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y =>
        (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y s)) ⁻¹' U =>
        (borelUnit (p.1.1.val k))⁻¹ • p.1.2) := by
    funext ⟨p, hp⟩
    exact borelStageYAt_mk Y s k p.1 p.2 (hne ⟨p, hp⟩)
  rw [hcomp]
  exact hrep

end HodgeAtoms
