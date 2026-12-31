module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_value
import HodgeAtoms.Nodes.def.iritani.borel_finrank_le.stage_y
import HodgeAtoms.Nodes.def.iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
public import TauCeti.Topology.Category.TopCat.Trivialization

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- The ratio vector of a projective point from chart `k`: coordinates `ratio k t p`. -/
def borelStageRatioVec (s : ℕ) (k : Fin (s + 1)) (p : TauCeti.ComplexProjectiveSpace s) :
    Fin (s + 1) → ℂ :=
  fun t => TauCeti.ComplexProjectiveSpace.ratio k t p

theorem borelStageRatioVec_ne_zero_of_mem {s : ℕ} {k : Fin (s + 1)}
    {p : TauCeti.ComplexProjectiveSpace s}
    (hp : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
    borelStageRatioVec s k p ≠ 0 := by
  intro hzero
  have hk := congrFun hzero k
  simp only [borelStageRatioVec, Pi.zero_apply] at hk
  rw [TauCeti.ComplexProjectiveSpace.ratio_self_eq_one k hp] at hk
  exact one_ne_zero hk

/-- The ratio vector as a nonzero vector, with a junk value outside its chart. -/
noncomputable def borelStageRatioUnit (s : ℕ) (k : Fin (s + 1))
    (p : TauCeti.ComplexProjectiveSpace s) :
    Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
  if h : borelStageRatioVec s k p ≠ 0 then ⟨borelStageRatioVec s k p, h⟩
  else ⟨Pi.single 0 1, by intro h; have h0 := congrFun h 0; simp at h0⟩

theorem borelStageRatioUnit_val_of_mem {s : ℕ} {k : Fin (s + 1)}
    {p : TauCeti.ComplexProjectiveSpace s}
    (hp : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
    (borelStageRatioUnit s k p).val = borelStageRatioVec s k p := by
  rw [borelStageRatioUnit, dite_eq_left (borelStageRatioVec_ne_zero_of_mem hp)]

theorem borelStageRatioUnit_apply_k_of_mem {s : ℕ} {k : Fin (s + 1)}
    {p : TauCeti.ComplexProjectiveSpace s}
    (hp : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) :
    (borelStageRatioUnit s k p).val k = 1 := by
  rw [borelStageRatioUnit_val_of_mem hp]
  exact TauCeti.ComplexProjectiveSpace.ratio_self_eq_one k hp

/-- The projective projection of a balanced product with the ratio vector is the point. -/
theorem borelStageTrivialization_mk_proj {Z : Type} [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (k : Fin (s + 1))
    {p : TauCeti.ComplexProjectiveSpace s}
    (hp : p ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) (z : Z) :
    finiteModelProjectiveProjection Z s
        (TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k p) z) = p := by
  obtain ⟨u, hu⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s p
  have hku : (WithLp.ofLp u.val) k ≠ 0 := by
    intro hk0
    have h1 : TauCeti.ComplexProjectiveSpace.ratio k k p = 1 :=
      TauCeti.ComplexProjectiveSpace.ratio_self_eq_one k hp
    rw [← hu, TauCeti.ComplexProjectiveSpace.ratio_mk] at h1
    simp [hk0] at h1
  have hunit : borelStageRatioUnit s k p =
      (borelUnit ((WithLp.ofLp u.val) k))⁻¹ • vecOfSphere u := by
    apply Subtype.ext
    funext t
    rw [borelStageRatioUnit_val_of_mem hp]
    have hvec : (vecOfSphere u).val = WithLp.ofLp u.val := by
      have h := congrArg WithLp.ofLp (euclidOfVec_vecOfSphere u)
      simp only [euclidOfVec_apply, WithLp.ofLp_toLp] at h
      exact h
    simp only [borelStageRatioVec, ← hu, TauCeti.ComplexProjectiveSpace.ratio_mk,
      Units.smul_def, Pi.smul_apply, smul_eq_mul, hvec]
    have hinv : ((borelUnit ((WithLp.ofLp u.val) k))⁻¹).val =
        ((WithLp.ofLp u.val) k)⁻¹ := by
      rw [borelUnit, dite_eq_left hku]
      rfl
    have hsmul : (((borelUnit ((WithLp.ofLp u.val) k))⁻¹ • vecOfSphere u).val) t =
        ((borelUnit ((WithLp.ofLp u.val) k))⁻¹).val * (vecOfSphere u).val t := rfl
    simp only [hinv, div_eq_inv_mul, mul_comm, hsmul, hvec]
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  rw [finiteModelProjectiveProjection_mk_eq s (borelStageRatioUnit s k p) z PUnit.unit,
    finiteModelProjectiveProjection_mk_normVec, hunit, mk_normVec_smul,
    normVec_vecOfSphere, hu]

/-- The trivialization of the finite Borel stage over the `k`-th affine chart of
projective space, using the stage `Y`-coordinate. -/
noncomputable def borelStageTrivialization (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (k : Fin (s + 1)) :
    Bundle.Trivialization (TopCat.of Z)
      ⇑(finiteModelProjectiveProjection Z s) where
  toFun b := (finiteModelProjectiveProjection Z s b, borelStageYAt Z s k b)
  invFun q :=
    TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k q.1) q.2
  source := {b | finiteModelProjectiveProjection Z s b ∈
    TauCeti.ComplexProjectiveSpace.affineOpen k}
  target := TauCeti.ComplexProjectiveSpace.affineOpen k ×ˢ Set.univ
  map_source' := fun b hb => ⟨hb, trivial⟩
  map_target' := by
    intro q hq
    show finiteModelProjectiveProjection Z s
        (TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k q.1) q.2 :
          borelApproximation Z s) ∈
      TauCeti.ComplexProjectiveSpace.affineOpen k
    rw [borelStageTrivialization_mk_proj s k hq.1]
    exact hq.1
  left_inv' := by
    intro b
    induction b using Quotient.inductionOn with
    | h p =>
    obtain ⟨v, y⟩ := p
    intro hb
    have hp : finiteModelProjectiveProjection Z s (TauCeti.BalancedProduct.mk ℂˣ v y) ∈
        TauCeti.ComplexProjectiveSpace.affineOpen k := hb
    have hvk : v.val k ≠ 0 := by
      intro hk0
      have h1 : TauCeti.ComplexProjectiveSpace.ratio k k
          (finiteModelProjectiveProjection Z s (TauCeti.BalancedProduct.mk ℂˣ v y)) = 1 :=
        TauCeti.ComplexProjectiveSpace.ratio_self_eq_one k hp
      rw [ratio_finiteModelProjectiveProjection_mk] at h1
      simp [hk0] at h1
    have hratio : borelStageRatioUnit s k
        (finiteModelProjectiveProjection Z s (TauCeti.BalancedProduct.mk ℂˣ v y)) =
        (borelUnit (v.val k))⁻¹ • v := by
      apply Subtype.ext
      funext t
      rw [borelStageRatioUnit_val_of_mem hp]
      simp only [borelStageRatioVec, ratio_finiteModelProjectiveProjection_mk,
        Units.smul_def, smul_eq_mul, Pi.smul_apply]
      have hinv : ((borelUnit (v.val k))⁻¹).val = (v.val k)⁻¹ := by
        rw [borelUnit, dite_eq_left hvk]
        rfl
      have hsmul : (((borelUnit (v.val k))⁻¹ • v).val) t =
          ((borelUnit (v.val k))⁻¹).val * v.val t := rfl
      simp only [hinv, div_eq_inv_mul, mul_comm, hsmul]
    show TauCeti.BalancedProduct.mk ℂˣ
        (borelStageRatioUnit s k
          (finiteModelProjectiveProjection Z s (TauCeti.BalancedProduct.mk ℂˣ v y)))
        (borelStageYAt Z s k (TauCeti.BalancedProduct.mk ℂˣ v y)) =
      TauCeti.BalancedProduct.mk ℂˣ v y
    rw [borelStageYAt_mk Z s k v y hvk, hratio,
      TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul]
  right_inv' := by
    intro q hq
    apply Prod.ext
    · show finiteModelProjectiveProjection Z s
          (TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k q.1) q.2) = q.1
      exact borelStageTrivialization_mk_proj s k hq.1 q.2
    · show borelStageYAt Z s k
          (TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k q.1) q.2) = q.2
      have hk1 : (borelStageRatioUnit s k q.1).val k ≠ 0 := by
        rw [borelStageRatioUnit_apply_k_of_mem hq.1]
        exact one_ne_zero
      rw [borelStageYAt_mk Z s k _ q.2 hk1, borelStageRatioUnit_apply_k_of_mem hq.1]
      simp [borelUnit]
  open_source :=
    (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).preimage
      (finiteModelProjectiveProjection Z s).continuous
  open_target := (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).prod isOpen_univ
  continuousOn_toFun :=
    ContinuousOn.prodMk (finiteModelProjectiveProjection Z s).continuous.continuousOn
      (continuousOn_borelStageYAt Z s k)
  continuousOn_invFun := by
    have hcont : ContinuousOn (borelStageRatioUnit s k)
        (TauCeti.ComplexProjectiveSpace.affineOpen k) := by
      rw [continuousOn_iff_continuous_restrict]
      have h1 : Continuous (fun p : TauCeti.ComplexProjectiveSpace.affineOpen k =>
          borelStageRatioVec s k p.val) := by
        rw [continuous_pi_iff]
        intro t
        exact continuousOn_iff_continuous_restrict.mp
          (TauCeti.ComplexProjectiveSpace.continuousOn_ratio k t)
      have h2 : Continuous (fun p : TauCeti.ComplexProjectiveSpace.affineOpen k =>
          (⟨borelStageRatioVec s k p.val,
            by exact borelStageRatioVec_ne_zero_of_mem p.property⟩ :
            Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) :=
        h1.subtype_mk _
      apply Continuous.congr h2
      intro p
      apply Subtype.ext
      exact (borelStageRatioUnit_val_of_mem p.property).symm
    have hmaps : ContinuousOn (fun q : TauCeti.ComplexProjectiveSpace s × Z =>
        (borelStageRatioUnit s k q.1, q.2))
        (TauCeti.ComplexProjectiveSpace.affineOpen k ×ˢ Set.univ) :=
      ContinuousOn.prodMk (hcont.comp continuous_fst.continuousOn
        (fun q hq => hq.1)) continuousOn_snd
    exact isOpenQuotientMap_balancedProductMk.continuous.comp_continuousOn hmaps
  baseSet := TauCeti.ComplexProjectiveSpace.affineOpen k
  open_baseSet := TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun b _ => rfl

theorem borelStageTrivialization_fiberInclusion_apply {Z : Type} [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (k : Fin (s + 1))
    {x : TauCeti.ComplexProjectiveSpace s}
    (hx : x ∈ (borelStageTrivialization Z s k).baseSet) (z : Z) :
    (Bundle.Trivialization.fiberInclusion
        (p := TopCat.ofHom (finiteModelProjectiveProjection Z s))
        (borelStageTrivialization Z s k) hx) z =
      (TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k x) z :
        borelApproximation Z s) := by
  rw [Bundle.Trivialization.fiberInclusion_apply]
  rfl

end HodgeAtoms
