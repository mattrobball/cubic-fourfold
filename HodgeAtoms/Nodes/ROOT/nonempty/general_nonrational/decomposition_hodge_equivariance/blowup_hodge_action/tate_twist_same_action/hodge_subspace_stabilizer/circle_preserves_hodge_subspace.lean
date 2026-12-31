module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api

@[expose] public section

noncomputable section

open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction
open scoped DirectSum TensorProduct

namespace HodgeAtoms.Offline

/-- The inclusion of a subspace over a division ring has a linear retraction. -/
theorem existsSubtypeRetraction {K : Type*} [DivisionRing K]
    {H : Type u} [AddCommGroup H] [Module K H] (W : Submodule K H) :
    ∃ g : H →ₗ[K] ↥W, g.comp W.subtype = LinearMap.id := by
  obtain ⟨g, hg⟩ := LinearMap.exists_comp_comp_eq_self W.subtype
  refine ⟨g, LinearMap.ext fun w => ?_⟩
  have h := LinearMap.congr_fun hg w
  change W.subtype (g (W.subtype w)) = W.subtype w at h
  exact Subtype.ext (by simpa using h)

/-- Canonical lattice conjugation commutes with the complexified inclusion of a rational
subspace. -/
theorem sigmaBaseChangeCommutes {H : Type u} [AddCommGroup H] [Module ℚ H]
    (W : Submodule ℚ H) (s : ℂ ⊗[ℚ] ↥W) :
    (TauCeti.Hodge.latticeConjugation (TauCeti.isBaseChange_ratTensorMap ℂ H)).toEquiv
        (W.subtype.baseChange ℂ s) =
      W.subtype.baseChange ℂ
        ((TauCeti.Hodge.latticeConjugation (TauCeti.isBaseChange_ratTensorMap ℂ ↥W)).toEquiv s) := by
  simp only [TauCeti.Hodge.latticeConjugation_toEquiv_apply]
  induction s using TensorProduct.inductionOn with
  | tmul z w =>
      rw [LinearMap.baseChange_tmul, TauCeti.Hodge.latticeConj_ratTensorMap_tmul,
        TauCeti.Hodge.latticeConj_ratTensorMap_tmul, ← LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical inclusions of the real forms commute with scalar extension of a rational
linear map. -/
theorem realFormBaseChangeCommutes {V H : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup H] [Module ℚ H]
    (f : V →ₗ[ℚ] H) (t : ℝ ⊗[ℚ] V) :
    (rationalRealFormEquiv H (f.baseChange ℝ t) : ℂ ⊗[ℚ] H) =
      f.baseChange ℂ (rationalRealFormEquiv V t : ℂ ⊗[ℚ] V) := by
  induction t using TensorProduct.inductionOn with
  | tmul r v =>
      rw [LinearMap.baseChange_tmul, rationalRealFormEquiv_tmul, rationalRealFormEquiv_tmul,
        LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, Submodule.coe_add]

/-- Descent from the complexification to the realification: a real point of the complexification
of `W` lies in the realification of `W`. -/
theorem baseChangeRealDescent {H : Type u} [AddCommGroup H] [Module ℚ H]
    (W : Submodule ℚ H) (x : ℝ ⊗[ℚ] H)
    (hx : ((rationalRealFormEquiv H x) : ℂ ⊗[ℚ] H) ∈ W.baseChange ℂ) :
    x ∈ W.baseChange ℝ := by
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hx' : ((rationalRealFormEquiv H x : ℂ ⊗[ℚ] H)) ∈
      LinearMap.range (W.subtype.baseChange ℂ) := hx
  obtain ⟨wbar, hwbar⟩ := hx'
  have hwreal : (latticeConjugation (isBaseChange_ratTensorMap ℂ ↥W)).toEquiv wbar = wbar := by
    have h1 : (latticeConjugation (isBaseChange_ratTensorMap ℂ H)).toEquiv
        (W.subtype.baseChange ℂ wbar) =
        W.subtype.baseChange ℂ
          ((latticeConjugation (isBaseChange_ratTensorMap ℂ ↥W)).toEquiv wbar) := by
      rw [latticeConjugation_toEquiv_apply, latticeConjugation_toEquiv_apply,
        ← integralMapToComplex_ratTensorMap]
      exact (integralMapToComplex_commutes_conj (isBaseChange_ratTensorMap ℂ ↥W)
        (isBaseChange_ratTensorMap ℂ H) (W.subtype.restrictScalars ℤ) wbar).symm
    have h2 : (latticeConjugation (isBaseChange_ratTensorMap ℂ H)).toEquiv
        (W.subtype.baseChange ℂ wbar) =
        ((rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) : ℂ ⊗[ℚ] H) := by
      rw [hwbar]
      exact TauCeti.mem_realPoints.mp (rationalRealFormEquiv H x).2
    have h3 : W.subtype.baseChange ℂ
          ((latticeConjugation (isBaseChange_ratTensorMap ℂ ↥W)).toEquiv wbar) =
        W.subtype.baseChange ℂ wbar :=
      h1.symm.trans (h2.trans hwbar.symm)
    calc (latticeConjugation (isBaseChange_ratTensorMap ℂ ↥W)).toEquiv wbar
        = (g.baseChange ℂ) (W.subtype.baseChange ℂ
            ((latticeConjugation (isBaseChange_ratTensorMap ℂ ↥W)).toEquiv wbar)) :=
          (LinearMap.baseChange_leftInverse (A := ℂ) (f := g) (g := W.subtype) hg _).symm
      _ = (g.baseChange ℂ) (W.subtype.baseChange ℂ wbar) := congrArg _ h3
      _ = wbar := LinearMap.baseChange_leftInverse (A := ℂ) (f := g) (g := W.subtype) hg wbar
  set u : ℝ ⊗[ℚ] ↥W :=
    (rationalRealFormEquiv ↥W).symm ⟨wbar, TauCeti.mem_realPoints.mpr hwreal⟩ with hu_def
  have hu : ((rationalRealFormEquiv ↥W u : ℂ ⊗[ℚ] ↥W) : ℂ ⊗[ℚ] ↥W) = wbar := by
    have h := (rationalRealFormEquiv ↥W).apply_symm_apply ⟨wbar,
      TauCeti.mem_realPoints.mpr hwreal⟩
    exact congrArg Subtype.val h
  have hxeq : W.subtype.baseChange ℝ u = x := by
    have h1 : ((rationalRealFormEquiv H (W.subtype.baseChange ℝ u) : ℂ ⊗[ℚ] H)) =
        ((rationalRealFormEquiv H x : ℂ ⊗[ℚ] H)) := by
      rw [realFormBaseChangeCommutes W.subtype u, hu, hwbar]
    have h2 : rationalRealFormEquiv H (W.subtype.baseChange ℝ u) = rationalRealFormEquiv H x :=
          Subtype.ext h1
    exact (rationalRealFormEquiv H).injective h2
  exact ⟨u, hxeq⟩

/-- The complex weight action preserves the complexification of a Hodge subspace, piece by piece. -/
theorem weightActionPreservesHodgeSubspace {H : Type u} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (W : Submodule ℚ H) (D : RationalHodgeStructure H) (z : Circle)
    (hsup : iSup (fun pq : ℤ × ℤ => W.baseChange ℂ ⊓ D.piece pq) = W.baseChange ℂ) :
    (W.baseChange ℂ).map (D.complexWeightAction z).toLinearMap = W.baseChange ℂ := by
  have hmem : ∀ (w : Circle) {x : ℂ ⊗[ℚ] H}, x ∈ W.baseChange ℂ →
      D.complexWeightAction w x ∈ W.baseChange ℂ := by
    intro w x hx
    have hxsup : x ∈ ⨆ pq : ℤ × ℤ, W.baseChange ℂ ⊓ D.piece pq := hsup.symm ▸ hx
    refine Submodule.iSup_induction (fun pq : ℤ × ℤ => W.baseChange ℂ ⊓ D.piece pq)
      (motive := fun y => D.complexWeightAction w y ∈ W.baseChange ℂ)
      hxsup (fun pq y hy => ?_) (by simp)
      (fun y₁ y₂ hy₁ hy₂ => by
        rw [map_add]
        exact Submodule.add_mem _ hy₁ hy₂)
    have h1 : y ∈ D.piece pq := (Submodule.mem_inf.mp hy).2
    rw [D.complexWeightAction_apply_of_mem w h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_inf.mp hy).1
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hmem z hx
  · intro y hy
    refine ⟨D.complexWeightAction z⁻¹ y, hmem z⁻¹ hy, ?_⟩
    have h := congrFun (congrArg DFunLike.coe (map_mul (D.complexWeightAction) z z⁻¹)) y
    simp

/-- The circle action preserves the realification of a Hodge subspace. -/
theorem circlePreservesHodgeSubspaceReal {H : Type u} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (W : Submodule ℚ H) (D : RationalHodgeStructure H) (z : Circle)
    (hsup : iSup (fun pq : ℤ × ℤ => W.baseChange ℂ ⊓ D.piece pq) = W.baseChange ℂ) :
    (W.baseChange ℝ).map (circle_action D z).toLinearMap = W.baseChange ℝ := by
  have hpres : ∀ (w : Circle) {v : ℝ ⊗[ℚ] H}, v ∈ W.baseChange ℝ →
      (circle_action D w) v ∈ W.baseChange ℝ := by
    intro w v hv
    have hex : ∃ t, W.subtype.baseChange ℝ t = v := LinearMap.mem_range.mp hv
    obtain ⟨t, ht⟩ := hex
    have hix : ((rationalRealFormEquiv H v : ℂ ⊗[ℚ] H)) ∈ W.baseChange ℂ := by
      rw [← ht, realFormBaseChangeCommutes W.subtype t]
      exact ⟨(rationalRealFormEquiv ↥W t : ℂ ⊗[ℚ] ↥W), rfl⟩
    have hwc : ((rationalRealFormEquiv H ((circle_action D w) v) : ℂ ⊗[ℚ] H)) ∈
        W.baseChange ℂ := by
      rw [circle_action_apply]
      have hmap := weightActionPreservesHodgeSubspace W D w hsup
      rw [← hmap]
      exact Submodule.mem_map_of_mem hix
    exact baseChangeRealDescent W ((circle_action D w) v) hwc
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hpres z hx
  · intro y hy
    refine ⟨(circle_action D) z⁻¹ y, hpres z⁻¹ hy, ?_⟩
    have h := congrFun (congrArg DFunLike.coe
      (map_mul (circle_action D) z z⁻¹)) y
    simp

end HodgeAtoms.Offline

end
