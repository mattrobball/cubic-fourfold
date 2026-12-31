module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_operator
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import SymplecticGeometry.Analysis.Normed.Module.Alternating.Uncurry.Fin


@[expose] public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Euler identity.** If a finite family `c` of vectors satisfies `∑ᵢ ⟪cᵢ, w⟫ cᵢ = w` (for instance
an orthonormal basis), then `∑ᵢ ⟪cᵢ, ·⟫ ∧ ι_{cᵢ} β = (q + 1) β` for every `(q + 1)`-form `β`. -/
theorem sum_alternatizeUncurryFin_innerSL_smulRight_curryLeft {ι : Type*} [Fintype ι]
    (c : ι → V) (hc : ∀ w, ∑ i, ⟪c i, w⟫ • c i = w) {q : ℕ} (β : V [⋀^Fin (q + 1)]→L[ℝ] F) :
    ∑ i, alternatizeUncurryFin ((innerSL ℝ (c i)).smulRight (β.curryLeft (c i))) =
      (q + 1 : ℝ) • β := by
  have hsum : ∑ i, (innerSL ℝ (c i)).smulRight (β.curryLeft (c i)) = β.curryLeft := by
    ext w u
    conv_rhs => rw [← hc w]
    simp [_root_.map_sum, map_smul]
  calc ∑ i, alternatizeUncurryFin ((innerSL ℝ (c i)).smulRight (β.curryLeft (c i)))
      = alternatizeUncurryFinCLM ℝ V F
          (∑ i, (innerSL ℝ (c i)).smulRight (β.curryLeft (c i))) := by
        rw [_root_.map_sum]; rfl
    _ = (q + 1 : ℝ) • β := by
        rw [hsum, alternatizeUncurryFinCLM_apply, alternatizeUncurryFin_curryLeft,
          ← Nat.cast_smul_eq_nsmul ℝ]
        push_cast
        rfl

variable [FiniteDimensional ℝ V]

/-- Contracting `L α = ω ∧ α` for a `0`-form: `ι_x (ω ∧ α) = ⟪J x, ·⟫ ∧ α`. -/
theorem curryLeft_kahlerLefschetzOperator_zero (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) (α : V [⋀^Fin 0]→L[ℝ] F) (x : V) :
    (kahlerLefschetzOperator J 0 α).curryLeft x =
      alternatizeUncurryFin ((innerSL ℝ (J x)).smulRight α) := by
  have hcast : ∀ (a b : ℕ) (h : a = b) (f : V [⋀^Fin a]→L[ℝ] F) (v : Fin b → V),
      LinearEquiv.cast (R := ℝ) (M := fun q => V [⋀^Fin q]→L[ℝ] F) h f v = f (v ∘ Fin.cast h) := by
    intro a b h; subst h; intro f v; rfl
  ext w
  rw [curryLeft_apply_apply]
  simp only [kahlerLefschetzOperator, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply]
  rw [hcast, pairedWedge_apply_zero_right, alternatizeUncurryFin_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.lsmul_apply, alternatingFormEquiv_apply, innerSL_apply_apply]
  have hv : (Matrix.vecCons x w ∘ Fin.cast (Nat.add_comm 2 0)) = ![x, w 0] := by
    funext j; fin_cases j <;> rfl
  rw [hv, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ]
  congr 1
  exact congrArg α (Subsingleton.elim _ _)

/-- Contracting `L α = ω ∧ α` for a form of positive degree:
`ι_x (ω ∧ α) = ⟪J x, ·⟫ ∧ α + ω ∧ ι_x α`. -/
theorem curryLeft_kahlerLefschetzOperator_succ (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {l : ℕ} (α : V [⋀^Fin (l + 1)]→L[ℝ] F) (x : V) :
    (kahlerLefschetzOperator J (l + 1) α).curryLeft x =
      alternatizeUncurryFin ((innerSL ℝ (J x)).smulRight α) +
        kahlerLefschetzOperator J l (α.curryLeft x) := by
  have hcast : ∀ (a b : ℕ) (h : a = b) (f : V [⋀^Fin a]→L[ℝ] F) (v : Fin b → V),
      LinearEquiv.cast (R := ℝ) (M := fun q => V [⋀^Fin q]→L[ℝ] F) h f v = f (v ∘ Fin.cast h) := by
    intro a b h; subst h; intro f v; rfl
  have hL : ∀ (m : ℕ) (β : V [⋀^Fin m]→L[ℝ] F) (v : Fin (m + 2) → V),
      kahlerLefschetzOperator J m β v = pairedWedge (ContinuousLinearMap.lsmul ℝ ℝ)
        (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂ (alternatingFormEquiv V 2 J.kahlerForm) β
          (v ∘ Fin.cast (Nat.add_comm 2 m)) := by
    intro m β v
    simp only [kahlerLefschetzOperator, LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    rw [hcast]
  set ω := alternatingFormEquiv V 2 J.kahlerForm with hω
  have hω1 : ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (J x)) = ω.curryLeft x := by
    ext u
    rw [ofSubsingleton_apply_apply, curryLeft_apply_apply, hω, alternatingFormEquiv_apply,
      innerSL_apply_apply]
    have hu : Matrix.vecCons x u = ![x, u 0] := by
      funext j; fin_cases j <;> rfl
    rw [hu, AlmostComplexStructure.inner_kahlerForm_ιMulti hJ]
  ext w
  rw [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply, hL, hL,
    alternatizeUncurryFin_smulRight_apply (𝕜 := ℝ), hω1]
  have hv : Matrix.vecCons x w ∘ Fin.cast (Nat.add_comm 2 (l + 1)) =
      Matrix.vecCons x (w ∘ Fin.cast (show 1 + 1 + l = l + 2 by omega)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp only [Function.comp_apply]
      have : (Fin.cast (Nat.add_comm 2 (l + 1)) j.succ) =
          (Fin.cast (show 1 + 1 + l = l + 2 by omega) j).succ := Fin.ext (by simp)
      rw [this, Matrix.cons_val_succ, Matrix.cons_val_succ]
      rfl
  rw [hv, ← curryLeft_apply_apply, curryLeft_pairedWedge]
  norm_num
  rfl

end HodgeAtoms
