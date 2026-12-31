module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Test a candidate value on a differential against the difference of the two lifted
functions. The section of the ideal is uniquely determined by its underlying function. -/
theorem traceKernel_perturbation_generator {S Y V V' : Scheme.{u}} (q : Y ⟶ S)
    (j : V ⟶ V') (I : V'.IdealSheafData) (a : V ⟶ Y) (g k : V' ⟶ Y)
    (hg : j ≫ g = a) {N : V.Modules}
    (c : N ⟶ (Scheme.Modules.pullback j).obj I.sheaf) [IsIso c]
    (θ ψ : (Scheme.Modules.pullback a).obj (schemeDifferentialPair q).1 ⟶ N)
    (hθ : liftPerturbation q j I a g k (θ ≫ c)) (U : Y.Opens) (x : Γ(Y,U)) :
    let Ω := (schemeDifferentialPair q).1
    let dx := ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app Ω).app U
      ((schemeDifferentialPair q).2.d x)
    let W := g ⁻¹ᵁ U
    let hU : j ⁻¹ᵁ W ≤ a ⁻¹ᵁ U := by subst a; exact le_rfl
    let dx' := ((Scheme.Modules.pullback a).obj Ω).val.map (homOfLE hU).op dx
    ψ.app (a ⁻¹ᵁ U) dx = θ.app (a ⁻¹ᵁ U) dx ↔
      ∃ (hk : W ≤ k ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
        k.appLE U W hk x = g.appLE U W le_rfl x + (show Γ(V', W) from I.sheafι.app W v) ∧
          ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app I.sheaf).app W v =
            (ψ ≫ c).app (j ⁻¹ᵁ W) dx' := by
  subst a
  intro Ω dx W hU dx'
  obtain ⟨_, hk, v, hv, hv'⟩ := liftPerturbation_apply q hθ U W hU x
  have he : dx' = dx := by
    change ((Scheme.Modules.pullback (j ≫ g)).obj Ω).val.map (𝟙 _) dx = dx
    rw [((Scheme.Modules.pullback (j ≫ g)).obj Ω).val.map_id]
    rfl
  change ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app I.sheaf).app W v =
    (θ ≫ c).app (j ⁻¹ᵁ W) dx' at hv'
  rw [he] at hv' ⊢
  constructor
  · intro h
    exact ⟨hk, v, hv, hv'.trans (congrArg (c.app _) h.symm)⟩
  · rintro ⟨hk', w, hw, hw'⟩
    have hwv : w = v := I.sheafι_app_injective W (add_left_cancel (hw.symm.trans hv))
    subst w
    have hh := hw'.symm.trans hv'
    have h := congrArg ((inv c).app (j ⁻¹ᵁ W)) hh
    change (ψ ≫ c ≫ inv c).app _ dx = (θ ≫ c ≫ inv c).app _ dx at h
    rwa [IsIso.hom_inv_id, Category.comp_id, Category.comp_id] at h

end HodgeAtoms.Stack
