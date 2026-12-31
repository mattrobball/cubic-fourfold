module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Evaluate the translated marking over the inverse image of a target open.
Its correction is the ideal section obtained using the retraction. -/
theorem liftPerturbation_retraction {B Y X T : Scheme.{u}} (q : Y ⟶ B)
    (k : X ⟶ T) (r : T ⟶ X) (hk : IsSquareZeroThickening k) (hr : k ≫ r = 𝟙 X)
    (a : X ⟶ Y) (t : T ⟶ Y)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj k.ker.sheaf)
    (ht : liftPerturbation q k k.ker a (r ≫ a) t θ) :
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∀ (e : J ≅ (pushforward r).obj k.ker.sheaf),
      (∀ (U : X.Opens) (s : Γ(J, U)) (h : k ⁻¹ᵁ (r ⁻¹ᵁ U) ≤ U),
        ((pullbackPushforwardAdjunction k).unit.app k.ker.sheaf).app (r ⁻¹ᵁ U)
          (e.hom.app U s) = J.val.map (homOfLE h).op s) →
      ∀ (U : Y.Opens) (x : Γ(Y, U)),
        let dx := a.pullbackSections (HodgeAtoms.schemeDifferentialPair q).1 U
          ((HodgeAtoms.schemeDifferentialPair q).2.d x)
        ∃ h : r ⁻¹ᵁ (a ⁻¹ᵁ U) ≤ t ⁻¹ᵁ U,
          t.appLE U _ h x = (show Γ(T, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from (r ≫ a).app U x) +
            (show Γ(T, r ⁻¹ᵁ (a ⁻¹ᵁ U)) from
              k.ker.sheafι.app _ ((θ ≫ e.hom).app (a ⁻¹ᵁ U) dx)) := by
  intro J e he U x dx
  let V := a ⁻¹ᵁ U
  let W := r ⁻¹ᵁ V
  have h : k ⁻¹ᵁ W ≤ V := by
    change (k ≫ r) ⁻¹ᵁ V ≤ V
    rw [hr]
    exact le_rfl
  obtain ⟨hg, h', v, hv, hη⟩ := liftPerturbation_apply q ht U W h x
  let η := (pullbackPushforwardAdjunction k).unit.app k.ker.sheaf
  have : IsIso (η.app W) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp
    (squareZero_unit_isIso k hk k.ker rfl) W
  have hv' : v = (θ ≫ e.hom).app V dx := by
    apply (ConcreteCategory.bijective_of_isIso (η.app W)).1
    refine hη.trans (Eq.trans ?_ (he V (θ.app V dx) h).symm)
    have hn := θ.naturality_apply (homOfLE h) dx
    unfold dx at hn ⊢
    rw [Scheme.Hom.pullbackSections_apply] at hn ⊢
    exact hn
  refine ⟨h', hv.trans ?_⟩
  rw [hv']
  have H : (r ≫ a).appLE U W hg x = (r ≫ a).app U x :=
    congrArg (fun m => m x) ((r ≫ a).appLE_eq_app (U := U))
  exact congrArg (fun y : Γ(T, W) => y + (show Γ(T, W) from
    k.ker.sheafι.app W ((θ ≫ e.hom).app V dx))) H

end HodgeAtoms.Stack
