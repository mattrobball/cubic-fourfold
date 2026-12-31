module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Via a retraction, conormal sections are ideal sections on inverse images.
The comparison is characterized by the adjunction unit on all opens. -/
theorem splitThickeningDifference {X T : Scheme.{u}} (k : X ⟶ T) (r : T ⟶ X)
    (hk : IsSquareZeroThickening k) (hr : k ≫ r = 𝟙 X) :
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∃ e : J ≅ (pushforward r).obj k.ker.sheaf,
      ∀ (U : X.Opens) (s : Γ(J, U)) (h : k ⁻¹ᵁ (r ⁻¹ᵁ U) ≤ U),
        ((pullbackPushforwardAdjunction k).unit.app k.ker.sheaf).app (r ⁻¹ᵁ U)
          (e.hom.app U s) = J.val.map (homOfLE h).op s := by
  intro J
  let η := (pullbackPushforwardAdjunction k).unit.app k.ker.sheaf
  let : IsIso η := squareZero_unit_isIso k hk k.ker rfl
  have hcomp (f : X ⟶ X) (hf : f = 𝟙 X) :
      ∃ b : J ≅ (pushforward f).obj J, ∀ (U : X.Opens) (s : Γ(J, U)) (h : f ⁻¹ᵁ U ≤ U),
        b.hom.app U s = J.val.map (homOfLE h).op s := by
    subst f
    refine ⟨(pushforwardId X).symm.app J, fun U s h => ?_⟩
    change s = J.val.map (𝟙 (op U)) s
    exact (congrArg (fun l => l s) (J.val.map_id (op U))).symm
  obtain ⟨b, hb⟩ := hcomp (k ≫ r) hr
  let d := b ≪≫ (pushforwardComp k r).symm.app J
  refine ⟨d ≪≫ (pushforward r).mapIso (asIso η).symm, fun U s h => ?_⟩
  have H : η.app (r ⁻¹ᵁ U) ((inv η).app (r ⁻¹ᵁ U) (d.hom.app U s)) = d.hom.app U s :=
    congrArg (fun l => l.app (r ⁻¹ᵁ U) (d.hom.app U s)) (IsIso.inv_hom_id η)
  exact H.trans (hb U s h)

end HodgeAtoms.Stack
