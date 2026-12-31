module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- On any section, `smoothRestrictionSectionEquiv` acts as a heterogeneous cast. -/
theorem smoothRestrictionSectionEquiv_heq {X Z : StackInGroupoids.{u}}
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor @Etale)
    (s : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    HEq (smoothRestrictionSectionEquiv q hq hX M U s) s := by
  have hFeq :=
    (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.2.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
  have keympr : ∀ {α β γ : Type (u + 1)} (h : α = β) (e : β ≃ γ) (x : α),
      (∀ y : β, HEq (e y) y) → HEq (Eq.mpr (congrArg (fun A => A ≃ γ) h) e x) x := by
    intro α β γ h e x he
    cases h
    exact he x
  unfold smoothRestrictionSectionEquiv
  dsimp only
  simp only [id_eq]
  exact keympr
    (congrArg (fun G : SheafOfModules.{u + 1}
        (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
        ↥((G.obj M).val.obj (op U))) hFeq)
    _ s (fun y => cast_heq _ y)

end HodgeAtoms.Stack
