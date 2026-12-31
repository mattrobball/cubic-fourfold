module

public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells

/-!
# Strict-to-coherent comparisons with change-of-groups cells
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable {S : Scheme.{u}} {T : Grp (Over S)} (F : FppfSliceStack S)
  (B : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val) (s : StrictSliceGroupAction T F.val)
  (act : DmStackGroupAction (G := T.X) (OnBase F).X (OnBase F).toBase)

/-- The coherent action has a strict-to-coherent comparison, and with it every equivariant map from a
stack with trivial action has coherent cells along every change of groups. -/
def HasStrictCoherentComparison : Prop :=
    ∃ θ, IsStrictCoherentActionComparison (X := F) B s act.smul θ ∧
      ∀ (G : Grp (Over S)) (ρ : G.X ⟶ T.X) (_ : IsMonHom ρ) (L : FppfSliceStack S)
        (α : (trivialCoherentAction (yonedaGrp.obj T) L.val).action ⟶ B.action),
        HasChangeGroupCells ρ
          (coherentActionUnderlyingMap T L (trivialCoherentAction (yonedaGrp.obj T) L.val) F B α)
          act (coherentFixingCell T L F B α) θ

/-- The defining property of a strict-to-coherent comparison with change-of-groups cells. -/
theorem hasStrictCoherentComparison_iff : HasStrictCoherentComparison F B s act ↔
    ∃ θ, IsStrictCoherentActionComparison (X := F) B s act.smul θ ∧
      ∀ (G : Grp (Over S)) (ρ : G.X ⟶ T.X) (_ : IsMonHom ρ) (L : FppfSliceStack S)
        (α : (trivialCoherentAction (yonedaGrp.obj T) L.val).action ⟶ B.action),
        HasChangeGroupCells ρ
          (coherentActionUnderlyingMap T L (trivialCoherentAction (yonedaGrp.obj T) L.val) F B α)
          act (coherentFixingCell T L F B α) θ :=
  (Iff.rfl)

end HodgeAtoms
