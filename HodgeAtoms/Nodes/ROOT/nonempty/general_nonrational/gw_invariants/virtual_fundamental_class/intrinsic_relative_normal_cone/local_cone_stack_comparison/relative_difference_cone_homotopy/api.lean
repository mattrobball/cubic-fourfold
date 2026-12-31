module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy

public section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Unfolding equation for `LinearFormsModelAdditive`. -/
theorem LinearFormsModelAdditive_def {X : Scheme.{u}} {M : X.Modules}
    {L : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    (e : L.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X))) :
    LinearFormsModelAdditive e =
      (∀ (T : Over X) (x y : L.obj.obj (op T)),
        let value (z : L.obj.obj (op T)) :
            (PB T).obj M ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) := e.hom.app (op T) z
        value (x + y) = value x + value y) := by
  rfl

/-- An additive linear-forms model sends sums of sections to sums of module morphisms. -/
theorem LinearFormsModelAdditive_apply {X : Scheme.{u}} {M : X.Modules}
    {L : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    {e : L.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X))}
    (h : LinearFormsModelAdditive e) (T : Over X) (x y : L.obj.obj (op T)) :
    let value (z : L.obj.obj (op T)) :
        (PB T).obj M ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) := e.hom.app (op T) z
    value (x + y) = value x + value y := by
  exact h T x y

/-- An additive linear-forms model sends the zero section to the zero module morphism. -/
theorem LinearFormsModelAdditive_zero {X : Scheme.{u}} {M : X.Modules}
    {L : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}}
    {e : L.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X))}
    (h : LinearFormsModelAdditive e) (T : Over X) :
    let val : (PB T).obj M ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) :=
      e.hom.app (op T) (0 : L.obj.obj (op T))
    val = 0 := by
  intro val
  have h0 : val = val + val := by
    have h' := LinearFormsModelAdditive_apply h T 0 0
    simpa only [add_zero] using h'
  have h1 := congrArg (· + (-val)) h0.symm
  simpa only [add_assoc, add_neg_cancel, add_zero] using h1

end HodgeAtoms.Stack
