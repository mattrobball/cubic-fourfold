module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap

public section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Unfolding equation for `IsDualLinearFormsMap`. -/
theorem IsDualLinearFormsMap_def {X : Scheme.{u}} {M N : X.Modules}
    {A B : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}} (f : M ⟶ N)
    (eA : A.obj ⋙ forget AddCommGrpCat ≅ Forms N (𝟙_ (Scheme.Modules X)))
    (eB : B.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X)))
    (φ : A ⟶ B) :
    IsDualLinearFormsMap f eA eB φ =
      (∀ (T : Over X) (a : A.obj.obj (op T)),
        eB.hom.app (op T) (φ.hom.app (op T) a) = (PB T).map f ≫ eA.hom.app (op T) a) := by
  rfl

/-- Applying a dual linear-forms map `φ` to a section `a` over `T` precomposes its linear form
with the pullback of `f` to `T`. -/
theorem IsDualLinearFormsMap_apply {X : Scheme.{u}} {M N : X.Modules}
    {A B : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u}} {f : M ⟶ N}
    {eA : A.obj ⋙ forget AddCommGrpCat ≅ Forms N (𝟙_ (Scheme.Modules X))}
    {eB : B.obj ⋙ forget AddCommGrpCat ≅ Forms M (𝟙_ (Scheme.Modules X))}
    {φ : A ⟶ B} (h : IsDualLinearFormsMap f eA eB φ) (T : Over X) (a : A.obj.obj (op T)) :
    let lhs : (PB T).obj M ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) :=
      eB.hom.app (op T) (φ.hom.app (op T) a)
    let rhs : (PB T).obj N ⟶ (PB T).obj (𝟙_ (Scheme.Modules X)) :=
      eA.hom.app (op T) a
    lhs = (PB T).map f ≫ rhs := by
  exact h T a

end HodgeAtoms.Stack
