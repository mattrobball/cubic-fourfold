module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The evaluation at `W` of the restriction of an `𝒪_Z`-module `F` over `V` is the module of
sections of `F` over the open `W`, with its canonical module structure. -/
theorem conormal_over_eval {Z : Scheme.{u}} (F : Z.Modules) (V : Z.Opens) (W : Over V) :
    Nonempty
      ((SheafOfModules.evaluation (Z.ringCatSheaf.over V) (Opposite.op W)).obj (F.over V) ≅
        ModuleCat.of (↑Γ(Z, (W.left : Z.Opens)) : Type u)
          (↑Γ(F, (W.left : Z.Opens)))) := by
  refine ⟨⟨ConcreteCategory.ofHom (C := ModuleCat _) LinearMap.id,
    ConcreteCategory.ofHom (C := ModuleCat _) LinearMap.id, ?_, ?_⟩⟩
  · ext x
    rfl
  · ext x
    rfl

end HodgeAtoms
