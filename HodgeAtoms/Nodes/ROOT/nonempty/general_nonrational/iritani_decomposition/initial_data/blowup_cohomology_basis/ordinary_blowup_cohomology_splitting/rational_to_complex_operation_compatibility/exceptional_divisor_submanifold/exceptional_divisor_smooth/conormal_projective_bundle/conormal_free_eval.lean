module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- The evaluation at `W` of the free sheaf of modules of finite rank `I`, over the restriction
of the structure sheaf of `Z` to `V`, is the module of `I`-tuples of functions on the open `W`. -/
theorem conormal_free_eval {Z : Scheme.{u}} (V : Z.Opens) (I : Type u) [Finite I]
    (W : Over V) :
    Nonempty
      ((SheafOfModules.evaluation (Z.ringCatSheaf.over V) (Opposite.op W)).obj
          (SheafOfModules.free I) ≅
        ModuleCat.of (↑Γ(Z, (W.left : Z.Opens)) : Type u)
          (I → ↑Γ(Z, (W.left : Z.Opens)))) := by
  haveI : Limits.HasFiniteBiproducts (SheafOfModules (Z.ringCatSheaf.over V)) :=
    CategoryTheory.Abelian.hasFiniteBiproducts
  -- the free sheaf of finite rank is the product of copies of the unit sheaf
  have h1 : SheafOfModules.free I ≅
      ∏ᶜ (fun _ : I ↦ (SheafOfModules.unit (Z.ringCatSheaf.over V) : SheafOfModules.{u} _)) :=
    (Limits.biproductIso
      (fun _ : I ↦ (SheafOfModules.unit (Z.ringCatSheaf.over V) : SheafOfModules.{u} _))).symm
  -- evaluate the isomorphism at `W`
  have h2 := (SheafOfModules.evaluation (Z.ringCatSheaf.over V) (Opposite.op W)).mapIso h1
  -- evaluation preserves the product
  have h3 := Limits.PreservesProduct.iso
    (SheafOfModules.evaluation (Z.ringCatSheaf.over V) (Opposite.op W))
    (fun _ : I ↦ (SheafOfModules.unit (Z.ringCatSheaf.over V) : SheafOfModules.{u} _))
  -- the product in ModuleCat is the module of functions
  have h4 := ModuleCat.piIsoPi
    (fun i : I ↦ (SheafOfModules.evaluation (Z.ringCatSheaf.over V) (Opposite.op W)).obj
      (SheafOfModules.unit (Z.ringCatSheaf.over V)))
  -- the unit evaluates to the ring of functions on `W`
  refine ⟨h2 ≪≫ h3 ≪≫ h4 ≪≫
    ⟨ConcreteCategory.ofHom (C := ModuleCat _) LinearMap.id,
      ConcreteCategory.ofHom (C := ModuleCat _) LinearMap.id, ?_, ?_⟩⟩
  · ext x
    rfl
  · ext x
    rfl

end HodgeAtoms
