module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CartesianConstructor


/-! ### Part 4: Constructing and dualizing `StackFiniteLocallyFreeModule` via test-point transitions -/

/-- The semilinear restriction map on global sections induced by a family of finite locally free
sheaves `obj` on test points of `Z` and base-change transition isomorphisms `trans`. -/
def stackFiniteLocallyFree_restrictOfTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    Γ((obj y).obj, ⊤) →ₛₗ[f.base.appTop.hom] Γ((obj y').obj, ⊤) where
  toFun s :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
      (trans f).hom.hom).app ⊤ (f.base.pullbackSections (obj y).obj ⊤ s)
  map_add' s s' :=
    (congrArg (fun x => (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
        (trans f).hom.hom).app ⊤ x) (map_add _ s s')).trans (map_add _ _ _)
  map_smul' r s :=
    (congrArg (fun x => (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
        (trans f).hom.hom).app ⊤ x) (map_smulₛₗ _ r s)).trans
      (Scheme.Modules.Hom.app_smul _ _ _)

end CartesianConstructor

end HodgeAtoms.Stack
