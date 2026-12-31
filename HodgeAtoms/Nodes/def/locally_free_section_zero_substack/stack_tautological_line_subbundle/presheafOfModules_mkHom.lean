module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- Construct a morphism of presheaves of modules from component functions, additivity,
scalar-linearity, and naturality. -/
def presheafOfModules_mkHom {C : Type (u + 1)} [Category.{u + 1} C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (P Q : PresheafOfModules.{u + 1} R)
    (appFun : ∀ V, P.obj V → Q.obj V)
    (hadd : ∀ V x y, appFun V (x + y) = appFun V x + appFun V y)
    (hsmul : ∀ V (r : R.obj V) x, appFun V (r • x) = r • appFun V x)
    (hnat : ∀ {V W : Cᵒᵖ} (f : V ⟶ W) (x : P.obj V),
      appFun W (P.map f x) = Q.map f (appFun V x)) :
    P ⟶ Q where
  app V := ModuleCat.ofHom (R := R.obj V) (X := P.obj V) (Y := Q.obj V)
    { toFun := appFun V
      map_add' := hadd V
      map_smul' := hsmul V }
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    ext x
    exact hnat f x

end StackTautological

end HodgeAtoms.Stack
