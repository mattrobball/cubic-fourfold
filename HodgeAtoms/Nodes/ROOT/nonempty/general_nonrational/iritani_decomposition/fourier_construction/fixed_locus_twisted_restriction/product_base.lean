module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- Any map into the product with the base factors through its first projection
up to a two-cell, by the equivalence with the group scheme. -/
theorem bigJFixed_product_base {S : Scheme.{u}} (G : Over S) :
    let B : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let P := (groupSchemeActionProduct G B).X
    let π : StackInGroupoids.Hom P (schemeStack G.left) := actFst (G := G) B.toBase
    ∀ {Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y P)
      (g : StackInGroupoids.Hom Y (schemeStack G.left)), f.vcomp π = g →
      ∃ j : StackInGroupoids.Hom (schemeStack G.left) P,
        Nonempty ((𝟙 Y.toSchPseudofunctor ≫ f : Y.toSchPseudofunctor ⟶ P.toSchPseudofunctor) ≅
          g ≫ j) := by
  intro B P π Y f g hg
  subst g
  have hb : B.toBase.IsFiberwiseEquiv := by
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
    intro T
    exact inferInstanceAs (𝟭 ((schemeStack S).toSchPseudofunctor.obj ⟨Opposite.op T⟩)).IsEquivalence
  have hp : π.IsFiberwiseEquiv :=
    StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_fst (groupToBase (G := G)) B.toBase hb
  let t : P.toSchPseudofunctor ⟶ (schemeStack G.left).toSchPseudofunctor := π
  have ht : ∀ a, (t.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff π).mp hp a.as.unop
  let E := t.equivalenceOfIsEquivalence
  let r : Y.toSchPseudofunctor ⟶ P.toSchPseudofunctor := f
  exact ⟨E.inv, ⟨Bicategory.leftUnitor r ≪≫ (Bicategory.rightUnitor r).symm ≪≫
    Bicategory.whiskerLeftIso r E.unit ≪≫ (Bicategory.associator r E.hom E.inv).symm⟩⟩

end HodgeAtoms
