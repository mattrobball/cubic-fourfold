module

public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import all HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces

/-!
# Restricting the absolute mixed-space datum along a map of stacks over `BT`
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a map `f : Q' ⟶ Q` over the classifying stack of the torus, the absolute mixed-space datum of
`Q'` has the base and the base action of the one of `Q`, and its structure map is `f` followed by
the structure map of `Q`. -/
theorem absoluteEdidinGrahamMixedSpaces_restrict {k : Type u} [Field k] {r : ℕ}
    {Q Q' : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (q' : StackOver.Hom Q' (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (f : StackInGroupoids.Hom Q'.X Q.X)
    (e : (f ≫ q.left : Q'.X.toSchPseudofunctor ⟶ (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor) ≅ q'.left) :
    ∃ (map' : StackOver.Hom Q' (absoluteEdidinGrahamMixedSpaces q).base)
      (over' : (map'.left ≫ (absoluteEdidinGrahamMixedSpaces q).baseAction.left :
        Q'.X.toSchPseudofunctor ⟶ (quotientStackOver
          (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
          (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor) ≅ q'.left),
      absoluteEdidinGrahamMixedSpaces q' = ⟨(absoluteEdidinGrahamMixedSpaces q).base,
        (absoluteEdidinGrahamMixedSpaces q).baseAction, map', over'⟩ ∧
      Nonempty ((f ≫ (absoluteEdidinGrahamMixedSpaces q).map.left :
        Q'.X.toSchPseudofunctor ⟶
          (absoluteEdidinGrahamMixedSpaces q).base.X.toSchPseudofunctor) ≅ map'.left) :=
  ⟨q', Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q'.left, rfl, ⟨e⟩⟩

end HodgeAtoms.Stack
