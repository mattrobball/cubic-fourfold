module
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import all HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The base stack of the absolute mixed-space datum is the classifying stack of the torus
itself. -/
theorem absoluteEdidinGrahamMixedSpaces_base {k : Type u} [Field k] {r : ℕ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))} :
    (absoluteEdidinGrahamMixedSpaces q).base =
      quotientStackOver
        (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
  rfl

/-- The base action of the absolute mixed-space datum is the identity over the classifying
stack. -/
theorem absoluteEdidinGrahamMixedSpaces_baseAction_heq {k : Type u} [Field k] {r : ℕ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))} :
    HEq (absoluteEdidinGrahamMixedSpaces q).baseAction (𝟙 (StackOver.toOver
      (quotientStackOver
        (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
        (Over.mk (𝟙 (Spec (CommRingCat.of k))))))) := by
  unfold absoluteEdidinGrahamMixedSpaces
  rfl

/-- The mixed stage for the base action of the absolute mixed-space datum is the 2-fibre
product of the identity of the classifying stack with the classifying map of the stable
pair. -/
theorem absoluteEdidinGrahamMixedSpaces_mixed_baseAction {k : Type u} [Field k] {r : ℕ}
    {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    a.mixed (Q := (absoluteEdidinGrahamMixedSpaces q).base)
        (absoluteEdidinGrahamMixedSpaces q).baseAction =
      StackOver.twoFibreProduct (𝟙 (StackOver.toOver (quotientStackOver
        (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
        (Over.mk (𝟙 (Spec (CommRingCat.of k))))))) a.classifying := by
  unfold absoluteEdidinGrahamMixedSpaces
  rfl

end HodgeAtoms.Stack
