module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.neutral
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
local notation "S" => Spec (CommRingCat.of k)
variable {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

set_option backward.isDefEq.respectTransparency false

/-- The principal cover of the mixed quotient pulls the marked atlas
back from the quotient and the original stack back from the base. -/
theorem goodPairAtlasCartesian {X : StackOver S}
    (i : StackInGroupoids.Hom X.X Q.X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 S))).X)
    (hc : IsTwoCartesian i X.toBase q.left t)
    (ht : ∃ j : (sliceExtensionTotalComparison (quotientSlice (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 S)))).obj
        ⟨S, (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩⟩ ≅ (trivialTorsorFunctor (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))).obj (Over.mk (𝟙 S)),
      ∃ h, (totalProj (quotientSlice (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 S)))).map j.hom = eqToHom h) :
    let U := a.pair.torsorObject
    let P := (a.principalCover q).X
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let w : StackInGroupoids.Hom P (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap U.π.left)
    let v := (a.principalProjection q).left
    ∃ (p : StackInGroupoids.Hom P X.X)
      (sqAtlas : (v ≫ (a.toQuotient q).left : P.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor) ≅ p ≫ i)
      (e : (p ≫ X.toBase : P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
        w ≫ schemeStackMap U.E.hom),
      IsTwoCartesianWithCell (a.toQuotient q).left i v p sqAtlas ∧
      IsTwoCartesianWithCell X.toBase (schemeStackMap U.E.hom) p w e := by
  intro U P z w v
  obtain ⟨N, s, hs, m, hm, -, -⟩ := goodPairPrincipalCoverClassified
    (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) a.pair.quotient q U a.classifying a.classifies
  obtain ⟨σ⟩ := markedNeutralTrivialization (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) m.left t N s hs hm ht
  have H := torsor_total_isTwoCartesian (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) U a.classifying.left a.classifies N s hs m.left hm
  have H' := isTwoCartesian_swap (isTwoCartesian_of_iso_bottom σ (isTwoCartesian_swap H))
  obtain ⟨torsorCell, htorsorCell⟩ := exists_twoCartesianCell H'
  obtain ⟨atlasCell, hatlasCell⟩ := exists_twoCartesianCell hc
  have hδ : IsTwoCartesianWithCell z (schemeStackMap U.π.left) v w
      (twoFibreProductComm.{u, u + 1} z (schemeStackMap U.π.left)) :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare z (schemeStackMap U.π.left))
      rfl HEq.rfl HEq.rfl HEq.rfl
  have hα : IsTwoCartesianWithCell q.left a.classifying.left (a.toQuotient q).left z
      (twoFibreProductComm.{u, u + 1} q.left a.classifying.left) :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare q.left a.classifying.left)
      rfl HEq.rfl HEq.rfl HEq.rfl
  exact withCell_corner (withCell_symm hδ) htorsorCell (withCell_symm hα) hatlasCell

end HodgeAtoms.Stack
