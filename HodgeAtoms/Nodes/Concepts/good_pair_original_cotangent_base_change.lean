module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_flat_scheme_cotangent_base_change
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
local notation "S" => Spec (CommRingCat.of k)
variable {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
variable (q : StackOver.Hom Q (quotientStackOver
  (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "zMap" => (StackOver.twoFibreProductSnd q a.classifying).left
local notation "πU" => schemeStackMap a.pair.torsorObject.π.left
local notation "toU" => (show StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left)
  from (stackTwoFibreProductCartesianSquare zMap πU).snd)

/-- On the product presentation of the same cover the other relative
cotangent comparison is also the map of the specified square. -/
@[blueprint "good_pair_original_cotangent_base_change"]
theorem goodPairOriginalCotangentBaseChange (X : StackOver S) (hX : IsDeligneMumford X.X)
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (e : (p ≫ X.toBase : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      toU ≫ schemeStackMap a.pair.torsorObject.E.hom)
    (sq : TwoCartesianSquare X.toBase (schemeStackMap a.pair.torsorObject.E.hom))
    (apex : sq.apex = (a.principalCover q).X.toSchPseudofunctor)
    (fst : HEq sq.fst p) (snd : HEq sq.snd toU) (cell : HEq sq.comm e) :
    ∃ hP : IsDeligneMumford (a.principalCover q).X,
      ∀ (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation toU),
      IsIso (RelativeDmCotangentDescent hX hP (schemeStack_isDeligneMumford S).isAlgebraicStack
        (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack X.toBase toU
        p (schemeStackMap a.pair.torsorObject.E.hom) e A C).val := by
  exact markedFlatSchemeCotangentBaseChange hX X.toBase toU p a.pair.torsorObject.E.hom
    inferInstance e sq apex fst snd cell

end HodgeAtoms.Stack
