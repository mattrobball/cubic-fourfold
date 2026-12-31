module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_flat_scheme_cotangent_base_change
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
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

/-- The stage-side comparison on the actual good-pair cover, with no
invertibility hypothesis on the cotangent comparison. -/
@[blueprint "good_pair_torsor_cotangent_base_change"]
theorem goodPairTorsorCotangentBaseChange (hZ : IsDeligneMumford (a.mixed q).X) :
    ∃ hP : IsDeligneMumford (a.principalCover q).X,
      ∀ (A : RelativeDmCotangentPresentation zMap) (C : RelativeDmCotangentPresentation toU),
      IsIso (RelativeDmCotangentDescent hZ hP (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack
        (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack zMap toU
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} zMap πU) πU (twoFibreProductComm.{u, u + 1} zMap πU) A C).val := by
  exact markedFlatSchemeCotangentBaseChange hZ zMap toU _ a.pair.torsorObject.π.left
    a.pair.torsorObject.isTorsor.isFlat _ (stackTwoFibreProductCartesianSquare zMap πU) rfl
    HEq.rfl HEq.rfl HEq.rfl

end HodgeAtoms.Stack
