module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The trivial action of a group object of `Over S` on the terminal object `Over.mk (𝟙 S)`. -/
@[blueprint "HodgeAtoms.Stack.edidinGrahamRelativeTrivialPointAction"]
local instance edidinGrahamRelativeTrivialPointAction {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    ModObj G (Over.mk (𝟙 S)) :=
  ModObj.trivialAction G (Over.mk (𝟙 S))

/-- A relative morphism over a target stack `Z` over a scheme `S`: for a fixed `q : Q ⟶ Z`,
a stack `P` over `S` with `p : P ⟶ Z`, a morphism `f : Q ⟶ P`, and an invertible 2-cell from
`f` followed by `p` to `q`. Used with `Z` the classifying stack of a torus as input for the
induced mixed-space diagram. -/
@[blueprint "HodgeAtoms.Stack.EdidinGrahamRelativeMixedSpaces"]
structure EdidinGrahamRelativeMixedSpaces {S : Scheme.{u}} {Z Q : StackOver S}
    (q : StackOver.Hom Q Z) where
  base : StackOver S
  baseAction : StackOver.Hom base Z
  map : StackOver.Hom Q base
  overBT : (map.left ≫ baseAction.left :
    Q.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ q.left

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point

/-- The relative morphisms on mixed spaces and their pairwise comparisons, with the
projection 2-cells of the lifts through the mixed-space products. -/
@[blueprint "HodgeAtoms.Stack.EdidinGrahamRelativeMixedDiagram"]
structure EdidinGrahamRelativeMixedDiagram
    {t : ℕ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces (Q := Q) q) (v d : ℤ) : Type (u + 2) where
  stage (a : EdidinGrahamStablePair (K := K) t v d) :
    StackOver.Hom (a.mixed q) (a.mixed D.baseAction)
  common (a c : EdidinGrahamStablePair (K := K) t v d) :
    StackOver.Hom (a.common c q) (a.common c D.baseAction)
  stageQuotient (a : EdidinGrahamStablePair (K := K) t v d) :
    @Iso ((a.mixed q).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (a.mixed q).X.toSchPseudofunctor)
        (G := D.base.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (a.toQuotient q).left D.map.left)
      (Pseudofunctor.StrongTrans.vcomp (stage a).left (a.toQuotient D.baseAction).left)
  stageTorsor (a : EdidinGrahamStablePair (K := K) t v d) :
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.classifying.left ≅
      Pseudofunctor.StrongTrans.vcomp (stage a).left
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} D.baseAction.left a.classifying.left)
  fstCell (a c : EdidinGrahamStablePair (K := K) t v d) :
    @Iso ((a.common c q).X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (a.common c q).X.toSchPseudofunctor)
        (G := (a.mixed D.baseAction).X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (a.commonFst c q).left (stage a).left)
      (Pseudofunctor.StrongTrans.vcomp (common a c).left (a.commonFst c D.baseAction).left)
  sndCell (a c : EdidinGrahamStablePair (K := K) t v d) :
    @Iso ((a.common c q).X.toSchPseudofunctor ⟶ (c.mixed D.baseAction).X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (a.common c q).X.toSchPseudofunctor)
        (G := (c.mixed D.baseAction).X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (a.commonSnd c q).left (stage c).left)
      (Pseudofunctor.StrongTrans.vcomp (common a c).left (a.commonSnd c D.baseAction).left)

end HodgeAtoms.Stack
