module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false


/-- A coherent identification of a coherent group-presheaf action `A` with the trivial action:
a strong transformation `hom : A.action ⟶ (trivialCoherentAction G F).action` that is an
equivalence on every fibre and restricts along the identity section to an isomorphism with `𝟙 F`. -/
structure CoherentActionTrivialization {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) where
  /-- The strong transformation from `A.action` to the trivial action. -/
  hom : A.action ⟶ (trivialCoherentAction G F).action
  /-- The transformation is an equivalence on every fibre. -/
  isEquiv : ∀ x, (hom.app x).toFunctor.IsEquivalence
  /-- On the identity section, `hom` agrees with the identity transformation of `F`
  under `A.restrict` and `(trivialCoherentAction G F).restrict`. -/
  restrictIso :
    G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft hom ≅
      eqToHom (A.restrict.trans (trivialCoherentAction G F).restrict.symm)





end HodgeAtoms
