module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Reindex a lifted transformation, keeping its components on the
composite tests without transports from reassociation. -/
def reindexLiftedRestriction {B S : Scheme.{0}} (b : B ⟶ S)
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (p : D.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp M) :
    ((Over.map b).op.toPseudofunctor.comp D).comp catULift.{1} ⟶
      (Over.forget B).op.toPseudofunctor.comp M where
  app x := p.app ⟨op ((Over.map b).obj x.as.unop)⟩
  naturality f := p.naturality ((Over.map b).op.map f.as).toLoc
  naturality_naturality {x y f g} e := by
    obtain rfl := LocallyDiscrete.eq_of_hom e
    rw [show e = 𝟙 f from Subsingleton.elim _ _]
    simp
  naturality_id x := by
    let K := (Over.map b).op.toPseudofunctor
    have h : ((K.comp D).comp catULift.{1}).mapId x =
        (K.comp (D.comp catULift.{1})).mapId x := by
      apply Iso.ext
      simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
      rfl
    have l : ((Over.forget B).op.toPseudofunctor.comp M).mapId x =
        (K.comp ((Over.forget S).op.toPseudofunctor.comp M)).mapId x :=
      Pseudofunctor.toPseudofunctor_comp_comp_mapId (Over.map b).op (Over.forget S).op M x
    rw [h, l]
    exact (K.whiskerLeft p).naturality_id x
  naturality_comp f g := by
    let K := (Over.map b).op.toPseudofunctor
    have h : ((K.comp D).comp catULift.{1}).mapComp f g =
        (K.comp (D.comp catULift.{1})).mapComp f g := by
      apply Iso.ext
      simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
      rfl
    have l : ((Over.forget B).op.toPseudofunctor.comp M).mapComp f g =
        (K.comp ((Over.forget S).op.toPseudofunctor.comp M)).mapComp f g :=
      Pseudofunctor.toPseudofunctor_comp_comp_mapComp (Over.map b).op (Over.forget S).op M f g
    rw [h, l]
    exact (K.whiskerLeft p).naturality_comp f g

end HodgeAtoms.Stack
