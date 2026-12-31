module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u




/-- Restriction of a strong transformation on schemes to schemes over a base. -/
def UniversalPrestableCurve.restrictMorphism (S : Scheme.{u}) {F G : SchPseudofunctor.{u}}
    (η : F.StrongTrans G) :
    ((Over.forget S).op.toPseudofunctor.comp F).StrongTrans
      ((Over.forget S).op.toPseudofunctor.comp G) :=
  (Over.forget S).op.toPseudofunctor.whiskerLeft η




end HodgeAtoms.Stack
