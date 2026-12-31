module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {W B : Scheme.{0}} (b : W ⟶ B)
    (P Q R S : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1})

/-- Evaluation on a slice test changes only its structure morphism. -/
theorem reindexSliceRestriction_obj
    (k : (Over.forget B).op.toPseudofunctor.comp P ⟶ (Over.forget B).op.toPseudofunctor.comp R)
    (T : Scheme.{0}) (u : T ⟶ W) (x : P.obj ⟨op T⟩) :
    ((reindexSliceRestriction b P R k).app ⟨op (Over.mk u)⟩).toFunctor.obj x =
      (k.app ⟨op (Over.mk (u ≫ b))⟩).toFunctor.obj x := by
  exact Eq.trans (Eq.refl _) (Eq.refl _)

/-- A commuting square of restricted transformations with horizontal maps
from the ambient category remains strictly commuting after base change. -/
theorem reindexSliceRestriction_comp (q : P ⟶ Q) (s : R ⟶ S)
    (k : (Over.forget B).op.toPseudofunctor.comp P ⟶ (Over.forget B).op.toPseudofunctor.comp R)
    (l : (Over.forget B).op.toPseudofunctor.comp Q ⟶ (Over.forget B).op.toPseudofunctor.comp S)
    (h : k ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft s =
      (Over.forget B).op.toPseudofunctor.whiskerLeft q ≫ l) :
    reindexSliceRestriction b P R k ≫ (Over.forget W).op.toPseudofunctor.whiskerLeft s =
      (Over.forget W).op.toPseudofunctor.whiskerLeft q ≫ reindexSliceRestriction b Q S l :=
  congrArg (reindexSliceRestriction b P S) h

end HodgeAtoms.Stack
