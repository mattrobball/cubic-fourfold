module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibre composite obtained by translating along a morphism of the total
category and the composition comparisons of a coherent action depends only on
the morphism and the label arrows: equal morphisms give heterogeneously equal
composites, with the comparison for the second written with a trivial
factorization. -/
theorem labelTransport_congr {S : Scheme.{u}} {G : Grp (Over S)}
    {Bact : LocallyDiscrete
        (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {x y : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
      Bact).CoGrothendieck}
    {m m' : x ⟶ y} (h : m = m')
    (gz : (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base) ⟶
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))
    (gzp : (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base))
    (e : gzp ≫ (⟨m.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base)) = (⟨m.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base)) ≫ gz)
    (e' : gzp ≫ (⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base)) = (⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base)) ≫ gz) :
    HEq ((Bact.map ⟨gz⟩).toFunctor.map m.fiber ≫
        (Bact.mapComp' ⟨(⟨m.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ ⟨gz⟩ _ rfl).symm.hom.toNatTrans.app
          y.fiber ≫
        (Bact.mapComp' ⟨gzp⟩ ⟨(⟨m.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ (⟨(⟨m.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ ≫ ⟨gz⟩) (by exact congrArg _ e)).hom.toNatTrans.app
          y.fiber)
      ((Bact.map ⟨gz⟩).toFunctor.map m'.fiber ≫
        (Bact.mapComp' ⟨(⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ ⟨gz⟩ (⟨(⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ ≫ ⟨gz⟩) rfl).symm.hom.toNatTrans.app
          y.fiber ≫
        (Bact.mapComp' ⟨gzp⟩ ⟨(⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
          (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ (⟨(⟨m'.base.op, (1 : (yonedaGrp.obj G).obj (op x.base))⟩ :
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op y.base) ⟶
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.base))⟩ ≫ ⟨gz⟩) (by exact congrArg _ e')).hom.toNatTrans.app
          y.fiber) := by
  subst h
  exact heq_of_eq (by rw [Pseudofunctor.mapComp'_eq_mapComp])

end HodgeAtoms.Stack
