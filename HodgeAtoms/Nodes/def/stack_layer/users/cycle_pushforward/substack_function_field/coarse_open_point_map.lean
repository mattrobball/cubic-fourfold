module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a stack in groupoids `F` and a strong transformation `π` from its underlying pseudofunctor
to the discrete pseudofunctor associated to a scheme presheaf `M`, the induced map from
`StackPoints F` to `Points M` sends the class represented by an object `x` over `Spec K` to the
point of `M` over `Spec K` given by the component of `π` at `Spec K` applied to `x`. -/
def coarseOpenPointMap {F : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
    (π : F.toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M)) :
    StackPoints F → Points M :=
  StackPoints.lift
    (fun a => (Points.mk (⟨a.S, a.isSpecOfField,
      pt M ((π.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ : FieldPoint M) : Points M))
    (by
      intro a b hab
      rw [StackPoints.rel_iff] at hab
      rcases hab with ⟨L, hL, i, k, ⟨e⟩⟩
      apply Points.sound
      refine ⟨L, hL, i, k, ?_⟩
      exact (hom_eq M ((Cat.Hom.toNatIso (π.naturality i.op.toLoc)).hom.app a.x)).symm.trans
        ((hom_eq M ((π.app ⟨op L⟩).toFunctor.map e.hom)).trans
          (hom_eq M ((Cat.Hom.toNatIso (π.naturality k.op.toLoc)).hom.app b.x))))

end HodgeAtoms.Stack
