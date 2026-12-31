module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.homotopy_fixed_fiber
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {D : CoherentGroupPresheafAction (yonedaGrp.obj G) H}

/-- A labelled test object is sent to its underlying scheme upon passing to
the opposite of the action's total category. -/
def actionTotalTestScheme (D : CoherentGroupPresheafAction (yonedaGrp.obj G) H) :
    D.action.Grothendieckᵒᵖ ⥤ Scheme.{u} :=
  (Pseudofunctor.Grothendieck.forget D.action ⋙
    Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)) ⋙
    (Over.forget S).op).op ⋙ unopUnop _

/-- A rank-`r` vector bundle with coherent linearization is represented over the action
category by a module presheaf, locally pulled back from rank-`r` bundles on the test
schemes. The module restriction maps on group labels encode the linearization. -/
@[blueprint "stack_action_linearized_vector_bundle"]
def IsCoherentActionLinearizedVectorBundle (f : A.action ⟶ D.action) (r : ℕ) : Prop :=
  let p := actionTotalTestScheme G D
  let R := p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  ∃ E : PresheafOfModules.{u} R,
    (∀ x : D.action.Grothendieckᵒᵖ, ∃ L : FiniteLocallyFreeSheaf (p.obj x),
      (∀ t : p.obj x, L.rank t = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) R).obj E ≅
        (PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj L.obj.bigPresheaf)) ∧
    let Sec := opOp D.action.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
    ∃ e : A.action.Grothendieck ≌ Sec.Elements,
      e.functor ⋙ Functor.Elements.π Sec = Pseudofunctor.Grothendieck.map f

end HodgeAtoms.Stack
