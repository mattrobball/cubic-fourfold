module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Defining formula for `actionTotalTestScheme`. -/
theorem actionTotalTestScheme_eq {S : Scheme.{u}} (G : Grp (Over S))
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) H) :
    actionTotalTestScheme G D =
      (Pseudofunctor.Grothendieck.forget D.action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)) ⋙
        (Over.forget S).op).op ⋙ unopUnop _ :=
  by rfl

/-- Unfolding characterization of `IsCoherentActionLinearizedVectorBundle`. -/
theorem IsCoherentActionLinearizedVectorBundle.iff {S : Scheme.{u}} (G : Grp (Over S))
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {D : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (f : A.action ⟶ D.action) (r : ℕ) :
    IsCoherentActionLinearizedVectorBundle G f r ↔
      let p := actionTotalTestScheme G D
      let R := p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat
      ∃ E : PresheafOfModules.{u} R,
        (∀ x : D.action.Grothendieckᵒᵖ, ∃ L : FiniteLocallyFreeSheaf (p.obj x),
          (∀ t : p.obj x, L.rank t = r) ∧
          Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) R).obj E ≅
            (PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj L.obj.bigPresheaf)) ∧
        let Sec := opOp D.action.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
        ∃ e : A.action.Grothendieck ≌ Sec.Elements,
          e.functor ⋙ Functor.Elements.π Sec = Pseudofunctor.Grothendieck.map f :=
  by rfl

end HodgeAtoms.Stack
