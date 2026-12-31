module

public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.StackMorphismHasTransportNaturality
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory







/-- Pairing a morphism to a scheme stack with a morphism whose naturality is induced by
object equalities has naturality induced by object equalities. -/
theorem schemeStackPullbackPair_hasTransportNaturality {A S : Scheme.{u}}
    {K L : StackInGroupoids.{u}} {f : StackInGroupoids.Hom (schemeStack A) (schemeStack S)}
    {g : StackInGroupoids.Hom L (schemeStack S)}
    (α : StackInGroupoids.Hom K (schemeStack A)) (β : StackInGroupoids.Hom K L)
    (h : Pseudofunctor.StrongTrans.vcomp α f = Pseudofunctor.StrongTrans.vcomp β g)
    (hβ : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨K.toSchPseudofunctor, fun U => K.isGroupoid U.unop, K.isStack⟩)
      (L := ⟨L.toSchPseudofunctor, fun U => L.isGroupoid U.unop, L.isStack⟩)
      (Bicategory.InducedBicategory.mkHom β)) :
    StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨K.toSchPseudofunctor, fun U => K.isGroupoid U.unop, K.isStack⟩)
      (L := ⟨(twoFibreProductStack f g).toSchPseudofunctor,
        fun U => (twoFibreProductStack f g).isGroupoid U.unop,
        (twoFibreProductStack f g).isStack⟩)
      (Bicategory.InducedBicategory.mkHom (schemeStackPullbackPair α β h)) := by
  intro V W v x
  let pair := schemeStackPullbackPair α β h
  let P := twoFibreProductStack f g
  let lhs := (pair.app W).toFunctor.obj ((K.toSchPseudofunctor.map v).toFunctor.obj x)
  let rhs := (P.toSchPseudofunctor.map v).toFunctor.obj ((pair.app V).toFunctor.obj x)
  have e₁ : lhs.fst = rhs.fst :=
    ULift.ext (Discrete.ext (Discrete.eq_of_hom ((α.naturality v).hom.toNatTrans.app x)))
  obtain ⟨e₂, he₂⟩ := hβ v x
  have e : lhs = rhs := by
    have hs : lhs.snd = rhs.snd := e₂
    generalize lhs = a at e₁ hs ⊢
    generalize rhs = b at e₁ hs ⊢
    cases a
    cases b
    cases e₁
    cases hs
    congr 1
    exact Iso.ext Discrete.hom_eq
  refine ⟨e, ?_⟩
  apply CategoricalPullback.hom_ext
  · exact Discrete.hom_eq
  · let π₂ := CategoricalPullback.π₂ (f.app W).toFunctor (g.app W).toFunctor
    exact he₂.trans (eqToHom_map π₂ e).symm


end HodgeAtoms
