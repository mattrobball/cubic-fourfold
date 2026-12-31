module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_unique
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.value.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api

/-!
# Descent of a cocone whose values have unique identifications with a given morphism
-/

public section

open CategoryTheory Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Two arrows of a Grothendieck category with the same base agree if arrows from the transported
fibre object to the fibre of the target are unique. -/
theorem grothendieck_hom_eq_of_subsingleton {C : Type*} [Category* C]
    {F : LocallyDiscrete C ⥤ᵖ Cat} {x y : F.Grothendieck} (g g' : x ⟶ y)
    (hb : g.base = g'.base)
    (h : ∀ b : x.base ⟶ y.base, Subsingleton ((F.map b.toLoc).toFunctor.obj x.fiber ⟶ y.fiber)) :
    g = g' := by
  obtain ⟨b, f⟩ := g
  obtain ⟨b', f'⟩ := g'
  obtain rfl : b = b' := hb
  have := h b
  exact congrArg _ (Subsingleton.elim f f')

set_option backward.isDefEq.respectTransparency false in
/-- Let `d` evaluate an equivariant cocone `c` on the torsor presentation of a quotient stack, and
let `d'` be a second morphism to the same stack. If every value of the cocone has a unique
identification with every restriction of every value of `d'` over the same base, then the total
functors of `d` and `d'` are isomorphic over the identity of the slice. -/
theorem IsTorsorQuotientCoconeEvaluation.existsIso_of_unique_values {S : Scheme.{u}}
    {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {ρ : H ⟶ G} {X Z : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d d' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val}
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d)
    (hc : ∀ (t : (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) (j) (ξ : A.action.obj j)
        (f : (j.as.base).unop ⟶ t.base),
      Nonempty (Unique ((Z.val.map f.op.toLoc).toFunctor.obj
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber ⟶
          (show Z.val.obj ⟨j.as.base⟩ from (c.app j).toFunctor.obj ξ)))) :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ x, (Pseudofunctor.CoGrothendieck.forget Z.val).map (e.hom.app x) = 𝟙 x.base := by
  refine hd.existsIso ?_
  obtain ⟨χ, hb, ha, hm⟩ := hd
  let post := (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor ⋙ stackActionQuotientTotalMap H
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c)
  let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c
  let good (t : (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck)
      (w : ((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
        (yonedaGrp.map ρ)).action.Grothendieck) : Prop :=
    ∀ b : op t.base ⟶ w.base.base,
      Nonempty (Unique ((Z.val.map b.toLoc).toFunctor.obj
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber ⟶
          (show Z.val.obj ⟨w.base.base⟩ from w.fiber)))
  have hgood (t) (ξ : (A.restrictGroup (yonedaGrp.map ρ)).action.Grothendieck) :
      good t ((Pseudofunctor.Grothendieck.map α).obj ξ) := by
    intro b
    have h := hc t ⟨(Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj ξ.base⟩ ξ.fiber b.unop
    have he := CoherentGroupPresheafAction.restrictGroupHom_app_obj (yonedaGrp.map ρ) (A := A)
      (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c ⟨ξ.base⟩ ξ.fiber
    exact Eq.mpr (congrArg (fun w : Z.val.obj ⟨ξ.base.base⟩ =>
      Nonempty (Unique ((Z.val.map b.toLoc).toFunctor.obj
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber ⟶ w))) he) h
  have hu (t) (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base))
      (b : op t.base ⟶ ((post.obj t).fiber.val.obj l).base.base) :
      Nonempty (Unique ((Z.val.map b.toLoc).toFunctor.obj
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber ⟶
          (show Z.val.obj ⟨((post.obj t).fiber.val.obj l).base.base⟩ from
            ((post.obj t).fiber.val.obj l).fiber))) := by
    let u := (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor.obj t
    have he := congrArg (fun F => (F.toFunctor.obj u.fiber).val.obj l)
      (coherentEquivariantMapsFunctorMap_app H α (op ((torsorTotalSpace H).obj u.base)))
    have h : good t ((post.obj t).fiber.val.obj l) :=
      he ▸ hgood t (u.fiber.val.obj l)
    exact h b
  refine ⟨fun t l => ⟨(χ t l).base, (hu t l (χ t l).base).some.default⟩, hb, ?_, ?_⟩
  · intro t l l' a
    refine grothendieck_hom_eq_of_subsingleton _ _ ?_ fun b => ?_
    · have h := congrArg (fun g => Pseudofunctor.Grothendieck.Hom.base g) (ha t a)
      exact h
    · obtain ⟨h⟩ := hu t l' b
      exact h.instSubsingleton
  · intro t t' m l
    refine grothendieck_hom_eq_of_subsingleton _ _ ?_ fun b => ?_
    · have h := congrArg (fun g => Pseudofunctor.Grothendieck.Hom.base g) (hm m l)
      exact h
    · obtain ⟨h⟩ := hu t' _ b
      exact h.instSubsingleton

end HodgeAtoms.Stack
