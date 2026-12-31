module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward

@[expose] public noncomputable section

universe u v w ux vx ud vd

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For any functor `Q`, additive representatives of maps between its images which
extend the quotient pushforwards. In the derived application, `Q` is the localization
at quasi-isomorphisms. -/
@[blueprint "derived_picard_map_assignment"]
def IsDerivedPicardAssignment {X : Type ux} {D : Type ud} [Category.{vx} X] [Category.{vd} D]
    (trunc : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})) (Q : X ⥤ D)
    (H : X → PicardStackDiagram Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (map : PicardStackDiagram.LocalizedMaps H h Q.obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)) : Prop :=
  (∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
    ⟨PicardStackDiagram.ofArrow J (trunc.obj K), quotientPicardRestriction J (trunc.obj K)⟩) ∧
  (∀ {K L : X} (f : K ⟶ L),
    let d := trunc.obj K
    let e := trunc.obj L
    ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e),
      IsAdditiveQuotientPushforward J (d := d) (e := e) (trunc.map f) g ∧ HEq (chain f) g) ∧
  PicardStackDiagram.IsLocalizedAssignment H h Q map chain

end HodgeAtoms.Stack
