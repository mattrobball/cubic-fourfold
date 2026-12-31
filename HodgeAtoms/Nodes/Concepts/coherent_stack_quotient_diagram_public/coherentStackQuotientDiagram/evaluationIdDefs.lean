module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_unique
import HodgeAtoms.Nodes.«def».stack_layer.torsor_evaluation_nat_iso
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.postcomp

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u

/-- Restricting a coherent action along the identity morphism of the represented group presheaf
gives the original action. -/
theorem CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id {S : Scheme.{u}}
    (G : Grp (Over S)) {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    A.restrictGroup (yonedaGrp.map (𝟙 G)) = A := by
  let ρ : yonedaGrp.obj G ⟶ yonedaGrp.obj G := yonedaGrp.map (𝟙 G)
  let forgetG : GrpCat.{u} ⥤ Cat.{u, 0} := forget₂ GrpCat MonCat ⋙ MonCat.toCat
  have hρ : ρ = 𝟙 (yonedaGrp.obj G) := CategoryTheory.Functor.map_id yonedaGrp G
  have hGmap :
      CategoryTheory.Grothendieck.map (Functor.whiskerRight ρ forgetG) =
        𝟭 (CategoryTheory.Grothendieck (yonedaGrp.obj G ⋙ forgetG)) := by
    rw [hρ, Functor.whiskerRight_id']
    exact CategoryTheory.Grothendieck.map_id_eq
  rcases A with ⟨action, restrict⟩
  have hact : CoherentGroupPresheafAction.action
      (CoherentGroupPresheafAction.restrictGroup ρ
        (CoherentGroupPresheafAction.mk action restrict)) = action := by
    dsimp only [CoherentGroupPresheafAction.restrictGroup]
    rw [hGmap]
    apply HodgeAtoms.locallyDiscrete_pseudofunctor_ext
    · rfl
    · intro a b f
      exact HEq.rfl
    · intro a
      exact heq_of_eq (congrArg Iso.hom
        (CategoryTheory.Pseudofunctor.toPseudofunctor_id_comp_mapId action a))
    · intro a b c f g
      exact heq_of_eq (congrArg Iso.hom
        (CategoryTheory.Pseudofunctor.toPseudofunctor_id_comp_mapComp action f g))
  have hEq : ∀ B : CoherentGroupPresheafAction (yonedaGrp.obj G) F,
      B.action = action → B = CoherentGroupPresheafAction.mk action restrict := by
    intro B hB
    rcases B with ⟨bact, brest⟩
    dsimp only at hB
    subst bact
    congr 1
  exact hEq _ hact

namespace Stack

/-- Restricting an equivariant map along the identity morphism of the represented group presheaf
is heterogeneously equal to the original map. -/
theorem restrictGroupHom_yonedaGrp_id_heq {S : Scheme.{u}} (G : Grp (Over S))
    {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F'}
    (c : A.action ⟶ A'.action) :
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 G))
      (A := A) (A' := A') c) c := by
  let ρ : yonedaGrp.obj G ⟶ yonedaGrp.obj G := yonedaGrp.map (𝟙 G)
  have hρ : ρ = 𝟙 (yonedaGrp.obj G) := CategoryTheory.Functor.map_id yonedaGrp G
  have hGmap :
      CategoryTheory.Grothendieck.map
          (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) =
        𝟭 (CategoryTheory.Grothendieck
          (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) := by
    rw [hρ, Functor.whiskerRight_id']
    exact CategoryTheory.Grothendieck.map_id_eq
  have hP0_obj : ∀ a : LocallyDiscrete (CategoryTheory.Grothendieck
        (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))),
      (CategoryTheory.Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.obj a = a := by
    intro a
    have hP0 : (CategoryTheory.Grothendieck.map
          (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor =
        (𝟭 (CategoryTheory.Grothendieck
          (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))).toPseudofunctor :=
      congrArg CategoryTheory.Functor.toPseudofunctor hGmap
    rw [hP0]
    simp only [CategoryTheory.Functor.toPseudofunctor_obj, Functor.id_obj]
  have functor_map_heq : ∀
      {F0 F1 : CategoryTheory.Grothendieck
          (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤
        CategoryTheory.Grothendieck
          (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
      (h : F0 = F1) {X Y : CategoryTheory.Grothendieck
          (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
      (g : X ⟶ Y), HEq (F0.map g) (F1.map g) := by
    intro F0 F1 h X Y g
    cases h
    exact HEq.rfl
  have hKmap_heq : ∀ {X Y : CategoryTheory.Grothendieck
        (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))} (g : X ⟶ Y),
      HEq ((CategoryTheory.Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g) g := by
    intro X Y g
    have h := functor_map_heq hGmap g
    simpa using h
  have hP0_map : ∀ {a b : LocallyDiscrete (CategoryTheory.Grothendieck
        (yonedaGrp.obj G ⋙ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))}
      (f : a ⟶ b),
      (CategoryTheory.Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.map f = f := by
    intro a b f
    rcases f with ⟨g⟩
    apply CategoryTheory.Discrete.ext
    exact eq_of_heq (hKmap_heq g)
  have hA : (A.restrictGroup ρ).action = A.action :=
    congrArg CoherentGroupPresheafAction.action
      (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G (F := F) A)
  have hA' : (A'.restrictGroup ρ).action = A'.action :=
    congrArg CoherentGroupPresheafAction.action
      (CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id G (F := F') A')
  apply HodgeAtoms.strongTrans_heq_of_components hA hA'
  · intro a
    rw [HodgeAtoms.CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
    show HEq (c.app ((CategoryTheory.Grothendieck.map
          (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
            (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.obj a)) (c.app a)
    rw [hP0_obj a]
  · intro a b f
    rw [HodgeAtoms.CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
    show HEq (c.naturality ((CategoryTheory.Grothendieck.map
          (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
            (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.map f)) (c.naturality f)
    rw [hP0_map f]


set_option backward.isDefEq.respectTransparency false in
/-- The evaluation predicate for the identity action quotient, with the label-forgetting functor
written directly without a group restriction. -/
private def isTorsorQuotientCoconeEvaluationBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (K : B.action.Grothendieck ⥤ Z.val.Grothendieck)
    (c : A.action ⟶ B.action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) : Prop := by
  let P := stackActionQuotientSlicePresentation G X A
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : P.1.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  let eval (t : P.1.CoGrothendieck) (l : points t) :=
    K.obj ((post.obj t).fiber.val.obj l)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : P.1.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  exact ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ eval t l,
    (∀ (t : P.1.CoGrothendieck) (l : points t), let y := post.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj P.2.property t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
    (∀ t {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ K.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l)
      reverse m ≫ χ t l ≫ K.map v = χ t' l'

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation predicate for the action quotient, on the quotient slice presentation of the
same group action, with no group restriction in the statement. -/
def IsTorsorQuotientCoconeEvaluationId {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) : Prop := by
  let trivial := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val
  let P := stackActionQuotientSlicePresentation G X A
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let forgetLabels (x : trivial.action.Grothendieck) : Z.val.Grothendieck :=
    ⟨x.base.base, x.fiber⟩
  let forgetArrow {x y : trivial.action.Grothendieck} (f : x ⟶ y) :
      forgetLabels x ⟶ forgetLabels y := ⟨f.base.base, f.fiber⟩
  let points (t : P.1.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  let eval (t : P.1.CoGrothendieck) (l : points t) :=
    forgetLabels ((post.obj t).fiber.val.obj l)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : P.1.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  exact ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ eval t l,
    (∀ (t : P.1.CoGrothendieck) (l : points t), let y := post.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj P.2.property t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
    (∀ t {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ forgetArrow ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l)
      reverse m ≫ χ t l ≫ forgetArrow v = χ t' l'

private theorem isTorsorQuotientCoconeEvaluationBody_congr {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S}
    {A0' A1' : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (hA0 : A0' = A1')
    {B0' B1' : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val}
    (hB0 : B0' = B1')
    {K0' : B0'.action.Grothendieck ⥤ Z.val.Grothendieck}
    {K1' : B1'.action.Grothendieck ⥤ Z.val.Grothendieck}
    (hK0 : HEq K0' K1')
    {c0' : A0'.action ⟶ B0'.action} {c1' : A1'.action ⟶ B1'.action}
    (hc0 : HEq c0' c1')
    {d0' : (stackActionQuotientSlicePresentation G X A0').1 ⟶ Z.val}
    {d1' : (stackActionQuotientSlicePresentation G X A1').1 ⟶ Z.val}
    (hd0 : HEq d0' d1') :
    isTorsorQuotientCoconeEvaluationBody G X Z A0' B0' K0' c0' d0' =
      isTorsorQuotientCoconeEvaluationBody G X Z A1' B1' K1' c1' d1' := by
  cases hA0
  cases hB0
  cases eq_of_heq hc0
  cases eq_of_heq hd0
  cases eq_of_heq hK0
  rfl

end Stack

end HodgeAtoms

end
