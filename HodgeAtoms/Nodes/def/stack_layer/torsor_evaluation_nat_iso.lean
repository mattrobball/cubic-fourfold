module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_nat_iso
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem eq_comp_eqToHom_of_heq {C : Type*} [Category C] {X Y Y' : C} {f : X ⟶ Y}
    {g : X ⟶ Y'} (h : HEq f g) (e : Y' = Y) : f = g ≫ eqToHom e := by
  subst e
  simpa using eq_of_heq h

section

variable {S : Scheme.{u}} {H : Grp (Over S)}
  {P Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj H) Z}
  (K : B.action.Grothendieck ⥤ Z.Grothendieck)
  (hK : K ⋙ Pseudofunctor.Grothendieck.forget Z = Pseudofunctor.Grothendieck.forget B.action ⋙
    Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H)))
  (post : P.CoGrothendieck ⥤ StackActionQuotientTotal H B)
  (hpost : ∀ t, (post.obj t).base.base = t.base)

/-- The evaluation of an equivariant map at the labelled points of its torsor. -/
private noncomputable def torsorEvaluation (t : P.CoGrothendieck) :
    SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base) ⥤ Z.Grothendieck :=
  (post.obj t).fiber.val ⋙ K

include hK in
set_option backward.isDefEq.respectTransparency false in
private lemma torsorEvaluation_forget (t : P.CoGrothendieck) :
    torsorEvaluation K post t ⋙ Pseudofunctor.Grothendieck.forget Z =
      Grothendieck.forget _ ⋙ Grothendieck.forget _ := by
  have h : (post.obj t).fiber.val ⋙ Pseudofunctor.Grothendieck.forget B.action =
    Grothendieck.forget _ := (post.obj t).fiber.2
  calc
    _ = (post.obj t).fiber.val ⋙ (K ⋙ Pseudofunctor.Grothendieck.forget Z) := rfl
    _ = (post.obj t).fiber.val ⋙ (Pseudofunctor.Grothendieck.forget B.action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))) := by rw [hK]
    _ = ((post.obj t).fiber.val ⋙ Pseudofunctor.Grothendieck.forget B.action) ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H)) := rfl
    _ = _ := by
      rw [h]
      rfl

include hK in
set_option backward.isDefEq.respectTransparency false in
private lemma isIso_base_map {t t' : P.CoGrothendieck} (m : t ⟶ t')
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)) :
    IsIso (K.map ((CategoryTheory.Functor.Fiber.fiberInclusion.map
      (post.map m).fiber).app l)).base := by
  let p := (Functor.whiskeringRight
    (SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)) _ _).obj
      (Pseudofunctor.Grothendieck.forget B.action)
  let N := CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber
  let b := Grothendieck.forget (schemeActionPoints H
    ((torsorTotalSpace H).obj (post.obj t).base).X ⋙ discreteCat.{u, u})
  have hN : p.IsHomLift (𝟙 b) N := (post.map m).fiber.2
  have hp : IsIso (p.map N) := by
    rw [IsHomLift.fac' p (𝟙 b) N]
    infer_instance
  have hN' : IsIso ((Pseudofunctor.Grothendieck.forget B.action).map (N.app l)) :=
    inferInstanceAs (IsIso ((p.map N).app l))
  have h : IsIso ((Pseudofunctor.Grothendieck.forget B.action ⋙
      Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).map (N.app l)) :=
    inferInstanceAs (IsIso ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).map
      ((Pseudofunctor.Grothendieck.forget B.action).map (N.app l))))
  rw [← hK] at h
  exact h

include hK hpost in
set_option backward.isDefEq.respectTransparency false in
/-- Let a stack `P` map to the quotient of a coherent action, over the slice. Two morphisms from
`P` to a stack `Z` that are identified, naturally, with one evaluation at the points of the
universal torsor have isomorphic total functors over the slice. -/
@[blueprint "torsor_evaluation_nat_iso"]
theorem torsorEvaluation_exists_natIso [Z.IsPrestack (Scheme.fppfTopology.over S)]
    [∀ V : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨V⟩)] (d d' : P ⟶ Z)
    (χ : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ : Z.Grothendieck) ⟶
          K.obj ((post.obj t).fiber.val.obj l))
    (χ' : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)),
      (⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t).base,
        ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber⟩ : Z.Grothendieck) ⟶
          K.obj ((post.obj t).fiber.val.obj l))
    (hb : ∀ (t : P.CoGrothendieck)
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)),
      HEq (χ t l).base
        ((show l.base.base.unop ⟶ ((torsorTotalSpace H).obj (post.obj t).base).X from
          l.fiber.down.as) ≫ (show QuotientStackObj H.X (Over.mk (𝟙 S)) (post.obj t).base.base from
            (post.obj t).base.fiber).π ≫ eqToHom (hpost t)).op)
    (hbase : ∀ t l, (χ' t l).base = (χ t l).base)
    (hχ : ∀ (t : P.CoGrothendieck)
      {l l' : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)} (a : l ⟶ l'),
      χ t l ≫ K.map ((post.obj t).fiber.val.map a) = χ t l')
    (hχ' : ∀ (t : P.CoGrothendieck)
      {l l' : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)} (a : l ⟶ l'),
      χ' t l ≫ K.map ((post.obj t).fiber.val.map a) = χ' t l')
    (hr : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)),
      (⟨((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d).map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ : Z.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩) ≫ χ t l ≫
        K.map ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
        χ t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (post.map m).base)).obj l))
    (hr' : ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t')
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)),
      (⟨((Pseudofunctor.CoGrothendieck.map d').map m).base.op,
          inv ((Pseudofunctor.CoGrothendieck.map d').map m).fiber⟩ :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d').obj t').fiber⟩ : Z.Grothendieck) ⟶
        ⟨op ((Pseudofunctor.CoGrothendieck.map d').obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d').obj t).fiber⟩) ≫ χ' t l ≫
        K.map ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l) =
        χ' t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (post.map m).base)).obj l)) :
    ∃ e : Pseudofunctor.CoGrothendieck.map d ≅ Pseudofunctor.CoGrothendieck.map d',
      ∀ t, (Pseudofunctor.CoGrothendieck.forget Z).map (e.hom.app t) = 𝟙 t.base := by
  have w (t : P.CoGrothendieck) := torsorEvaluation_forget K hK post t
  have hbχ (t : P.CoGrothendieck)
      (l : SchemeActionLabels H ((torsorTotalSpace H).obj (post.obj t).base)) : (χ t l).base =
      ((show l.base.base.unop ⟶ ((torsorTotalSpace H).obj (post.obj t).base).X from
        l.fiber.down.as) ≫ (show QuotientStackObj H.X (Over.mk (𝟙 S)) (post.obj t).base.base from
          (post.obj t).base.fiber).π ≫ eqToHom (hpost t)).op ≫ (eqToIso (w t)).inv.app l := by
    rw [eqToIso.inv, eqToHom_app]
    exact eq_comp_eqToHom_of_heq (hb t l) _
  have hcover (t : P.CoGrothendieck) := torsorLabels_mem_fppfTopology H
    (show QuotientStackObj H.X (Over.mk (𝟙 S)) (post.obj t).base.base from
      (post.obj t).base.fiber) (hpost t)
    (torsorEvaluation K post t ⋙ Pseudofunctor.Grothendieck.forget Z) (eqToIso (w t))
    (fun l => (χ t l).base) (hbχ t)
  have hover (t : P.CoGrothendieck) := torsorLabels_exists_comparison H
    (show QuotientStackObj H.X (Over.mk (𝟙 S)) (post.obj t).base.base from
      (post.obj t).base.fiber) (hpost t)
    (torsorEvaluation K post t ⋙ Pseudofunctor.Grothendieck.forget Z) (eqToIso (w t))
    (fun l => (χ t l).base) (hbχ t)
  exact prestack_cocone_exists_natIso (Scheme.fppfTopology.over S) d d' (torsorEvaluation K post)
    χ χ' hbase hχ hχ' hcover hover
    (fun m => (schemeActionLabelsMap H ((torsorTotalSpace H).map (post.map m).base)).obj)
    (fun m l => K.map ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l))
    (isIso_base_map K hK post) hr hr'

end

end HodgeAtoms.Stack
