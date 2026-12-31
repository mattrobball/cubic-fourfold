module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.quotient_intertwine

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Intertwining between cocones on different actions survives restriction
of the acting group. -/
theorem restrictGroupHom_intertwine_map {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G)
    {X Y Z W : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) W).action)
    (t : A.action ⟶ B.action) (e : Z ⟶ W)
    (h : Nonempty (t ≫ d ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e)) :
    let κ := eqToHom (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z))
    let κ₂ := eqToHom (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) W))
    Nonempty ((CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫ κ) ≫
          (CategoryTheory.Grothendieck.forget
            (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor.whiskerLeft e ≅
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t ≫
        CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := B)
          (A' := trivialCoherentAction (yonedaGrp.obj G) W) d ≫ κ₂) := by
  intro κ κ₂
  have core
      {D C E : Type (u + 1)} [Category.{u} D] [Category.{u} C] [Category.{u} E]
      (g : D ⥤ C) (qG : C ⥤ E) (qH : D ⥤ E) (hgq : g ⋙ qG = qH)
      {Z W : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}}
      {FA FB : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
      (c : FA ⟶ qG.toPseudofunctor.comp Z)
      (d : FB ⟶ qG.toPseudofunctor.comp W) (t : FA ⟶ FB) (e : Z ⟶ W)
      (hB : g.toPseudofunctor.comp (qG.toPseudofunctor.comp Z) = qH.toPseudofunctor.comp Z)
      (hD : g.toPseudofunctor.comp (qG.toPseudofunctor.comp W) = qH.toPseudofunctor.comp W)
      (α : t ≫ d ≅ c ≫ qG.toPseudofunctor.whiskerLeft e) :
      Nonempty ((g.toPseudofunctor.whiskerLeft c ≫ eqToHom hB) ≫
          qH.toPseudofunctor.whiskerLeft e ≅
        g.toPseudofunctor.whiskerLeft t ≫
          g.toPseudofunctor.whiskerLeft d ≫ eqToHom hD) := by
    subst hgq
    let P := g.toPseudofunctor
    let eG := qG.toPseudofunctor.whiskerLeft e
    let eH := (g ⋙ qG).toPseudofunctor.whiskerLeft e
    let κ := eqToHom hB
    have hwh : HEq (P.whiskerLeft eG) eH :=
      strongTrans_heq_of_components hB hD (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    have hComm : ∀ {F₁ F₂ G₁ G₂ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
        (hF : F₁ = F₂) (hG : G₁ = G₂) {u : F₁ ⟶ G₁} {v : F₂ ⟶ G₂} (_ : HEq u v),
        eqToHom hF ≫ v ≅ u ≫ eqToHom hG := by
      rintro F₁ F₂ G₁ G₂ rfl rfl u v huv
      obtain rfl := eq_of_heq huv
      exact Bicategory.leftUnitor u ≪≫ (Bicategory.rightUnitor u).symm
    have hIsoWhisker : P.whiskerLeft (c ≫ eG) ≅ P.whiskerLeft (t ≫ d) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun a => Pseudofunctor.StrongTrans.isoApp α.symm (P.obj a))
        (fun f => by
          simp only [Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom]
          exact α.inv.as.naturality (P.map f))
    exact ⟨Bicategory.associator (P.whiskerLeft c) κ eH ≪≫
      Bicategory.whiskerLeftIso (P.whiskerLeft c) (hComm hB hD hwh) ≪≫
      (Bicategory.associator (P.whiskerLeft c) (P.whiskerLeft eG) (eqToHom hD)).symm ≪≫
      Bicategory.whiskerRightIso
        ((P.whiskerLeftComp c eG).symm ≪≫ hIsoWhisker ≪≫ P.whiskerLeftComp t d) (eqToHom hD) ≪≫
      Bicategory.associator (P.whiskerLeft t) (P.whiskerLeft d) (eqToHom hD)⟩

  obtain ⟨α⟩ := h
  rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ) c,
    CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ) t,
    CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ) d]
  exact core
    (CategoryTheory.Grothendieck.map
      (Functor.whiskerRight (yonedaGrp.map ρ) (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H)))
    rfl c d t e
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z))
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) W))
    α

/-- An intertwining square between two cocones descends to the corresponding
maps on restricted quotient slices, with a comparison over the base. -/
theorem IsTorsorQuotientCoconeEvaluation.intertwine_map {S : Scheme.{u}}
    {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {ρ : H ⟶ G} {X Y Z W : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) W.val).action}
    {p : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val}
    {q : (stackActionQuotientSlicePresentation H Y (B.restrictGroup (yonedaGrp.map ρ))).1 ⟶ W.val}
    (hp : IsTorsorQuotientCoconeEvaluation ρ X Z A c p)
    (hq : IsTorsorQuotientCoconeEvaluation ρ Y W B d q)
    (t : A.action ⟶ B.action) (e : Z.val ⟶ W.val)
    (h : Nonempty (t ≫ d ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e)) :
    let l := stackActionQuotientSliceMap H X Y (A.restrictGroup (yonedaGrp.map ρ))
      (B.restrictGroup (yonedaGrp.map ρ))
      (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t)
    ∃ ε : Pseudofunctor.CoGrothendieck.map (l ≫ q) ≅ Pseudofunctor.CoGrothendieck.map (p ≫ e),
      ∀ x, (Pseudofunctor.CoGrothendieck.forget W.val).map (ε.hom.app x) = 𝟙 x.base := by
  rw [IsTorsorQuotientCoconeEvaluation.iff_restrictGroup] at hp hq
  obtain ⟨i⟩ := restrictGroupHom_intertwine_map ρ A c B d t e h
  have h₁ := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap H
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t) hq
  have h₂ := IsTorsorQuotientCoconeEvaluationId.postcomp H e i hp
  exact h₁.existsIso H h₂

end HodgeAtoms.Stack
