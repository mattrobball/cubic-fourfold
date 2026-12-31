module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Whiskering an intertwining isomorphism between strong transformations along a functor `g`
compatible with base projections `qG` and `qH` yields an intertwining isomorphism after
transporting along `hB`. -/
private theorem whiskerLeft_intertwine_iso
    {D C E : Type*} [Category* D] [Category* C] [Category* E]
    (g : D ⥤ C) (qG : C ⥤ E) (qH : D ⥤ E) (hgq : g ⋙ qG = qH)
    {Z : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}}
    {FA : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    (c : FA ⟶ qG.toPseudofunctor.comp Z)
    (t : FA ⟶ FA) (e : Z ⟶ Z)
    (hB : g.toPseudofunctor.comp (qG.toPseudofunctor.comp Z) = qH.toPseudofunctor.comp Z)
    (α : t ≫ c ≅ c ≫ qG.toPseudofunctor.whiskerLeft e) :
    Nonempty ((g.toPseudofunctor.whiskerLeft c ≫ eqToHom hB) ≫
        qH.toPseudofunctor.whiskerLeft e ≅
      g.toPseudofunctor.whiskerLeft t ≫
        g.toPseudofunctor.whiskerLeft c ≫ eqToHom hB) := by
  subst hgq
  let P := g.toPseudofunctor
  let eG := qG.toPseudofunctor.whiskerLeft e
  let eH := (g ⋙ qG).toPseudofunctor.whiskerLeft e
  let κ := eqToHom hB
  have hwh : HEq (P.whiskerLeft eG) eH :=
    strongTrans_heq_of_components hB hB (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  have hComm : ∀ {F₁ F₂ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
      (hF : F₁ = F₂) {u : F₁ ⟶ F₁} {v : F₂ ⟶ F₂} (_ : HEq u v),
      eqToHom hF ≫ v ≅ u ≫ eqToHom hF := by
    rintro F₁ F₂ rfl u v huv
    obtain rfl := eq_of_heq huv
    exact Bicategory.leftUnitor u ≪≫ (Bicategory.rightUnitor u).symm
  have hIsoWhisker : P.whiskerLeft (c ≫ eG) ≅ P.whiskerLeft (t ≫ c) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => Pseudofunctor.StrongTrans.isoApp α.symm (P.obj a))
      (fun f => by
        simp only [Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom]
        exact α.inv.as.naturality (P.map f))
  exact ⟨Bicategory.associator (P.whiskerLeft c) κ eH ≪≫
    Bicategory.whiskerLeftIso (P.whiskerLeft c) (hComm hB hwh) ≪≫
    (Bicategory.associator (P.whiskerLeft c) (P.whiskerLeft eG) κ).symm ≪≫
    Bicategory.whiskerRightIso
      ((P.whiskerLeftComp c eG).symm ≪≫ hIsoWhisker ≪≫ P.whiskerLeftComp t c) κ ≪≫
    Bicategory.associator (P.whiskerLeft t) (P.whiskerLeft c) κ⟩

/-- An action map that intertwines a cocone with an endomorphism of its target still does so after
restriction of the group along `ρ`. -/
theorem restrictGroupHom_whiskerLeft_iso_of_nonempty {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G)
    {X Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z).action)
    (t : A.action ⟶ A.action) (e : Z ⟶ Z)
    (h : Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
      (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft e)) :
    let κ := eqToHom (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z))
    Nonempty ((CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
        (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫ κ) ≫
          (CategoryTheory.Grothendieck.forget
            (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor.whiskerLeft e ≅
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := A) t ≫
        CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
          (A' := trivialCoherentAction (yonedaGrp.obj G) Z) c ≫ κ) := by
  intro κ
  obtain ⟨α⟩ := h
  rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ) c,
    CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ) t]
  exact whiskerLeft_intertwine_iso
    (CategoryTheory.Grothendieck.map
      (Functor.whiskerRight (yonedaGrp.map ρ) (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
    (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H)))
    rfl c t e
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z))
    α

end HodgeAtoms.Stack
