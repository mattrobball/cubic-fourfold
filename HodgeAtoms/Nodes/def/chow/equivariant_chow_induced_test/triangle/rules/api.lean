module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_cocone
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A comparison of cocones induces a vertical comparison of the labelled
charts after composition with the functor on total categories. -/
theorem markedChart_cocone_postcomp {C D : Type*} [Category* C] [Category* D]
    (K : D ⥤ C) {A : LocallyDiscrete D ⥤ᵖ Cat.{u,u+1}}
    {Z W : LocallyDiscrete C ⥤ᵖ Cat.{u,u+1}}
    (c : A ⟶ K.toPseudofunctor.comp Z) (e : Z ⟶ W)
    (c' : A ⟶ K.toPseudofunctor.comp W)
    (i : c ≫ K.toPseudofunctor.whiskerLeft e ≅ c') :
    ∃ τ : (Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp K Z) ⋙
        Pseudofunctor.Grothendieck.map e ≅
        Pseudofunctor.Grothendieck.map c' ⋙ grothendieckPrecomp K W,
      ∀ x, (τ.hom.app x).base = 𝟙 (K.obj x.base) := by
  obtain ⟨j, hj⟩ := grothendieck_map_iso i
  have h : Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e) ⋙
      grothendieckPrecomp K W =
      (Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp K Z) ⋙
        Pseudofunctor.Grothendieck.map e := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact grothendieckPrecomp_map_comp_whiskerLeft K c e f
  refine ⟨(eqToIso h).symm ≪≫ Functor.isoWhiskerRight j (grothendieckPrecomp K W), ?_⟩
  intro x
  change ((eqToIso h).inv.app x).base ≫ K.map (j.hom.app x).base = _
  rw [hj, eqToIso.inv, eqToHom_app]
  erw [eqToHom_refl, K.map_id, Category.comp_id]
  rfl

/-- Restricting the cocone acts on the split chart by applying the group
homomorphism to each arrow label, including the transport of the trivial action. -/
theorem markedChart_cocone_restrict {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    let g := Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let K := Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))
    let L := Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))
    let r := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c
    let e := congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val)
    Pseudofunctor.Grothendieck.map (r ≫ eqToHom e) ⋙ grothendieckPrecomp L Z.val =
      grothendieckPrecomp g A.action ⋙ Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp K Z.val := by
  intro g K L r e
  let BaseC := CategoryTheory.Grothendieck (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))
  have hstep :
      ∀ {F1 F2 : LocallyDiscrete BaseC ⥤ᵖ Cat.{u, u + 1}} (h : F1 = F2)
        (K0 : F1.Grothendieck ⥤ Z.val.Grothendieck)
        (K1 : F2.Grothendieck ⥤ Z.val.Grothendieck),
        (∀ x, (K0.obj x).base = x.base.base ∧ HEq (K0.obj x).fiber x.fiber) →
        (∀ x, (K1.obj x).base = x.base.base ∧ HEq (K1.obj x).fiber x.fiber) →
        (∀ {x y} (f : x ⟶ y), HEq (K0.map f).base f.base.base ∧ HEq (K0.map f).fiber f.fiber) →
        (∀ {x y} (f : x ⟶ y), HEq (K1.map f).base f.base.base ∧ HEq (K1.map f).fiber f.fiber) →
        HEq K0 K1 := by
    rintro F1 _ rfl K0 K1 ho0 ho1 hm0 hm1
    apply heq_of_eq
    apply CategoryTheory.Functor.hext
    · intro x
      exact Pseudofunctor.Grothendieck.ext
        ((ho0 x).1.trans (ho1 x).1.symm) ((ho0 x).2.trans (ho1 x).2.symm)
    · intro x y f
      have hx : K0.obj x = K1.obj x := Pseudofunctor.Grothendieck.ext
        ((ho0 x).1.trans (ho1 x).1.symm) ((ho0 x).2.trans (ho1 x).2.symm)
      have hy : K0.obj y = K1.obj y := Pseudofunctor.Grothendieck.ext
        ((ho0 y).1.trans (ho1 y).1.symm) ((ho0 y).2.trans (ho1 y).2.symm)
      have hhom : ∀ {X1 X2 Y1 Y2 : Z.val.Grothendieck} (hX : X1 = X2) (hY : Y1 = Y2)
          {f1 : X1 ⟶ Y1} {f2 : X2 ⟶ Y2},
          HEq f1.base f2.base → HEq f1.fiber f2.fiber → HEq f1 f2 := by
        rintro X1 _ Y1 _ rfl rfl ⟨b1, y1⟩ ⟨b2, y2⟩ hb hf
        apply heq_of_eq
        dsimp only at hb hf
        cases eq_of_heq hb
        cases eq_of_heq hf
        rfl
      exact hhom hx hy ((hm0 f).1.trans (hm1 f).1.symm) ((hm0 f).2.trans (hm1 f).2.symm)
  have tr {B B' : LocallyDiscrete BaseC ⥤ᵖ Cat.{u, u+1}} (w : B = B')
      (F : B.Grothendieck ⥤ Z.val.Grothendieck)
      (F' : B'.Grothendieck ⥤ Z.val.Grothendieck) (ht : HEq F F') :
      Pseudofunctor.Grothendieck.map (eqToHom w) ⋙ F' = F := by
    subst B'
    cases eq_of_heq ht
    rw [eqToHom_refl, Pseudofunctor.Grothendieck.map_id_eq, Functor.id_comp]
  let F := grothendieckPrecomp g (K.toPseudofunctor.comp Z.val) ⋙ grothendieckPrecomp K Z.val
  have ht := hstep e F (grothendieckPrecomp L Z.val)
    (fun _ => ⟨rfl, HEq.rfl⟩) (fun _ => ⟨rfl, HEq.rfl⟩)
    (fun _ => ⟨HEq.rfl, HEq.rfl⟩) (fun _ => ⟨HEq.rfl, HEq.rfl⟩)
  rw [Pseudofunctor.Grothendieck.map_comp_eq, Functor.assoc, tr e F _ ht]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end HodgeAtoms.Stack
