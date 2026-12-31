module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_action_lift
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- Evaluating a quotient diagram at compatible torsor sections gives an
ordinary family over the same tests, with the arrow comparison at each section. -/
theorem pointedTorsorSectionTotal {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : PointedTorsorFamily (G := G) (W ⋙ Pseudofunctor.CoGrothendieck.forget _)) :
    let V := s.evaluation A hF
    let X (a : D) : F.CoGrothendieck :=
      ⟨(W.obj a).base.base, coherentEquivariantMap_at G A
        ((torsorTotalSpace G).obj (W.obj a).base) _ (s.sec a) (W.obj a).fiber⟩
    let J := actionSectionFunctor A hF
    ∃ (L : D ⥤ F.CoGrothendieck) (h : ∀ a, L.obj a = X a)
      (j : ∀ a, (V.ev a).obj (W.obj a).fiber ≅ J.obj (op (X a))),
      (∀ a, ∃ e, (j a).hom.base = eqToHom e) ∧
      ∀ {a b} (f : a ⟶ b),
        let g := eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)
        g.base = (W.map f).base.base ∧
        (j b).hom ≫ J.map g.op ≫ (j a).inv ≫ (V.ev a).map (W.map f).fiber =
          V.θ f (W.obj b).fiber := by
  intro V X J
  let K := PointedTorsorFamily.Kd A
  have hK : ∀ c, IsGroupoid (K.obj c) := fun _ => coherentEquivariantMapFibreGroupoid G A hF _
  let R := (W ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ Pseudofunctor.CoGrothendieck.forget _
  let P := Pseudofunctor.Grothendieck.forget A.action
  let U := (yonedaGrp.obj G).singleObjSection.toFunctor
  have hj (a : D) : ∃ j : (V.ev a).obj (W.obj a).fiber ≅ J.obj (op (X a)),
      ∃ e, j.hom.base = eqToHom e := by
    unfold V
    rw [s.evaluation_ev_obj]
    have e := Functor.congr_obj (W.obj a).fiber.property (unitLabel (s.sec a))
    have e' := (congrArg (fun b => A.action.obj ⟨b⟩) e).trans
      (congrArg (fun (L : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) =>
        L.obj ⟨op (R.obj a)⟩) A.restrict)
    obtain ⟨j, hj⟩ := (nonempty_fiberIso_iff_actionSectionFunctor A hF _ _
      (X a).fiber e e').mp ⟨Iso.refl _⟩
    exact ⟨j, _, hj⟩
  choose j hj using hj
  obtain ⟨T,i,hi,hm⟩ := StrictEvaluation.sectionFunctorOfTotal (K := K) W V hK
  have ht {a b : D} (f : a ⟶ b) : P.IsHomLift (U.map (R.map f).op) (T.map f.op) := by
    let m := (V.ev a).map (W.map f).fiber
    have hv : P.IsHomLift (𝟙 (U.obj (op (R.obj a)))) m :=
      s.evaluation_ev_lift A hF a (W.map f).fiber
    have hu : P.IsHomLift (U.map (R.map f).op) (V.θ f (W.obj b).fiber) :=
      s.evaluation_θ_lift A hF f _
    have hv' : P.IsHomLift (𝟙 (U.obj (op (R.obj a)))) (inv m) :=
      @IsHomLift.inv_lift_inv _ _ _ _ P _ _ _ _ (Iso.refl _) (asIso m) hv
    have eq : T.map f.op = (i b).hom ≫ (V.θ f (W.obj b).fiber ≫ inv m) ≫ (i a).inv := by
      apply (cancel_mono ((i a).hom ≫ m)).mp
      simpa [Category.assoc] using hm f
    obtain ⟨ea,ha⟩ := hi a
    obtain ⟨eb,hb⟩ := hi b
    have hai : (i a).inv = eqToHom ea.symm := by
      rw [← cancel_epi (i a).hom, Iso.hom_inv_id, ha, eqToHom_trans, eqToHom_refl]
    rw [eq,hb,hai]
    exact IsHomLift.comp_eqToHom_lift _ _ _ _
  obtain ⟨L,h,hl⟩ := actionSectionFunctor_lift A hF R (fun a => (X a).fiber)
    T (fun a => i a ≪≫ j a) (by
      intro a
      obtain ⟨e,he⟩ := hi a
      obtain ⟨d,hd⟩ := hj a
      refine ⟨(congrArg P.obj e).trans d, ?_⟩
      change P.map ((i a).hom ≫ (j a).hom) = _
      rw [P.map_comp,he,eqToHom_map,show P.map (j a).hom = _ from hd,eqToHom_trans]) ht
  refine ⟨L,h,j,hj,?_⟩
  intro a b f
  refine ⟨(hl f).1, ?_⟩
  dsimp only [J]
  rw [(hl f).2]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hm, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
