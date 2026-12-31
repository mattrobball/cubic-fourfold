module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_pointed
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- A marked arrow of the evaluated family determines a unique fibre
arrow over a given map of pointed torsors. -/
theorem pointedTorsorSectionFill {S : Scheme.{u}} (G : Grp (Over S))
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
    ∀ (j : ∀ a, (V.ev a).obj (W.obj a).fiber ≅ J.obj (op (X a))),
      (∀ a, ∃ e, (j a).hom.base = eqToHom e) →
      ∀ {a b : D} (t : (W.obj a).base ⟶ (W.obj b).base),
      s.sec a ≫ ((torsorTotalSpace G).map t).hom = t.base ≫ s.sec b →
      ∀ (g : X a ⟶ X b), g.base = t.base →
      let Y := ((PointedTorsorFamily.Kd A).map t.op).toFunctor.obj (W.obj b).fiber
      ∃ θ : (V.ev b).obj (W.obj b).fiber ⟶ (V.ev a).obj Y,
        (∀ f : a ⟶ b, (W.map f).base = t → HEq (V.θ f (W.obj b).fiber) θ) ∧
        ∃! ξ : (W.obj a).fiber ⟶ Y,
          ((j b).hom ≫ J.map g.op ≫ (j a).inv) ≫ (V.ev a).map ξ = θ := by
  intro V X J j hj a b t ht g hg Y
  let P := Pseudofunctor.Grothendieck.forget A.action
  let U := (yonedaGrp.obj G).singleObjSection.toFunctor
  let m : unitLabel (s.sec b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map t)).obj (unitLabel (s.sec a)) :=
    ⟨U.map t.base.op, Discrete.eqToHom (by
      change (1 : (W.obj a).base.base ⟶ G.X) • (t.base ≫ s.sec b) =
        s.sec a ≫ ((torsorTotalSpace G).map t).hom
      rw [one_smul, ht])⟩
  let e := s.evaluation_ev_obj A hF b (W.obj b).fiber
  let d := s.evaluation_ev_obj A hF a Y
  let θ : (V.ev b).obj (W.obj b).fiber ⟶ (V.ev a).obj Y :=
    eqToHom e ≫ (W.obj b).fiber.val.map m ≫ eqToHom d.symm
  refine ⟨θ, ?_, V.fill a _ θ ?_⟩
  · intro f hf
    subst t
    exact heq_of_eq (s.evaluation_θ_eq hF f (W.obj b).fiber m)
  · obtain ⟨ea,ha⟩ := hj a
    obtain ⟨eb,hb⟩ := hj b
    have ha' : P.map (j a).inv = eqToHom ea.symm := by
      rw [← cancel_epi (P.map (j a).hom), ← P.map_comp, Iso.hom_inv_id, P.map_id,
        show P.map (j a).hom = _ from ha, eqToHom_trans, eqToHom_refl]
    have hjg := Functor.congr_hom (actionSectionFunctor_forget A hF) g.op
    have hvm := Functor.congr_hom (W.obj b).fiber.property m
    change P.map (J.map g.op) = _ ≫ U.map g.base.op ≫ _ at hjg
    change P.map ((W.obj b).fiber.val.map m) = _ ≫ U.map t.base.op ≫ _ at hvm
    unfold θ
    rw [P.map_comp, P.map_comp, P.map_comp, P.map_comp, ha', show P.map (j b).hom = _ from hb,
      eqToHom_map, eqToHom_map, hjg, hvm, hg]
    simp only [Category.assoc, eqToHom_trans]
    erw [← Category.assoc, eqToHom_trans]
    symm
    erw [← Category.assoc, eqToHom_trans]

end HodgeAtoms.Stack
