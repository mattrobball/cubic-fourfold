module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- An arrow over an isomorphism in a Grothendieck construction with groupoid
fibres is invertible. -/
theorem mixedSectionArrowIso {B : Type*} [Category B] {A : LocallyDiscrete B ⥤ᵖ Cat}
    (h : ∀ b, IsGroupoid (A.obj b)) {x y : A.Grothendieck} (f : x ⟶ y) (hf : IsIso f.base) :
    IsIso f := by
  let t := inv f.base
  let a := (A.mapComp f.base.toLoc t.toLoc).hom.toNatTrans.app x.fiber ≫
    (A.map t.toLoc).toFunctor.map f.fiber
  have ha : IsIso a := by
    have : IsGroupoid (A.obj ⟨x.base⟩) := h _
    infer_instance
  have e : f.base ≫ t = 𝟙 _ := IsIso.hom_inv_id _
  let g : y ⟶ x := ⟨t, inv a ≫ eqToHom (congrArg
    (fun m : x.base ⟶ x.base => (A.map m.toLoc).toFunctor.obj x.fiber) e) ≫ (A.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber⟩
  have fg : f ≫ g = 𝟙 x := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ e ?_
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, g]
    rw [← Category.assoc _ _ (inv a ≫ _)]
    erw [IsIso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  refine ⟨g,fg,?_⟩
  have : IsGroupoid (A.obj ⟨y.base⟩) := h _
  apply groth_cancel f _ _ (IsIso.inv_hom_id f.base)
  rw [← Category.assoc, fg, Category.id_comp, Category.comp_id]

/-- The section functor sends vertical arrows to arrows with the identity label. -/
theorem mixedSectionArrowBase {C D E B : Type*} [Category C] [Category D] [Category E] [Category B]
    (p : C ⥤ B) (U : Cᵒᵖ ⥤ D) (q : D ⥤ E) (L : Bᵒᵖ ⥤ E) (h : U ⋙ q = p.op ⋙ L)
    {x y : C} {b : B} (f : x ⟶ y) (hf : p.IsHomLift (𝟙 b) f) :
    ∃ e, q.map (U.map f.op) = eqToHom e := by
  change ∃ e, (U ⋙ q).map f.op = eqToHom e
  rw [h]
  have h1 : ∃ e, p.map f = eqToHom e := by
    rw [IsHomLift.fac' p (𝟙 b) f, Category.id_comp, eqToHom_trans]
    exact ⟨_,rfl⟩
  obtain ⟨e,he⟩ := h1
  change ∃ _, L.map (p.map f).op = _
  rw [he, eqToHom_op, eqToHom_map]
  exact ⟨_,rfl⟩

/-- A natural transformation with prescribed invertible labels between
unit-labelled diagrams induces a labelled isomorphism on the two section diagrams. -/
theorem mixedLabelledTransport {C D : Type*} [Category* C] [Category* D]
    {G : Cᵒᵖ ⥤ GrpCat} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (A : CoherentGroupPresheafAction G F) (hF : ∀ x : Cᵒᵖ, IsGroupoid (F.obj ⟨x⟩))
    (b : D ⥤ C) (point moved : D ⥤ F.CoGrothendieck)
    (e₁ e₂ : Dᵒᵖ ⥤ A.action.Grothendieck)
    (h₁ : e₁ ⋙ Pseudofunctor.Grothendieck.forget A.action = b.op ⋙ G.singleObjSection.toFunctor)
    (h₂ : e₂ ⋙ Pseudofunctor.Grothendieck.forget A.action = b.op ⋙ G.singleObjSection.toFunctor)
    (i₁ : (coherentActionUnitLabelledDiagram A hF b e₁ h₁).val ≅ point)
    (i₂ : (coherentActionUnitLabelledDiagram A hF b e₂ h₂).val ≅ moved)
    (u : e₁ ⟶ e₂)
    (hu : ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z)) (i₁.hom.app z))
    (hv : ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z)) (i₂.hom.app z))
    (g : ∀ z, G.obj (op (b.obj z)))
    (hg : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).map (u.app (op z)) ≫
      eqToHom (Functor.congr_obj h₂ (op z)) =
      eqToHom (Functor.congr_obj h₁ (op z)) ≫ Stack.singleObjSectionLabel _ (g z)) :
    let U := actionSectionFunctor A hF
    let q := Pseudofunctor.Grothendieck.forget A.action
    ∃ δ : point.op ⋙ U ≅ moved.op ⋙ U, ∀ z,
      ∃ e e', q.map (δ.hom.app (op z)) =
        eqToHom e ≫ Stack.singleObjSectionLabel _ (g z) ≫ eqToHom e' := by
  intro U q
  let p := Pseudofunctor.CoGrothendieck.forget F
  have lab (z : D) : q.map (u.app (op z)) = eqToHom (Functor.congr_obj h₁ (op z)) ≫
      Stack.singleObjSectionLabel _ (g z) ≫ eqToHom (Functor.congr_obj h₂ (op z)).symm := by
    apply (cancel_mono (eqToHom (Functor.congr_obj h₂ (op z)))).mp
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hg z
  have hi (z : Dᵒᵖ) : IsIso (u.app z) := by
    apply mixedSectionArrowIso (fun b => action_fiber_isGroupoid A hF b.as)
    change IsIso (q.map (u.app (op z.unop)))
    rw [lab]
    have : IsIso (Stack.singleObjSectionLabel (P := G) (b.op.obj (op z.unop)) (g z.unop)) :=
      Stack.isIso_singleObjSectionLabel _ _
    infer_instance
  have : IsIso u := NatIso.isIso_of_isIso_app _
  let a := Functor.isoWhiskerRight (NatIso.op i₁) U
  let b' := Functor.isoWhiskerRight (NatIso.op i₂).symm U
  let d₁ := unitLabelledDiagram_actionSection A hF b e₁ h₁
  let d₂ := unitLabelledDiagram_actionSection A hF b e₂ h₂
  refine ⟨a ≪≫ eqToIso d₁ ≪≫ asIso u ≪≫ eqToIso d₂.symm ≪≫ b', fun z => ?_⟩
  simp only [Iso.trans_hom, NatTrans.comp_app, asIso_hom]
  have H := actionSectionFunctor_forget A hF
  have hv' : p.IsHomLift (𝟙 (b.obj z)) (i₂.inv.app z) := by
    have : p.IsHomLift (𝟙 (b.obj z)) (i₂.app z).hom := hv z
    exact IsHomLift.lift_id_inv p _ (i₂.app z)
  have hleft : ∃ e, q.map (a.hom.app (op z)) = eqToHom e :=
    mixedSectionArrowBase p U q _ H _ (hu z)
  have hright : ∃ e, q.map (b'.hom.app (op z)) = eqToHom e :=
    mixedSectionArrowBase p U q _ H _ hv'
  obtain ⟨el,hl⟩ := hleft
  obtain ⟨er,hr⟩ := hright
  rw [q.map_comp, q.map_comp, q.map_comp, q.map_comp, hl, hr, lab]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map, Category.assoc]
  refine ⟨el.trans ((congrArg q.obj (Functor.congr_obj d₁ (op z))).trans (Functor.congr_obj h₁ (op z))),
    (Functor.congr_obj h₂ (op z)).symm.trans ((congrArg q.obj (Functor.congr_obj d₂.symm (op z))).trans er), ?_⟩
  simp only [eqToHom_trans_assoc, eqToHom_trans]
  rfl

end HodgeAtoms
