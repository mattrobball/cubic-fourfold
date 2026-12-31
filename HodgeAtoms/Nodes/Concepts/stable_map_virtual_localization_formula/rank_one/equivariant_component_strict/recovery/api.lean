module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
import all HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {S : Scheme.{0}} {G : Grp (Over S)}

/-- The canonical recovery of a diagram is vertically isomorphic to its original labelling. -/
@[blueprint "HodgeAtoms.recoveryUnitIso"]
theorem recoveryUnitIso {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
    {D : Type 1} [Category.{0} D] (b : D ⥤ Over S)
    (e : Dᵒᵖ ⥤ A.action.Grothendieck)
    (h : e ⋙ Pseudofunctor.Grothendieck.forget A.action =
      b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor)
    (V : D ⥤ F.CoGrothendieck)
    (i : (coherentActionUnitLabelledDiagram A hF b e h).val ≅ V)
    (hi : ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z))
      (i.hom.app z)) :
    ∃ t : e ≅ coherentActionRecoveryFunctor A hF V,
      ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (b.obj z))))
        (t.hom.app (op z)) := by
  obtain ⟨a, rfl⟩ := A
  let A0 : CoherentGroupPresheafAction (yonedaGrp.obj G)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a) := ⟨a, rfl⟩
  let : ∀ b, IsGroupoid (a.obj b) := fun b => action_fiber_isGroupoid A0 hF b.as
  have key : ∀ {B₁ B₂ : Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
      (hbz : B₁ = B₂) (F₁ : a.obj ⟨B₁⟩),
      (⟨B₁, F₁⟩ : a.Grothendieck) =
        ⟨B₂, (eqToHom (congrArg (fun c => a.obj ⟨c⟩) hbz)).toFunctor.obj F₁⟩ := by
    intro B₁ B₂ hbz F₁
    cases hbz
    rfl
  have HL : ∀ (K : Dᵒᵖ ⥤ Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
      (hh : e ⋙ Pseudofunctor.Grothendieck.forget a = K) {x y : Dᵒᵖ} (w : x ⟶ y),
      (⟨K.map w, markedGrothendieckTransport e K hh w⟩ :
        (⟨K.obj x, (eqToHom (congrArg (fun c => a.obj ⟨c⟩)
          (Functor.congr_obj hh x))).toFunctor.obj (e.obj x).fiber⟩ : a.Grothendieck) ⟶
        ⟨K.obj y, (eqToHom (congrArg (fun c => a.obj ⟨c⟩)
          (Functor.congr_obj hh y))).toFunctor.obj (e.obj y).fiber⟩) =
      eqToHom (key (Functor.congr_obj hh x) (e.obj x).fiber).symm ≫ e.map w ≫
        eqToHom (key (Functor.congr_obj hh y) (e.obj y).fiber) := by
    intro K hh x y w
    cases hh
    change e.map w = 𝟙 _ ≫ e.map w ≫ 𝟙 _
    simp
  have hobj : ∀ z : D, e.obj (op z) =
      (coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
        (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val).obj (op z) :=
    fun z => key (Functor.congr_obj h (op z)) (e.obj (op z)).fiber
  have ht0 : ∃ t₀ : e ≅ coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
        (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val,
      ∀ z, (Pseudofunctor.Grothendieck.forget a).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (b.obj z))))
        (t₀.hom.app (op z)) := by
    refine ⟨NatIso.ofComponents (fun w => eqToIso (hobj w.unop)) ?_, ?_⟩
    · intro w w' f
      change e.map f ≫ eqToHom (hobj w'.unop) =
        eqToHom (hobj w.unop) ≫
          (coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
            (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val).map f
      have hHom : (coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
          (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val).map f =
          (⟨(b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).map f,
            markedGrothendieckTransport e
              (b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor) h f⟩ :
            (⟨(b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).obj w,
              (eqToHom (congrArg (fun c => a.obj ⟨c⟩)
                (Functor.congr_obj h w))).toFunctor.obj (e.obj w).fiber⟩ :
                a.Grothendieck) ⟶
            ⟨(b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor).obj w',
              (eqToHom (congrArg (fun c => a.obj ⟨c⟩)
                (Functor.congr_obj h w'))).toFunctor.obj (e.obj w').fiber⟩) := by
        refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
        have hinv : ((coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
              (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val).map f).fiber =
            inv (inv (((grothendieckLiftOverComposite a
              (yonedaGrp.obj G).singleObjSection.toFunctor b.op e h).val.map f).fiber)) :=
          rfl
        have hv := grothendieckLiftOverComposite_map_fiber (A := a)
          (yonedaGrp.obj G).singleObjSection.toFunctor b.op e h f
        have hv_eq : ((grothendieckLiftOverComposite a
            (yonedaGrp.obj G).singleObjSection.toFunctor b.op e h).val.map f).fiber =
            markedGrothendieckTransport e
              (b.op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor) h f :=
          eq_of_heq hv
        rw [hinv, IsIso.inv_inv, hv_eq]
        simp
      have hrec : (coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
          (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val).map f =
          eqToHom (hobj w.unop).symm ≫ e.map f ≫ eqToHom (hobj w'.unop) := by
        rw [hHom, HL _ h f]
      rw [hrec]
      simp [← Category.assoc, eqToHom_trans]
    · intro z
      show (Pseudofunctor.Grothendieck.forget a).IsHomLift _ (eqToHom (hobj z))
      exact CategoryTheory.IsHomLift.eqToHom_domain_lift_id (hobj z)
        (Functor.congr_obj h (op z))
  obtain ⟨t₀, ht0lift⟩ := ht0
  have : ∀ z, (Pseudofunctor.CoGrothendieck.forget
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a)).IsHomLift
      (𝟙 (b.obj z)) (i.hom.app z) := hi
  let hwiso : coherentActionRecoveryFunctor ⟨a, rfl⟩ hF V ≅
      coherentActionRecoveryFunctor ⟨a, rfl⟩ hF
        (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h).val :=
    { hom := Functor.whiskerRight (NatIso.op i.symm).inv
        (Stack.grothSectionFunctor a (yonedaGrp.obj G).singleObjSection.toFunctor)
      inv := Functor.whiskerRight (NatIso.op i.symm).hom
        (Stack.grothSectionFunctor a (yonedaGrp.obj G).singleObjSection.toFunctor)
      hom_inv_id := by
        apply NatTrans.ext
        funext w
        show (Stack.grothSectionFunctor a
              (yonedaGrp.obj G).singleObjSection.toFunctor).map
              ((NatIso.op i.symm).inv.app w) ≫
            (Stack.grothSectionFunctor a
              (yonedaGrp.obj G).singleObjSection.toFunctor).map
              ((NatIso.op i.symm).hom.app w) = _
        rw [← Functor.map_comp, ← NatTrans.comp_app, (NatIso.op i.symm).inv_hom_id]
        simp [coherentActionRecoveryFunctor]
      inv_hom_id := by
        apply NatTrans.ext
        funext w
        show (Stack.grothSectionFunctor a
              (yonedaGrp.obj G).singleObjSection.toFunctor).map
              ((NatIso.op i.symm).hom.app w) ≫
            (Stack.grothSectionFunctor a
              (yonedaGrp.obj G).singleObjSection.toFunctor).map
              ((NatIso.op i.symm).inv.app w) = _
        rw [← Functor.map_comp, ← NatTrans.comp_app, (NatIso.op i.symm).hom_inv_id]
        simp [coherentActionRecoveryFunctor] }
  have hwlift : ∀ z, (Pseudofunctor.Grothendieck.forget a).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (b.obj z))))
      (hwiso.inv.app (op z)) := by
    intro z
    have : (Pseudofunctor.CoGrothendieck.forget
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a)).IsHomLift
        (𝟙 (b.obj z)) (i.inv.app z) := by
      have h3 : i.hom.app z ≫ i.inv.app z = 𝟙 _ := by
        simp
      rw [← IsIso.inv_eq_of_hom_inv_id h3]
      infer_instance
    simp only [hwiso, CategoryTheory.Functor.whiskerRight_app]
    show (Pseudofunctor.Grothendieck.forget a).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (b.obj z))))
      ((Stack.grothSectionFunctor a
        (yonedaGrp.obj G).singleObjSection.toFunctor).map ((i.inv.app z).op))
    refine CategoryTheory.IsHomLift.of_fac' _ _ _ ?_ ?_ ?_
    · exact congrArg (fun U : Over S =>
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
        (CategoryTheory.IsHomLift.codomain_eq
          (Pseudofunctor.CoGrothendieck.forget
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a))
          (𝟙 (b.obj z)) (i.inv.app z))
    · exact congrArg (fun U : Over S =>
        (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
        (CategoryTheory.IsHomLift.domain_eq
          (Pseudofunctor.CoGrothendieck.forget
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a))
          (𝟙 (b.obj z)) (i.inv.app z))
    · have hfac := CategoryTheory.IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp a))
        (𝟙 (b.obj z)) (i.inv.app z)
      simp only [Pseudofunctor.CoGrothendieck.forget_map] at hfac
      show (yonedaGrp.obj G).singleObjSection.toFunctor.map
          ((i.inv.app z).base.op) = _
      rw [hfac]
      simp only [CategoryTheory.op_comp, CategoryTheory.op_id, eqToHom_trans, Category.id_comp]
      refine CategoryTheory.Grothendieck.ext _ _ ?_ ?_ <;> simp
      · exact Category.id_comp _
      · rfl
  refine ⟨t₀.trans hwiso.symm, fun z => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  have := ht0lift z
  have := hwlift z
  infer_instance

end HodgeAtoms
