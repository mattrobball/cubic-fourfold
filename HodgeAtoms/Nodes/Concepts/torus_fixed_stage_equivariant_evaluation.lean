module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivariant_evaluation.«exists»
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivariant_evaluation.unique
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

private theorem cast_strongTrans_eq_iff {B : Type*} [Bicategory B] {P Q F G : B ⥤ᵖ Cat}
    (hP : P = F) (hQ : Q = G) (t : P ⟶ Q) (s : F ⟶ G) : (hP ▸ hQ ▸ t = s) ↔ HEq t s := by
  subst hP hQ
  exact heq_iff_eq.symm

private theorem strongTrans_heq_of_components {B : Type*} [Bicategory B]
    {P Q F G : B ⥤ᵖ Cat} (hP : P = F) (hQ : Q = G) (t : P ⟶ Q) (s : F ⟶ G)
    (happ : ∀ a, HEq (t.app a) (s.app a))
    (hinv : ∀ {a b : B} (f : a ⟶ b) (x : P.obj a) (y : F.obj a), HEq x y →
      HEq ((t.naturality f).inv.toNatTrans.app x) ((s.naturality f).inv.toNatTrans.app y)) :
    HEq t s := by
  subst hP hQ
  apply heq_of_eq
  obtain ⟨app, nat, nn, ni, nc⟩ := t
  obtain ⟨app', nat', nn', ni', nc'⟩ := s
  have h : app = app' := funext fun a => eq_of_heq (happ a)
  subst h
  congr 1
  funext a b f
  apply Iso.ext
  have e : (nat f).inv = (nat' f).inv := by
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hinv f x x HEq.rfl)
  exact (Iso.inv_eq_inv _ _).1 e

private theorem strongTrans_components_of_heq {B : Type*} [Bicategory B]
    {P Q F G : B ⥤ᵖ Cat} (hP : P = F) (hQ : Q = G) (t : P ⟶ Q) (s : F ⟶ G) (h : HEq t s) :
    (∀ a, HEq (t.app a) (s.app a)) ∧
      ∀ {a b : B} (f : a ⟶ b) (x : P.obj a) (y : F.obj a), HEq x y →
        HEq ((t.naturality f).inv.toNatTrans.app x) ((s.naturality f).inv.toNatTrans.app y) := by
  subst hP hQ
  obtain rfl := eq_of_heq h
  refine ⟨fun _ => HEq.rfl, fun f x y hxy => ?_⟩
  obtain rfl := eq_of_heq hxy
  rfl

private theorem iso_hom_heq_of_inv_heq {D : Type*} [Category D] {a b a' b' : D} (i : a ≅ b)
    (j : a' ≅ b') (p : a = a') (q : b = b') (h : HEq i.inv j.inv) : HEq i.hom j.hom := by
  subst p q
  obtain rfl : i = j := Iso.ext ((Iso.inv_eq_inv _ _).1 (eq_of_heq h))
  rfl

private theorem naturality_hom_heq {B : Type*} [Bicategory B] {P Q : B ⥤ᵖ Cat}
    (γ α : P ⟶ Q) (happ : ∀ a, γ.app a = α.app a) {a b : B} (f : a ⟶ b) (x : P.obj a)
    (h : HEq ((γ.naturality f).inv.toNatTrans.app x) ((α.naturality f).inv.toNatTrans.app x)) :
    HEq ((γ.naturality f).hom.toNatTrans.app x) ((α.naturality f).hom.toNatTrans.app x) :=
  iso_hom_heq_of_inv_heq ((Cat.Hom.toNatIso (γ.naturality f)).app x)
    ((Cat.Hom.toNatIso (α.naturality f)).app x)
    (by change (γ.app b).toFunctor.obj _ = (α.app b).toFunctor.obj _; rw [happ])
    (by change _ = _; dsimp; rw [happ]) h

private theorem shrunkLift_restrict.{v₁, w₁} {C₁ C₂ : Cat.{u, w₁}} {K₁ K₂ : Type w₁}
    {E₁ E₂ : Type*} [Category.{v₁} K₁] [Category.{v₁} K₂] [Category E₁] [Category E₂] [LocallySmall.{u} K₁] [LocallySmall.{u} K₂]
    (a : C₁ ⟶ C₂) (h₁ : C₁ = Cat.of (ShrinkHoms K₁)) (h₂ : C₂ = Cat.of (ShrinkHoms K₂))
    (R : K₁ ⥤ K₂)
    (h : HEq a (((ShrinkHoms.equivalence.{u} K₁).inverse ⋙ R ⋙
      (ShrinkHoms.equivalence.{u} K₂).functor).toCatHom))
    (I₁ : K₁ ⥤ E₁) (I₂ : K₂ ⥤ E₂) (T : E₁ ⥤ E₂) (hR : R ⋙ I₂ = I₁ ⋙ T) :
    a.toFunctor ⋙ ((eqToHom h₂).toFunctor ⋙ (ShrinkHoms.equivalence.{u} K₂).inverse ⋙ I₂) =
      ((eqToHom h₁).toFunctor ⋙ (ShrinkHoms.equivalence.{u} K₁).inverse ⋙ I₁) ⋙ T := by
  subst h₁ h₂
  obtain rfl := eq_of_heq h
  have hshrink : (ShrinkHoms.equivalence.{u} K₂).functor ⋙
        (ShrinkHoms.equivalence.{u} K₂).inverse = 𝟭 K₂ :=
      CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
        simp only [CategoryTheory.Functor.comp_map, ShrinkHoms.equivalence,
          ShrinkHoms.functor, ShrinkHoms.inverse, CategoryTheory.Functor.id_map]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Stack.shrinkHoms_inverse_map_functor_map f)
  change ((ShrinkHoms.equivalence.{u} K₁).inverse ⋙ R) ⋙
      (((ShrinkHoms.equivalence.{u} K₂).functor ⋙ (ShrinkHoms.equivalence.{u} K₂).inverse) ⋙
        I₂) = ((ShrinkHoms.equivalence.{u} K₁).inverse ⋙ I₁) ⋙ T
  rw [hshrink, CategoryTheory.Functor.id_comp,
    CategoryTheory.Functor.assoc, hR]
  rfl

private theorem shrunkLift_identity {C₁ : Cat} {K E F : Type*} [Category K] [Category E]
    [Category F] [LocallySmall.{u} K] (h : C₁ = Cat.of (ShrinkHoms K)) (I : K ⥤ E)
    (ev : E ⥤ F) (Ev : K ⥤ F) (hI : I ⋙ ev = Ev) (l : C₁ ⥤ F)
    (hl : (eqToHom h.symm).toFunctor ⋙ l = (ShrinkHoms.equivalence.{u} K).inverse ⋙ Ev) :
    ((eqToHom h).toFunctor ⋙ (ShrinkHoms.equivalence.{u} K).inverse ⋙ I) ⋙ ev = l := by
  subst h
  change (ShrinkHoms.equivalence.{u} K).inverse ⋙ (I ⋙ ev) = l
  rw [hI, ← hl]
  rfl

variable {S : Scheme.{u}} {T : Grp (Over S)}
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The coherent lifts read off from the objects of a homotopy fixed stage. -/
private def stageLift (D : TorusFixedDiagram X A) (i : TorusReparametrizations T) (U : Over S) :
    (D.diagram.obj ⟨i⟩).val.obj ⟨op U⟩ ⥤
      (FixedLabels i.presheaf U ⥤ A.action.Grothendieck) :=
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  let E : (D.diagram.obj ⟨i⟩).val.obj ⟨op U⟩ ⥤
      ShrinkHoms (HomotopyFixedFiber i.overTarget A U) :=
    (eqToHom (D.fiber_eq i U)).toFunctor
  E ⋙ (ShrinkHoms.equivalence (HomotopyFixedFiber i.overTarget A U)).inverse ⋙
    HomotopyFixedFiber.inclusion i.overTarget A U

private theorem stageLift_forget (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (U : Over S) (z : (D.diagram.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (stageLift D i U).obj z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      fixedLabelsToAction i.overTarget U := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  exact Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const i.overTarget A U)
    ((ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A U)).inverse.obj
      ((eqToHom (D.fiber_eq i U)).toFunctor.obj z))

private theorem stageLift_identity (D : TorusFixedDiagram X A)
    (i : TorusReparametrizations T) (U : Over S) :
    stageLift D i U ⋙ (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity i.presheaf U) =
      ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor ⋙ actionFiberInclusion A U := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  exact shrunkLift_identity (D.fiber_eq i U) _ _ _
    (HomotopyFixedFiber.evaluate_eq_inclusion_comp i.overTarget A U).symm _ (D.evaluate i U)

private theorem stageLift_restrict (D : TorusFixedDiagram X A)
    (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U) :
    ((D.diagram.obj ⟨i⟩).val.map f.op.toLoc).toFunctor ⋙ stageLift D i V =
      stageLift D i U ⋙ (Functor.whiskeringLeft _ _ _).obj
        (changeFixedLabels (𝟙 i.presheaf) f) := by
  letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
  letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
  letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
  exact shrunkLift_restrict _ (D.fiber_eq i U) (D.fiber_eq i V) _ (D.restrict i f) _ _ _
    (HomotopyFixedFiber.restrict_comp_inclusion i.overTarget (𝟙 _) i.overTarget
      (Category.id_comp _) A f)

/-- Evaluation on a homotopy-fixed stage is equivariant. Its inverse comparison at a
group section is the fixing arrow of the lift, followed by the source unit comparison. -/
@[blueprint "torus_fixed_stage_equivariant_evaluation"]
theorem torusFixedStageEquivariantEvaluation (D : TorusFixedDiagram X A) (i : TorusReparametrizations T) :
    let Y := D.diagram.obj ⟨i⟩
    let B := trivialCoherentAction i.presheaf Y.val
    let C := A.restrictGroup i.overTarget
    let J := i.presheaf.singleObjSection.toFunctor.toPseudofunctor
    let ev := (stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i)
    ∃! α : B.action ⟶ C.action,
      let α₀ : Y.val ⟶ X.val := B.restrict ▸ C.restrict ▸ J.whiskerLeft α
      α₀ = ev ∧
      Stack.coherentActionUnderlyingMap i.source Y (B.restrictGroup i.presheafIso.inv)
        X (C.restrictGroup i.presheafIso.inv)
        (CoherentGroupPresheafAction.restrictGroupHom i.presheafIso.inv α) = D.stageToOriginalOver i ∧
      ∀ (U : Over S) (t : i.presheaf.obj (op U)) (x : Y.val.obj ⟨op U⟩),
        letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
          homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
        letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
          locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
        let lift := (HomotopyFixedFiber.inclusion i.overTarget A U).obj
          ((ShrinkHoms.equivalence _).inverse.obj ((eqToHom (D.fiber_eq i U)).toFunctor.obj x))
        let q := i.presheaf.singleObjSection.toFunctor.obj (op U)
        let g : q ⟶ q := ⟨𝟙 _, t⟩
        let q' : FixedLabels i.presheaf U := fixedLabelIdentity i.presheaf U
        let g' : q' ⟶ q' := fixedLabelLoop i.presheaf U t
        HEq (((α.naturality ⟨g⟩).inv.toNatTrans.app x) ≫
          (α.app ⟨q⟩).toFunctor.map ((Y.val.mapId ⟨op U⟩).hom.toNatTrans.app x))
          (lift.map g').fiber := by
  obtain ⟨Xv, Xp⟩ := X
  obtain ⟨act, hr⟩ := A
  cases hr
  intro Y B C J ev
  have hZ : ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (z : Y.val.obj a),
      ∃ h, (Y.val.mapComp f g).hom.toNatTrans.app z = eqToHom h := by
    intro a b c f g z
    obtain ⟨h, e⟩ := D.restrict_comp i f.as.unop g.as.unop
    exact ⟨_, (congrArg (fun k => k.toNatTrans.app z) e).trans (Cat.eqToHom_app _ _ h z)⟩
  obtain ⟨α, happ, -, hsec, hloop⟩ := exists_strongTrans_of_labelLifts i.overTarget
    (Z := Y.val) (act := act) ev (stageLift D i) (fun V => Xp.1 (op V))
    (stageLift_forget D i) (stageLift_identity D i) (fun f => stageLift_restrict D i f)
    (fun f x => D.evaluate_naturality i f x) hZ
  have hα₀ : HEq (J.whiskerLeft α) ev :=
    strongTrans_heq_of_components B.restrict C.restrict _ _
      (fun a => heq_of_eq (happ (i.presheaf.singleObjSection.toFunctor.obj a.as)))
      (fun f x y h => by
        obtain rfl := eq_of_heq h
        exact hsec f.as x)
  have hmapId : ∀ (U : Over S) (x : Y.val.obj ⟨op U⟩),
      ∃ h, (Y.val.mapId ⟨op U⟩).hom.toNatTrans.app x = eqToHom h := by
    intro U x
    obtain ⟨h, e⟩ := D.restrict_id i U
    exact ⟨_, (congrArg (fun k => k.toNatTrans.app x) e).trans (Cat.eqToHom_app _ _ h x)⟩
  refine ⟨α, ⟨(cast_strongTrans_eq_iff B.restrict C.restrict _ _).2 hα₀, ?_, ?_⟩, ?_⟩
  · rw [Stack.coherentActionUnderlyingMap_eq, TorusFixedDiagram.stageToOriginalOver_eq]
    refine congrArg (Stack.StackOver.ofSliceMap _ _ _ _) ?_
    refine (cast_strongTrans_eq_iff _ _ _ _).2 (HEq.trans ?_ hα₀)
    exact CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
      (A := B) (A' := C) i.presheafIso.inv α rfl HEq.rfl
  · intro U t x
    obtain ⟨h₀, e⟩ := hmapId U x
    change HEq (_ ≫ (α.app ⟨i.presheaf.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.map
      ((Y.val.mapId ⟨op U⟩).hom.toNatTrans.app x)) _
    rw [e, eqToHom_map]
    exact (comp_eqToHom_heq _ _).trans (hloop U t x)
  · rintro γ ⟨h₀, -, h₃⟩
    obtain ⟨happγ, hsecγ⟩ := strongTrans_components_of_heq B.restrict C.restrict _ _
      ((cast_strongTrans_eq_iff B.restrict C.restrict _ _).1 h₀)
    have happ' : ∀ a, γ.app a = α.app a := fun a =>
      (eq_of_heq (happγ ⟨a.as.base⟩)).trans (happ a.as).symm
    refine deloopedStrongTrans_ext i.presheaf γ α happ' (fun {U V} f x => ?_) (fun U t x => ?_)
    · exact naturality_hom_heq γ α happ' _ x
        ((hsecγ f.toLoc x x HEq.rfl).trans (hsec f x).symm)
    · refine naturality_hom_heq γ α happ' _ x ?_
      obtain ⟨h₁, e⟩ := hmapId U.unop x
      have h₄ := h₃ U.unop t x
      change HEq (_ ≫ (γ.app ⟨i.presheaf.singleObjSection.toFunctor.obj U⟩).toFunctor.map
        ((Y.val.mapId ⟨U⟩).hom.toNatTrans.app x)) _ at h₄
      erw [e, eqToHom_map] at h₄
      exact ((comp_eqToHom_heq _ _).symm.trans h₄).trans (hloop U.unop t x).symm

end HodgeAtoms
