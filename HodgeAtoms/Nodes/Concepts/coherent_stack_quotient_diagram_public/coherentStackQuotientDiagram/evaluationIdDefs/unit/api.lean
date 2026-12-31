module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.helpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.lift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdTotalMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- Label-dropping functor written on components to match `IsTorsorQuotientCoconeEvaluationId`. -/
private noncomputable abbrev unitForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_id x
  map_comp f g :=
    (grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val).map_comp f g

/-- `grothendieckPrecomp` equals `unitForgetLabels`. -/
private theorem grothendieckPrecomp_eq_unitForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val = unitForgetLabels G Z := by
  apply CategoryTheory.Functor.hext
  · intro x; rfl
  · intro x y f; exact HEq.rfl

/-- Abstract evaluation body using `stackActionQuotientTotalMap` over an abstract presentation
functor. -/
private def evalUnitTotalPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Pstack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Pfun : Pstack.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : Pstack ⟶ Z.val) : Prop :=
  let post := Pfun ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : Pstack.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Pstack.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Pstack.CoGrothendieck) (l : points t), z t ⟶ F.obj ((post.obj t).fiber.val.obj l),
    (∀ (t : Pstack.CoGrothendieck) (l : points t),
      let y := post.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Pstack.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ F.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    (∀ {t t' : Pstack.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := (Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l
      reverse m ≫ χ t l ≫ F.map v = χ t' l')

/-- `IsTorsorQuotientCoconeEvaluationId` equals `evalUnitTotalPred` with `grothendieckPrecomp`. -/
private theorem evalId_eq_evalUnitTotalPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluationId G X Z A c d =
      evalUnitTotalPred G
        (stackActionQuotientSlicePresentation G X A).1
        (stackActionQuotientSlicePresentation G X A).2.val.functor
        (fun t => CategoryTheory.Functor.congr_obj
          (stackActionQuotientSlicePresentation G X A).2.property t)
        (grothendieckPrecomp
          (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
          Z.val)
        c d := by
  rw [grothendieckPrecomp_eq_unitForgetLabels G Z]
  unfold IsTorsorQuotientCoconeEvaluationId evalUnitTotalPred
  dsimp only

/-- Unpack `evalUnitTotalPred` at the identity map of an abstract presentation stack into a
Grothendieck-map evaluation family with `coGrothRevHom`. -/
private theorem unpack_evalUnitTotalPred_id {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Z : FppfSliceStack S)
    (Pfun : Z.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (F : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (hd : evalUnitTotalPred G Z.val Pfun hP F c (𝟙 Z.val)) :
    ∃ χ : ∀ (t : Z.val.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
        (⟨op t.base, t.fiber⟩ : Z.val.Grothendieck) ⟶
          F.obj ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)),
      (∀ (t : Z.val.CoGrothendieck)
          (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
        let y := Pfun.obj t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
      (∀ (t : Z.val.CoGrothendieck)
          {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)}
          (a : l ⟶ l'),
        χ t l ≫ F.map ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)) =
          χ t l') ∧
      (∀ {t t' : Z.val.CoGrothendieck} (m : t ⟶ t')
          (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
        let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
        coGrothRevHom Z.property.1 m ≫ χ t l ≫
          F.map ((Pseudofunctor.Grothendieck.map c).map (totalFiberApp G (Pfun.map m) l)) =
          χ t' l') := by
  let hobj (t : Z.val.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)) :
      F.obj (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.obj l) =
        F.obj ((Pseudofunctor.Grothendieck.map c).obj ((Pfun.obj t).fiber.val.obj l)) :=
    congrArg F.obj (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
  obtain ⟨χ₀, hb₀, ha₀, hm₀⟩ := hd
  refine ⟨fun t l => χ₀ t l ≫ eqToHom (hobj t l), ?_, ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ₀ t l) (hobj t l)).trans (hb₀ t l)
  · intro t l l' a
    have hmap := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l')
      (totalMap_obj_fiber_map_heq G c (Pfun.obj t) a)
    exact comp_conj_eqToHom_fwd (χ₀ t l) (χ₀ t l')
      (F.map (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.map a))
      (F.map ((Pseudofunctor.Grothendieck.map c).map ((Pfun.obj t).fiber.val.map a)))
      (hobj t l) (hobj t l') hmap (ha₀ t a)
  · intro t t' m l
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
    have hm_map := map_eqToHom_conj_of_heq F
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t') l')
      (totalMap_map_fiber_app_heq G c (Pfun.map m) l)
    have hrevEq : coGrothRevHom Z.property.1 m =
        ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).map m).base.op,
           fiber := groupoidInv (Z.property.1 (op t.base))
             ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).map m).fiber } :
          (⟨op t'.base, t'.fiber⟩ : Z.val.Grothendieck) ⟶ ⟨op t.base, t.fiber⟩) := by
      rw [coGrothRevHom_eq_mk]
      refine grothHom_ext rfl ?_
      have hfib_heq : ∀ {a b : Z.val.CoGrothendieck} {f g : a ⟶ b}, f = g → HEq f.fiber g.fiber := by
        rintro _ _ f _ rfl; exact HEq.rfl
      have hfib : ((Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)).map m).fiber = m.fiber :=
        eq_of_heq (hfib_heq (Pseudofunctor.CoGrothendieck.map_id_map m))
      exact heq_of_eq (congrArg (groupoidInv (Z.property.1 (op t.base))) hfib.symm)
    rw [hrevEq]
    exact morph_conj_eqToHom_fwd _ (χ₀ t l) (χ₀ t' l')
      (F.map ((Functor.Fiber.fiberInclusion.map
        ((stackActionQuotientTotalMap G c).map (Pfun.map m)).fiber).app l))
      (F.map ((Pseudofunctor.Grothendieck.map c).map (totalFiberApp G (Pfun.map m) l)))
      (hobj t l) (hobj t' l') hm_map (hm₀ m l)

/-- Any marked strict lift `N` of the trivial-torsor section evaluation agrees, over the base,
with the identity-label restriction `jA` of a cocone `qA` whose evaluation is the identity. -/
theorem IsTorsorQuotientCoconeEvaluationId.exists_unitLift_iso
    {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _
          (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _))
    (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
      (Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G))
    (mkIso : ∀ z : X.val.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).obj (N.pt z) ≅
        (actionSectionFunctor A X.property.1).obj (op z))
    (hmkIso : ∀ z : X.val.CoGrothendieck,
      (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (mkIso z).hom)
    (hN : ∀ {z z' : X.val.CoGrothendieck} (h : z ⟶ z'),
      ((mkIso z').hom ≫ (actionSectionFunctor A X.property.1).map h.op ≫ (mkIso z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).map (N.hom h) =
        ((trivialTorsorPointedFamily G).evaluation A X.property.1).θ h.base (N.pt z')) :
    let PA := stackActionQuotientSlicePresentation G X A
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    ∃ e : Pseudofunctor.CoGrothendieck.map jA ⋙ PA.2.val.functor ≅ N.functor,
      ∀ z : X.val.CoGrothendieck,
        ∃ h, (stackActionQuotientProjection G A).map (e.hom.app z) = eqToHom h := by
  intro PA jA
  let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
  let PAStack : FppfSliceStack S := ⟨PA.1, hPA⟩
  let qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) PAStack.val).action := qA
  let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
  have h1 : evalUnitTotalPred G (Z := PAStack) PA.1 PA.2.val.functor
      (fun t => CategoryTheory.Functor.congr_obj PA.2.property t)
      (grothendieckPrecomp K PA.1) qA' (𝟙 PA.1) := by
    rw [← evalId_eq_evalUnitTotalPred G (Z := PAStack) qA' (𝟙 PA.1)]
    exact hA
  obtain ⟨χ, hχ_base, hχ_label, hχ_morph⟩ := unpack_evalUnitTotalPred_id G PAStack
    PA.2.val.functor (fun t => CategoryTheory.Functor.congr_obj PA.2.property t)
    (grothendieckPrecomp K PA.1) qA' h1
  obtain ⟨eSec, heSec_base, heSec_nat⟩ := eval_actionSectionFunctor_iso G X.property.1 hPA.1 A qA'
  let Fq := Pseudofunctor.Grothendieck.map qA' ⋙ grothendieckPrecomp K PA.1
  have hFq_vert : ∀ {a b : A.action.Grothendieck} (g : a ⟶ b),
      (∃ h, g.base = eqToHom h) → ∃ h, (Fq.map g).base = eqToHom h := by
    rintro a b g ⟨h, hh⟩
    exact ⟨congrArg K.obj h, (congrArg K.map hh).trans (eqToHom_map K h)⟩
  exact unit_iso_from_eval G X.property.1 (fun _ _ => by rfl) PA.1 hPA.1 PA.2.val PA.2.property
    Fq hFq_vert jA eSec heSec_base heSec_nat χ hχ_base hχ_label hχ_morph N mkIso hmkIso hN

end HodgeAtoms.Stack
