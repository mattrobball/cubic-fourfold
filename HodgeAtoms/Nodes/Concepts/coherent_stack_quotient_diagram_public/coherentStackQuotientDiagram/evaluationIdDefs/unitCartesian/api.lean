module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdTotalMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianAction.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianGroth

/-! # Identifying the unit map of an identity evaluation with a marked strict unit lift

Converts `IsTorsorQuotientCoconeEvaluationId` at `d = 𝟙 PA.1` into Grothendieck-valued evaluation
arrows over opaque presentation and label-forgetting functors, then invokes
`exists_unitLift_iso_of_grothChi`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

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

private theorem grothendieckPrecomp_eq_unitForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Z : FppfSliceStack S) :
    grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
      Z.val = unitForgetLabels G Z := by
  apply CategoryTheory.Functor.hext
  · intro _; rfl
  · intro _ _ _; exact HEq.rfl

private def evalTotalIdPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Z : FppfSliceStack S)
    (Pfun : Z.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (K : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action) : Prop :=
  let post := Pfun ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map (𝟙 Z.val)
  let z (t : Z.val.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : Z.val.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : Z.val.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  ∃ χ : ∀ (t : Z.val.CoGrothendieck) (l : points t), z t ⟶ K.obj ((post.obj t).fiber.val.obj l),
    (∀ (t : Z.val.CoGrothendieck) (l : points t),
      let y := post.obj t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (hP t)).op) ∧
    (∀ (t : Z.val.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ K.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    (∀ {t t' : Z.val.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := (Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l
      reverse m ≫ χ t l ≫ K.map v = χ t' l')

private theorem evalId_eq_evalTotalIdPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G)
      (stackActionQuotientSlicePresentation G X A).1).action) :
    let PA := stackActionQuotientSlicePresentation G X A
    let Z : FppfSliceStack S := ⟨PA.1, stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property⟩
    IsTorsorQuotientCoconeEvaluationId G X Z A c (𝟙 PA.1) =
      evalTotalIdPred G Z PA.2.val.functor (fun t => Functor.congr_obj PA.2.property t)
        (grothendieckPrecomp
          (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
          Z.val)
        c := by
  intro PA Z
  rw [grothendieckPrecomp_eq_unitForgetLabels G Z]
  unfold IsTorsorQuotientCoconeEvaluationId evalTotalIdPred
  dsimp only

private theorem evalGrothChi_of_evalTotalIdPred {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Z : FppfSliceStack S)
    (Pfun : Z.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hP : ∀ t, (Pfun.obj t).base.base = t.base)
    (K : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action.Grothendieck ⥤
      Z.val.Grothendieck)
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (hd : evalTotalIdPred G Z Pfun hP K c) :
    ∃ χ' : ∀ (t : Z.val.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
      (⟨op t.base, t.fiber⟩ : Z.val.Grothendieck) ⟶
        (Pseudofunctor.Grothendieck.map c ⋙ K).obj ((Pfun.obj t).fiber.val.obj l),
      (∀ (t : Z.val.CoGrothendieck)
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
        HEq (χ' t l).base (l.fiber.down.as ≫ (Pfun.obj t).base.fiber.π ≫
          eqToHom (hP t)).op) ∧
      (∀ (t : Z.val.CoGrothendieck)
        {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)}
        (a : l ⟶ l'),
        χ' t l ≫ (Pseudofunctor.Grothendieck.map c ⋙ K).map ((Pfun.obj t).fiber.val.map a) =
          χ' t l') ∧
      (∀ {t t' : Z.val.CoGrothendieck} (m : t ⟶ t')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)),
        coGrothRev Z.property.1 m ≫ χ' t l ≫
          (Pseudofunctor.Grothendieck.map c ⋙ K).map
            ((Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l) =
          χ' t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l)) := by
  let hobj (t : Z.val.CoGrothendieck)
      (l : SchemeActionLabels G ((torsorTotalSpace G).obj (Pfun.obj t).base)) :
      K.obj (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.obj l) =
        (Pseudofunctor.Grothendieck.map c ⋙ K).obj ((Pfun.obj t).fiber.val.obj l) :=
    congrArg K.obj (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
  obtain ⟨χ, hb, ha, hm⟩ := hd
  refine ⟨fun t l => χ t l ≫ eqToHom (hobj t l), ?_, ?_, ?_⟩
  · intro t l
    exact (groth_comp_eqToHom_base_heq (χ t l) (hobj t l)).trans (hb t l)
  · intro t l l' a
    have hmap := map_eqToHom_conj_of_heq K
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l')
      (totalMap_obj_fiber_map_heq G c (Pfun.obj t) a)
    exact comp_conj_eqToHom_fwd (χ t l) (χ t l')
      (K.map (((stackActionQuotientTotalMap G c).obj (Pfun.obj t)).fiber.val.map a))
      ((Pseudofunctor.Grothendieck.map c ⋙ K).map ((Pfun.obj t).fiber.val.map a))
      (hobj t l) (hobj t l') hmap (ha t a)
  · intro t t' m l
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Pfun.map m).base)).obj l
    have hm_map := map_eqToHom_conj_of_heq K
      (totalMap_obj_fiber_obj G c (Pfun.obj t) l)
      (totalMap_obj_fiber_obj G c (Pfun.obj t') l')
      (totalMap_map_fiber_app_heq G c (Pfun.map m) l)
    rw [← coGrothRev_map_id Z.property.1 m]
    exact morph_conj_eqToHom_fwd _ (χ t l) (χ t' l')
      (K.map ((Functor.Fiber.fiberInclusion.map
        ((stackActionQuotientTotalMap G c).map (Pfun.map m)).fiber).app l))
      ((Pseudofunctor.Grothendieck.map c ⋙ K).map
        ((Functor.Fiber.fiberInclusion.map (Pfun.map m).fiber).app l))
      (hobj t l) (hobj t' l') hm_map (hm m l)

private theorem eq_mp_eq_cast_any {α : Type*} {H : α → α → Type*}
    {a₁ a₂ b₁ b₂ : α} (h₁ : a₁ = a₂) (h₂ h₂' : b₁ = b₂) (x : H a₁ b₁) :
    Eq.mp (congrArg₂ H h₁ h₂) x = h₁ ▸ h₂' ▸ x := by
  subst h₁ h₂; rfl

private theorem jA_eq_triv_cast {S : Scheme.{u}} (G : Grp (Over S))
    {F P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (q : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action) :
    Eq.mp (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
      A.restrict (identityLabelProjection G P))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q) =
    A.restrict ▸ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft q :=
  @eq_mp_eq_cast_any _ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
    _ _ _ _ A.restrict (identityLabelProjection G P)
    (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).restrict _

private theorem transport_iso_right {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G₁ G₂ : C ⥤ D} {P : D ⥤ E} (h : G₁ = G₂)
    (hres : ∃ θ : F ≅ G₁, ∀ z, ∃ e, P.map (θ.hom.app z) = eqToHom e) :
    ∃ θ : F ≅ G₂, ∀ z, ∃ e, P.map (θ.hom.app z) = eqToHom e := by
  subst h; exact hres

private theorem unitLift_iso_of_evalTotalId
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (Z : FppfSliceStack S)
    (E : Z.val.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hE : E.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget Z.val)
    (qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (hd : evalTotalIdPred G Z E.functor (fun t => Functor.congr_obj hE t)
      (grothendieckPrecomp
        (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
        Z.val)
      qA')
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ_proj : ∀ z, (stackActionQuotientProjection G A).obj (Φ.obj z) = z.base)
    (l₀ : ∀ z, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
    (hl₀_π : ∀ z {y : StackActionQuotientTotal G A} (ε : y ≅ Φ.obj z) {U : Over S}
      (b : y.base.base = U),
      let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)
      HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
        ((ε.inv.base.base ≫ eqToHom b).op))
    (mk : ∀ z, (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A X.property.1).obj (op z))
    (hmk_base : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hmk_nat : ∀ {x x' : X.val.CoGrothendieck} (f : x ⟶ x'),
      ∃ a : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l₀ x),
        (mk x').hom ≫ (actionSectionFunctor A X.property.1).map f.op ≫ (mk x).inv ≫
          (Functor.Fiber.fiberInclusion.map (Φ.map f).fiber).app (l₀ x) =
        (Φ.obj x').fiber.val.map a)
    (jA : X.val ⟶ Z.val)
    (hj : jA = A.restrict ▸ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA') :
    ∃ θ : Pseudofunctor.CoGrothendieck.map jA ⋙ E.functor ≅ Φ,
      ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h := by
  obtain ⟨χ', hχ'_base, hχ'_label, hχ'_morph⟩ :=
    evalGrothChi_of_evalTotalIdPred G Z E.functor (fun t => Functor.congr_obj hE t)
      (grothendieckPrecomp
        (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
        Z.val)
      qA' hd
  exact exists_unitLift_iso_of_grothChi G X.property.1 Z.property.1 E hE qA'
    χ' hχ'_base hχ'_label hχ'_morph Φ hΦ_proj l₀ hl₀_π mk hmk_base hmk_nat jA hj

/-- Compare the identity restriction with a marked total functor over the base. -/
theorem exists_markedLift_iso_of_evaluationId
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _))
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ_proj : ∀ z, (stackActionQuotientProjection G A).obj (Φ.obj z) = z.base)
    (l₀ : ∀ z, SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj z).base))
    (hl₀_π : ∀ z {y : StackActionQuotientTotal G A} (ε : y ≅ Φ.obj z) {U : Over S}
      (b : y.base.base = U),
      let l := (schemeActionLabelsMap G ((torsorTotalSpace G).map ε.inv.base)).obj (l₀ z)
      HEq ((l.fiber.down.as ≫ y.base.fiber.π ≫ eqToHom b).op)
        ((ε.inv.base.base ≫ eqToHom b).op))
    (mk : ∀ z, (Φ.obj z).fiber.val.obj (l₀ z) ≅ (actionSectionFunctor A X.property.1).obj (op z))
    (hmk_base : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hmk_nat : ∀ {x x' : X.val.CoGrothendieck} (f : x ⟶ x'),
      ∃ a : l₀ x' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l₀ x),
        (mk x').hom ≫ (actionSectionFunctor A X.property.1).map f.op ≫ (mk x).inv ≫
          (Functor.Fiber.fiberInclusion.map (Φ.map f).fiber).app (l₀ x) =
        (Φ.obj x').fiber.val.map a) :
    let PA := stackActionQuotientSlicePresentation G X A
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    ∃ θ : Pseudofunctor.CoGrothendieck.map jA ⋙ PA.2.val.functor ≅ Φ,
      ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h := by
  intro PA jA
  let Z : FppfSliceStack S := ⟨PA.1, stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property⟩
  let qA' : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) PA.1).action := qA
  have h1 : evalTotalIdPred G Z PA.2.val.functor (fun t => Functor.congr_obj PA.2.property t)
      (grothendieckPrecomp
        (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G)))
        Z.val)
      qA' := by
    rw [← evalId_eq_evalTotalIdPred G X A qA']
    exact hA
  exact unitLift_iso_of_evalTotalId G Z PA.2.val PA.2.property qA' h1
    Φ hΦ_proj l₀ hl₀_π mk hmk_base hmk_nat jA (jA_eq_triv_cast G A qA')

/-- Any marked strict unit lift `L` of a coherent action `A` is vertically isomorphic over
`stackActionQuotientProjection G A` to `CoGrothendieck.map jA ⋙ PA.2.val.functor`, where `jA`
is the identity-label restriction of an identity evaluation cocone `qA`. -/
theorem exists_unitLift_iso_of_evaluationId
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _))
    (L : StrictLiftData (PointedTorsorFamily.Kd A)
      (Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G))
    (i : ∀ z : X.val.CoGrothendieck,
      (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).obj (L.pt z) ≅
        (actionSectionFunctor A X.property.1).obj (op z))
    (hi : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (i z).hom)
    (hL : ∀ {z z' : X.val.CoGrothendieck} (h : z ⟶ z'),
      ((i z').hom ≫ (actionSectionFunctor A X.property.1).map h.op ≫ (i z).inv) ≫
        (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).map (L.hom h) =
          ((trivialTorsorPointedFamily G).evaluation A X.property.1).θ h.base (L.pt z')) :
    let PA := stackActionQuotientSlicePresentation G X A
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    ∃ θ : Pseudofunctor.CoGrothendieck.map jA ⋙ PA.2.val.functor ≅ L.functor,
      ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h := by
  intro PA jA
  obtain ⟨Φ, hΦ_eq, hΦ_proj, l₀, hl₀_π, mk, hmk_base, hmk_nat⟩ :=
    exists_markedLift_data A X.property.1 L i hi hL
  have hres := exists_markedLift_iso_of_evaluationId G X A qA hA
    Φ hΦ_proj l₀ hl₀_π mk hmk_base hmk_nat
  exact transport_iso_right hΦ_eq hres

end HodgeAtoms.Stack