module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdTotalMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Congruence of label-forgetting on morphisms of the Grothendieck category of a trivial action
with respect to heterogeneous equality of morphisms. -/
theorem evalForgetArrow_heq {S : Scheme.{u}} (G : Grp (Over S))
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x₁ x₂ y₁ y₂ : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action.Grothendieck}
    {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) (hfg : HEq f g) :
    HEq (⟨f.base.base, f.fiber⟩ : (⟨x₁.base.base, x₁.fiber⟩ : P.Grothendieck) ⟶ ⟨y₁.base.base, y₁.fiber⟩)
      (⟨g.base.base, g.fiber⟩ : (⟨x₂.base.base, x₂.fiber⟩ : P.Grothendieck) ⟶ ⟨y₂.base.base, y₂.fiber⟩) := by
  subst hx; subst hy; cases eq_of_heq hfg; exact HEq.rfl

/-- Transport a composition identity across `eqToHom` transports on the middle and target objects
when the postcomposed morphisms are heterogeneously equal. -/
theorem evalComp_heq {C : Type*} [Category C]
    {a b b' c c' : C}
    (f : a ⟶ b) (g : b ⟶ c) (g' : b' ⟶ c') (f' : a ⟶ c)
    (eb : b = b') (ec : c = c')
    (hfg : f ≫ g = f') (hgg' : HEq g g') :
    (f ≫ eqToHom eb) ≫ g' = f' ≫ eqToHom ec := by
  subst eb; subst ec; cases eq_of_heq hgg'
  simpa only [eqToHom_refl, Category.comp_id] using hfg

/-- Evaluating `totalFiberApp` on the image of a morphism under `stackActionQuotientTotalMap` is
heterogeneously equal to applying `Grothendieck.map c` to `totalFiberApp`. -/
theorem totalMap_totalFiberApp_heq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (c : A.action ⟶ B.action)
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    HEq (totalFiberApp G ((stackActionQuotientTotalMap G c).map m) l)
      ((Pseudofunctor.Grothendieck.map c).map (totalFiberApp G m l)) := by
  have h1 : HEq (totalFiberApp G ((stackActionQuotientTotalMap G c).map m) l)
      ((Functor.Fiber.fiberInclusion.map ((stackActionQuotientTotalMap G c).map m).fiber).app l) :=
    heq_of_eq (totalFiberApp_def G ((stackActionQuotientTotalMap G c).map m) l)
  have h2 : HEq ((Pseudofunctor.Grothendieck.map c).map (totalFiberApp G m l))
      ((Pseudofunctor.Grothendieck.map c).map ((Functor.Fiber.fiberInclusion.map m.fiber).app l)) :=
    heq_of_eq (congrArg (Pseudofunctor.Grothendieck.map c).map (totalFiberApp_def G m l))
  exact h1.trans ((totalMap_map_fiber_app_heq G c m l).trans h2.symm)

/-- Identifying `grothMapForgetObj` with the label-forgetting projection of
`stackActionQuotientTotalMap` at a labelled point. -/
theorem evalTarget_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    (y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y.fiber.val.obj l) =
      ⟨(((stackActionQuotientTotalMap G
        (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).base.base,
       (((stackActionQuotientTotalMap G
        (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).fiber⟩ :=
  (grothMapForgetObj_eq (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    A.action P c (y.fiber.val.obj l)).trans
    (congrArg (fun x : (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action.Grothendieck =>
        (⟨x.base.base, x.fiber⟩ : P.Grothendieck))
      (totalMap_obj_fiber_obj G
        (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y l).symm)

/-- `grothMapForget` is heterogeneously equal to forgetting labels on `Grothendieck.map c`. -/
theorem evalForgetArrow_grothMap_heq {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    {u₁ u₂ : A.action.Grothendieck} (h : u₁ ⟶ u₂) :
    HEq (grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) A.action P c h)
      (⟨((Pseudofunctor.Grothendieck.map c).map h).base.base,
        ((Pseudofunctor.Grothendieck.map c).map h).fiber⟩ :
        (⟨((Pseudofunctor.Grothendieck.map c).obj u₁).base.base,
          ((Pseudofunctor.Grothendieck.map c).obj u₁).fiber⟩ : P.Grothendieck) ⟶
        ⟨((Pseudofunctor.Grothendieck.map c).obj u₂).base.base,
         ((Pseudofunctor.Grothendieck.map c).obj u₂).fiber⟩) := by
  have grothHom_heq : ∀ {a₁ a₂ b₁ b₂ : P.Grothendieck} {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂},
      a₁ = a₂ → b₁ = b₂ → HEq f.base g.base → HEq f.fiber g.fiber → HEq f g := by
    rintro a₁ _ b₁ _ f g rfl rfl hb hf
    exact heq_of_eq (grothHom_ext (eq_of_heq hb) hf)
  exact grothHom_heq
    (grothMapForgetObj_eq (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) A.action P c u₁)
    (grothMapForgetObj_eq (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) A.action P c u₂)
    (grothMapForget_base_heq (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) A.action P c h)
    (grothMapForget_fiber_heq (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) A.action P c h)

/-- Label-arrow heterogeneous comparison between `grothMapForget` and the label-forgetting arrow
of the `stackActionQuotientTotalMap` fibre functor. -/
theorem evalForget_totalMap_map_heq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    (y : StackActionQuotientTotal G A)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l ⟶ l') :
    let fm := ((stackActionQuotientTotalMap G
      (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.map a
    HEq (grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
        A.action P c (y.fiber.val.map a))
      (⟨fm.base.base, fm.fiber⟩ :
        (⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).base.base,
          (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).fiber⟩ :
          P.Grothendieck) ⟶
        ⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l').base.base,
         (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l').fiber⟩) :=
  (evalForgetArrow_grothMap_heq G A P c (y.fiber.val.map a)).trans
    (evalForgetArrow_heq G P
      (totalMap_obj_fiber_obj G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y l)
      (totalMap_obj_fiber_obj G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y l')
      (totalMap_obj_fiber_map_heq G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y a)).symm

/-- Total-arrow heterogeneous comparison between `grothMapForget` and the label-forgetting arrow
of `totalFiberApp` on `stackActionQuotientTotalMap`. -/
theorem evalForget_totalMap_app_heq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l
    let vB := totalFiberApp G ((stackActionQuotientTotalMap G
      (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).map m) l
    HEq (grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
        A.action P c (totalFiberApp G m l))
      (⟨vB.base.base, vB.fiber⟩ :
        (⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).base.base,
          (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).fiber⟩ :
          P.Grothendieck) ⟶
        ⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y').fiber.val.obj l').base.base,
         (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y').fiber.val.obj l').fiber⟩) :=
  (evalForgetArrow_grothMap_heq G A P c (totalFiberApp G m l)).trans
    (evalForgetArrow_heq G P
      (totalMap_obj_fiber_obj G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y l)
      (totalMap_obj_fiber_obj G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c y'
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l))
      (totalMap_totalFiberApp_heq G (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c m l)).symm

/-- Transport a label-arrow compatibility identity along `evalTarget_eq` to the
`stackActionQuotientTotalMap` fibre functor. -/
theorem evalLabelLaw_free {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    {z : P.Grothendieck}
    (y : StackActionQuotientTotal G A)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l ⟶ l')
    (f : z ⟶ grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y.fiber.val.obj l))
    (f' : z ⟶ grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y.fiber.val.obj l'))
    (h_label : f ≫ grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y.fiber.val.map a) = f') :
    let fm := ((stackActionQuotientTotalMap G
      (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.map a
    (f ≫ eqToHom (evalTarget_eq G A P c y l)) ≫
      (⟨fm.base.base, fm.fiber⟩ :
        (⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).base.base,
          (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).fiber⟩ :
          P.Grothendieck) ⟶
        ⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l').base.base,
         (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l').fiber⟩) =
      f' ≫ eqToHom (evalTarget_eq G A P c y l') := by
  exact evalComp_heq f _ _ f' (evalTarget_eq G A P c y l) (evalTarget_eq G A P c y l')
    h_label (evalForget_totalMap_map_heq G A P c y a)

/-- Transport a total-arrow compatibility identity along `evalTarget_eq` to `totalFiberApp` on
`stackActionQuotientTotalMap`. -/
theorem evalMorphLaw_free {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action)
    {z z' : P.Grothendieck} (r : z' ⟶ z)
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (f : z ⟶ grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y.fiber.val.obj l))
    (f' : z' ⟶ grothMapForgetObj (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (y'.fiber.val.obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l)))
    (h_morph : r ≫ f ≫ grothMapForget (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
      A.action P c (totalFiberApp G m l) = f') :
    let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l
    let vB := totalFiberApp G ((stackActionQuotientTotalMap G
      (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).map m) l
    r ≫ (f ≫ eqToHom (evalTarget_eq G A P c y l)) ≫
      (⟨vB.base.base, vB.fiber⟩ :
        (⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).base.base,
          (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y).fiber.val.obj l).fiber⟩ :
          P.Grothendieck) ⟶
        ⟨(((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y').fiber.val.obj l').base.base,
         (((stackActionQuotientTotalMap G
            (B := HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P) c).obj y').fiber.val.obj l').fiber⟩) =
      f' ≫ eqToHom (evalTarget_eq G A P c y' l') := by
  intro l' vB
  rw [← Category.assoc, ← Category.assoc]
  exact evalComp_heq (r ≫ f) _ _ f'
    (evalTarget_eq G A P c y l)
    (evalTarget_eq G A P c y' l')
    ((Category.assoc _ _ _).trans h_morph)
    (evalForget_totalMap_app_heq G A P c m l)

end HodgeAtoms.Stack
