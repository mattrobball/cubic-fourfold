module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import all HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.labelled_torsor_evaluation.composition
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
universe u v w

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
  {D : Type w} [Category.{v} D]
  (β : D ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))))

local notation "K" => PointedTorsorFamily.Kd A
local notation "p" => Pseudofunctor.Grothendieck.forget A.action

section
variable (s : ∀ d, (β.obj d).base ⟶ ((torsorTotalSpace G).obj (β.obj d)).X)
    (m : ∀ {a b : D} (f : a ⟶ b), unitLabel (s b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (unitLabel (s a)))


private noncomputable def sectionArrow {Q R : Mod (Over S) G.X} (r : Q ⟶ R)
    {o : SchemeActionLabels G R} {j : SchemeActionLabels G Q}
    (a : o ⟶ (schemeActionLabelsMap G r).obj j) (x : CoherentEquivariantMaps G A R) :
    x.val.obj o ⟶ ((coherentEquivariantMapsPrecomp G A r).obj x).val.obj j :=
  x.val.map a

private theorem sectionArrow_comp {P Q R : Mod (Over S) G.X}
    (f : P ⟶ Q) (g : Q ⟶ R) (t : P ⟶ R)
    {o : SchemeActionLabels G R} {j : SchemeActionLabels G Q} {i : SchemeActionLabels G P}
    (a : o ⟶ (schemeActionLabelsMap G g).obj j)
    (b : j ⟶ (schemeActionLabelsMap G f).obj i)
    (c : o ⟶ (schemeActionLabelsMap G t).obj i)
    (x : CoherentEquivariantMaps G A R) (initial : Limits.IsInitial o)
    (he : (schemeActionLabelsMap G g).obj ((schemeActionLabelsMap G f).obj i) =
      (schemeActionLabelsMap G t).obj i) (e) :
    sectionArrow A t c x = sectionArrow A g a x ≫
      sectionArrow A f b ((coherentEquivariantMapsPrecomp G A g).obj x) ≫ eqToHom e :=
  labelledEvaluation_comp A g x initial a b c he e

private theorem sectionArrow_id {Q : Mod (Over S) G.X} (r : Q ⟶ Q)
    {o : SchemeActionLabels G Q} (a : o ⟶ (schemeActionLabelsMap G r).obj o)
    (x : CoherentEquivariantMaps G A Q) (initial : Limits.IsInitial o)
    (h : o = (schemeActionLabelsMap G r).obj o) (e) :
    sectionArrow A r a x = eqToHom e :=
  (congrArg x.val.map (initial.hom_ext a (eqToHom h))).trans (eqToHom_map _ _)

private theorem sectionArrow_nat {Q R : Mod (Over S) G.X} (r : Q ⟶ R)
    {o : SchemeActionLabels G R} {j : SchemeActionLabels G Q}
    (a : o ⟶ (schemeActionLabelsMap G r).obj j) {x y : CoherentEquivariantMaps G A R}
    (ξ : x ⟶ y) :
    (Functor.Fiber.fiberInclusion.map ξ).app o ≫ sectionArrow A r a y =
      sectionArrow A r a x ≫ (Functor.Fiber.fiberInclusion.map
        ((coherentEquivariantMapsPrecomp G A r).map ξ)).app j :=
  ((Functor.Fiber.fiberInclusion.map ξ).naturality a).symm

private theorem sectionArrow_lift {Q R : Mod (Over S) G.X} (r : Q ⟶ R)
    {o : SchemeActionLabels G R} {j : SchemeActionLabels G Q}
    (a : o ⟶ (schemeActionLabelsMap G r).obj j) (x : CoherentEquivariantMaps G A R) :
    (p).IsHomLift a.base (sectionArrow A r a x) :=
  IsHomLift.of_fac' (p) a.base (x.val.map a)
    (Functor.congr_obj x.property _) (Functor.congr_obj x.property _)
    (Functor.congr_hom x.property a)

private theorem sectionArrow_heq {Q R : Mod (Over S) G.X} (r : Q ⟶ R)
    {o : SchemeActionLabels G R} {j : SchemeActionLabels G Q}
    (a : o ⟶ (schemeActionLabelsMap G r).obj j) (x : CoherentEquivariantMaps G A R) :
    HEq (sectionArrow A r a x) (x.val.map a) := HEq.rfl

private noncomputable def diagramArrow {a b : D} (f : a ⟶ b) (x : (K).obj (op (β.obj b))) :
    x.val.obj (unitLabel (s b)) ⟶
      (((K).map (β.map f).op).toFunctor.obj x).val.obj (unitLabel (s a)) :=
  sectionArrow A ((torsorTotalSpace G).map (β.map f)) (m f) x

private theorem diagramArrow_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (x : (K).obj (op (β.obj c))) (initial : Limits.IsInitial (unitLabel (s c))) (e) :
    diagramArrow A β s m (f ≫ g) x = diagramArrow A β s m g x ≫
      diagramArrow A β s m f (((K).map (β.map g).op).toFunctor.obj x) ≫ eqToHom e :=
  by
    let R := schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map g))
    have he : R.obj ((schemeActionLabelsMap G
        ((torsorTotalSpace G).map (β.map f))).obj (unitLabel (s a))) =
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map (f ≫ g)))).obj (unitLabel (s a)) := by
      rw [β.map_comp, (torsorTotalSpace G).map_comp, schemeActionLabelsMap_comp_obj]
    exact sectionArrow_comp A ((torsorTotalSpace G).map (β.map f))
      ((torsorTotalSpace G).map (β.map g)) ((torsorTotalSpace G).map (β.map (f ≫ g)))
      (i := unitLabel (s a)) (j := unitLabel (s b)) (o := unitLabel (s c))
      (m g) (m f) (m (f ≫ g)) x initial he e


private noncomputable abbrev diagramEv (d : D) :
    (K).obj (op (β.obj d)) ⥤ A.action.Grothendieck :=
  Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj (unitLabel (s d))

private theorem diagramArrow_nat {a b : D} (f : a ⟶ b)
    {x y : (K).obj (op (β.obj b))} (ξ : x ⟶ y) :
    (diagramEv A β s b).map ξ ≫ diagramArrow A β s m f y =
      diagramArrow A β s m f x ≫ (diagramEv A β s a).map
        (((K).map (β.map f).op).toFunctor.map ξ) :=
  sectionArrow_nat A ((torsorTotalSpace G).map (β.map f)) (j := unitLabel (s a)) (m f) ξ

private theorem diagramArrow_id (a : D) (x : (K).obj (op (β.obj a)))
    (initial : Limits.IsInitial (unitLabel (s a))) (e) :
    diagramArrow A β s m (𝟙 a) x = eqToHom e := by
  have he : unitLabel (s a) = (schemeActionLabelsMap G
      ((torsorTotalSpace G).map (β.map (𝟙 a)))).obj (unitLabel (s a)) := by
    rw [β.map_id, (torsorTotalSpace G).map_id]
    exact congrArg unitLabel (Category.comp_id (s a)).symm
  exact sectionArrow_id A ((torsorTotalSpace G).map (β.map (𝟙 a))) (m (𝟙 a)) x initial he _

variable (hs : ∀ d, s d ≫ (β.obj d).fiber.π = 𝟙 _)
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))

private noncomputable def sectionFamily (d : D) : PointedTorsorFamily ((Functor.const D).obj (β.obj d)) :=
    { sec := fun _ => s d
      sec_π := fun _ => hs d
      sec_map := fun _ => by
        change s d ≫ ((torsorTotalSpace G).map (𝟙 (β.obj d))).hom = 𝟙 _ ≫ s d
        rw [(torsorTotalSpace G).map_id, Category.id_comp]
        exact Category.comp_id _ }

include hs hF in
private theorem diagramEv_fill (d : D) {x y : (K).obj (op (β.obj d))}
    {e : A.action.Grothendieck} (a : e ⟶ (diagramEv A β s d).obj x)
    (b : e ⟶ (diagramEv A β s d).obj y)
    (h : (p).map a ≫ eqToHom ((Functor.congr_obj x.property (unitLabel (s d))).trans
        (Functor.congr_obj y.property (unitLabel (s d))).symm) = (p).map b) :
    ∃! ξ : x ⟶ y, a ≫ (diagramEv A β s d).map ξ = b :=
  ((sectionFamily β s hs d).evaluation A hF).fill d a b h

include hs hF in
private theorem diagramEv_vertical (d : D) {x y : (K).obj (op (β.obj d))} (ξ : x ⟶ y) :
    (p).IsHomLift (𝟙 (unitLabel (s d)).base) ((diagramEv A β s d).map ξ) :=
  (sectionFamily β s hs d).evaluation_ev_lift A hF d ξ

private noncomputable def sectionEvaluation : StrictEvaluation K β p := by
  let pt (d : D) : SchemeActionLabels G ((torsorTotalSpace G).obj (β.obj d)) :=
    unitLabel (s d)
  let initial (d : D) : Limits.IsInitial (pt d) :=
    letI : @IsFppfGTorsor S G.X (β.obj d).base ((torsorTotalSpace G).obj (β.obj d)).X _
        ((torsorTotalSpace G).obj (β.obj d)).mod (β.obj d).fiber.π := (β.obj d).fiber.isTorsor
    torsorSectionIsInitialLabelledPoint G _ (β.obj d).fiber.π (s d) (hs d)
  have hid (a : D) (x : (K).obj (op (β.obj a))) :
      ((K).map (β.map (𝟙 a)).op).toFunctor.obj x = x := by
    rw [β.map_id, op_id, (K).map_id]
    rfl
  have hcomp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : (K).obj (op (β.obj c))) :
      ((K).map (β.map f).op).toFunctor.obj (((K).map (β.map g).op).toFunctor.obj x) =
        ((K).map (β.map (f ≫ g)).op).toFunctor.obj x := by
    rw [β.map_comp, op_comp, (K).map_comp]
    rfl
  refine  { ev := diagramEv A β s, base := fun d => (pt d).base
            base_eq := fun d x => Functor.congr_obj x.property (pt d)
            fill := ?_, θ := fun f x => diagramArrow A β s m f x, θ_nat := ?_, id_obj := hid, θ_id := ?_
            comp_obj := @hcomp, θ_comp := ?_ }
  · intro d x y e a b h; exact diagramEv_fill A β s hs hF d a b h
  · intro a b f x y ξ; exact diagramArrow_nat A β s m f ξ
  · exact fun a x => diagramArrow_id A β s m a x (initial a) _
  · intro a b c f g x; exact diagramArrow_comp A β s m f g x (initial _) _

end

/-- Evaluation only needs individual sections. Arrows comparing the labelled
points need not have unit group label. -/
theorem exists_sectionEvaluationOfLabels
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (s : ∀ d, (β.obj d).base ⟶ ((torsorTotalSpace G).obj (β.obj d)).X)
    (hs : ∀ d, s d ≫ (β.obj d).fiber.π = 𝟙 _)
    (m : ∀ {a b : D} (f : a ⟶ b), unitLabel (s b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (unitLabel (s a))) :
    ∃ (V : StrictEvaluation K β p)
      (_h : ∀ d x, (V.ev d).obj x = (Functor.Fiber.fiberInclusion.obj x).obj (unitLabel (s d))),
      (∀ d {x y : (K).obj (op (β.obj d))} (ξ : x ⟶ y),
        HEq ((V.ev d).map ξ) ((Functor.Fiber.fiberInclusion.map ξ).app (unitLabel (s d)))) ∧
      (∀ {a b : D} (f : a ⟶ b) (x : (K).obj (op (β.obj b))),
        HEq (V.θ f x) ((Functor.Fiber.fiberInclusion.obj x).map (m f))) ∧
      (∀ d {x y : (K).obj (op (β.obj d))} (ξ : x ⟶ y),
        (p).IsHomLift (𝟙 (unitLabel (s d)).base) ((V.ev d).map ξ)) ∧
      ∀ {a b : D} (f : a ⟶ b) (x : (K).obj (op (β.obj b))),
        (p).IsHomLift (m f).base (V.θ f x) := by
  refine ⟨sectionEvaluation A β s m hs hF, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro d x y ξ
    exact HEq.rfl
  · intro a b f x
    exact sectionArrow_heq A ((torsorTotalSpace G).map (β.map f)) (j := unitLabel (s a)) (m f) x
  · intro d x y ξ
    exact diagramEv_vertical A β s hs hF d ξ
  · intro a b f x
    exact sectionArrow_lift A ((torsorTotalSpace G).map (β.map f)) (j := unitLabel (s a)) (m f) x

end HodgeAtoms.Stack
