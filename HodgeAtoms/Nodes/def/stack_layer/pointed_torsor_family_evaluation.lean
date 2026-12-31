module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_lift_of_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import StacksFrontier.Deformation.ToposThickening.Helpers.ObstructionDescentKey

/-! # Evaluation of equivariant maps at a family of marked points

A diagram of torsors with compatible sections gives compatible evaluations of the categories of
equivariant maps: the marked point is initial among labelled points, so an equivariant map and its
modifications are determined at it. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u v₁ u₁

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The labelled point given by a test point and the unit label. -/
abbrev unitLabel {Q : Mod (Over S) G.X} {U : Over S} (t : U ⟶ Q.X) :
    SchemeActionLabels G Q :=
  ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨t⟩⟩⟩

private theorem labelsMap_unitLabel {Q R : Mod (Over S) G.X} (a : Q ⟶ R) {U : Over S}
    (t : U ⟶ Q.X) :
    (schemeActionLabelsMap G a).obj (unitLabel t) = unitLabel (t ≫ a.hom) := rfl

/-- Functors out of a category compare the arrows from initial objects. -/
private theorem initial_map_comp {L L' M : Type*} [Category* L] [Category* L'] [Category* M]
    (x : L' ⥤ M) (r : L ⥤ L') {o : L} {o' : L'} (ho : Limits.IsInitial o)
    (ho' : Limits.IsInitial o') {q : L} {q' : L'} (hq : r.obj q = q')
    (h : x.obj (r.obj q) = x.obj q') :
    x.map (ho'.to q') = x.map (ho'.to (r.obj o)) ≫ x.map (r.map (ho.to q)) ≫ eqToHom h := by
  subst hq
  rw [eqToHom_refl, Category.comp_id, ← x.map_comp]
  exact congrArg x.map (ho'.hom_ext _ _)

/-- A diagram `β` of torsors together with compatible sections. -/
@[blueprint "pointed_torsor_family"]
structure PointedTorsorFamily {D : Type u₁} [Category.{v₁} D]
    (β : D ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))) where
  /-- The section of the torsor at `d`. -/
  sec : ∀ d, (β.obj d).base ⟶ ((torsorTotalSpace G).obj (β.obj d)).X
  sec_π : ∀ d, sec d ≫ (β.obj d).fiber.π = 𝟙 _
  sec_map : ∀ {a b : D} (f : a ⟶ b),
    sec a ≫ ((torsorTotalSpace G).map (β.map f)).hom = (β.map f).base ≫ sec b

namespace PointedTorsorFamily

variable {D : Type u₁} [Category.{v₁} D]
  {β : D ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
  (s : PointedTorsorFamily β)

/-- A marked family restricted along a functor. -/
@[blueprint "pointed_torsor_family_restriction"]
def comp {D' : Type*} [Category* D'] (r : D' ⥤ D) : PointedTorsorFamily (r ⋙ β) where
  sec d := s.sec (r.obj d)
  sec_π d := s.sec_π (r.obj d)
  sec_map f := s.sec_map (r.map f)

/-- The marked labelled point at `d`. -/
private def pt (d : D) : SchemeActionLabels G ((torsorTotalSpace G).obj (β.obj d)) :=
  ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj d).base), ⟨⟨s.sec d⟩⟩⟩

/-- The marked point is initial. -/
private def ptInitial (d : D) : Limits.IsInitial (s.pt d) :=
  letI : @IsFppfGTorsor S G.X (β.obj d).base ((torsorTotalSpace G).obj (β.obj d)).X _
      ((torsorTotalSpace G).obj (β.obj d)).mod (β.obj d).fiber.π := (β.obj d).fiber.isTorsor
  torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj (β.obj d)) (β.obj d).fiber.π
    (s.sec d) (s.sec_π d)

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)

/-- Evaluation of equivariant maps at the marked point. -/
private abbrev ev (d : D) :
    CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d)) ⥤ A.action.Grothendieck :=
  Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj (s.pt d)

/-- Modifications of equivariant maps are vertical. -/
theorem hom_app_base {Q : Mod (Over S) G.X} {x y : CoherentEquivariantMaps G A Q}
    (ξ : x ⟶ y) (l : SchemeActionLabels G Q)
    (h : (x.val.obj l).base = (y.val.obj l).base) :
    ((Functor.Fiber.fiberInclusion.map ξ).app l).base = eqToHom h := by
  have hξ : ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) ξ.val := ξ.property
  have := IsHomLift.fac' ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action))
    (𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) ξ.val
  have h2 := congrArg (fun t => NatTrans.app t l) this
  refine h2.trans ?_
  simp

/-- A vertical transformation of equivariant maps is a modification. -/
private theorem isHomLift_of_base {Q : Mod (Over S) G.X} {x y : CoherentEquivariantMaps G A Q}
    (ξ : x.val ⟶ y.val)
    (h : ∀ l, (ξ.app l).base = eqToHom ((Functor.congr_obj x.property l).trans
      (Functor.congr_obj y.property l).symm)) :
    ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))) ξ := by
  apply IsHomLift.of_fac' _ _ _ x.property y.property
  apply NatTrans.ext
  funext l
  refine (h l).trans ?_
  simp

private theorem ev_fill (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (d : D)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d))}
    {e : A.action.Grothendieck} (a : e ⟶ (s.ev A d).obj x) (b : e ⟶ (s.ev A d).obj y)
    (h : a.base ≫ eqToHom ((Functor.congr_obj x.property (s.pt d)).trans
      (Functor.congr_obj y.property (s.pt d)).symm) = b.base) :
    ∃! ξ : x ⟶ y, a ≫ (s.ev A d).map ξ = b := by
  have hG : ∀ z, IsGroupoid (A.action.obj z) := fun z => action_fiber_isGroupoid A hF z.as
  obtain ⟨v, ⟨hv, hv'⟩, hvu⟩ := groth_existsUnique_vertical a b _ h
  have hxy : x.val ⋙ Pseudofunctor.Grothendieck.forget A.action =
      y.val ⋙ Pseudofunctor.Grothendieck.forget A.action := x.property.trans y.property.symm
  obtain ⟨ξ, ⟨hξ, hξ'⟩, hξu⟩ :=
    groth_existsUnique_vertical_natTrans (s.ptInitial d) x.val y.val hxy v hv
  refine ⟨⟨ξ, isHomLift_of_base A ξ hξ⟩, ?_, ?_⟩
  · exact (congrArg (a ≫ ·) hξ').trans hv'
  · intro ζ hζ
    apply Functor.Fiber.hom_ext
    exact hξu ζ.val ⟨fun l => hom_app_base A ζ l _, hvu _ ⟨hom_app_base A ζ _ _, hζ⟩⟩

/-- The comparison of evaluations along an arrow of the diagram. -/
private def θ {a b : D} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b))) :
    (s.ev A b).obj x ⟶ (s.ev A a).obj
      ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map (β.map f))).obj x) :=
  x.val.map ((s.ptInitial b).to
    ((schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (s.pt a)))

private theorem θ_nat {a b : D} (f : a ⟶ b)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b))} (ξ : x ⟶ y) :
    (s.ev A b).map ξ ≫ s.θ A f y = s.θ A f x ≫ (s.ev A a).map
      ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map (β.map f))).map ξ) :=
  ((Functor.Fiber.fiberInclusion.map ξ).naturality _).symm

private theorem θ_eq_eqToHom {a : D} (f : a ⟶ a) (hf : f = 𝟙 a)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj a))) (h) :
    s.θ A f x = eqToHom h := by
  have hs : s.sec a = s.sec a ≫ ((torsorTotalSpace G).map (β.map f)).hom := by
    subst hf
    rw [s.sec_map, β.map_id]
    exact (Category.id_comp _).symm
  have hl : s.pt a = (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (s.pt a) :=
    (congrArg unitLabel hs).trans (labelsMap_unitLabel _ _).symm
  exact (congrArg x.val.map ((s.ptInitial a).hom_ext _ (eqToHom hl))).trans (eqToHom_map _ _)

private theorem θ_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj c))) (h) :
    s.θ A (f ≫ g) x = s.θ A g x ≫ s.θ A f
      ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map (β.map g))).obj x) ≫
        eqToHom h := by
  have hs : (s.sec a ≫ ((torsorTotalSpace G).map (β.map f)).hom) ≫
      ((torsorTotalSpace G).map (β.map g)).hom =
      s.sec a ≫ ((torsorTotalSpace G).map (β.map (f ≫ g))).hom := by
    rw [β.map_comp, (torsorTotalSpace G).map_comp, Category.assoc]
    rfl
  have hl : (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map g))).obj
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (s.pt a)) =
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map (f ≫ g)))).obj (s.pt a) := by
    refine (congrArg _ (labelsMap_unitLabel _ (s.sec a))).trans ?_
    refine (labelsMap_unitLabel _ _).trans ?_
    exact (congrArg unitLabel hs).trans (labelsMap_unitLabel _ _).symm
  exact initial_map_comp x.val (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map g)))
    (s.ptInitial b) (s.ptInitial c) hl h

section Fields

abbrev Kd := (torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A

private theorem F_base (d : D) (x : (Kd A).obj (op (β.obj d))) :
    (Pseudofunctor.Grothendieck.forget A.action).obj ((s.ev A d).obj x) =
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj d).base) :=
  Functor.congr_obj x.property (s.pt d)
private theorem F_id (a : D) (x : (Kd A).obj (op (β.obj a))) : ((Kd A).map (β.map (𝟙 a)).op).toFunctor.obj x = x := by
  rw [β.map_id, op_id, (Kd A).map_id]; rfl
private theorem F_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : (Kd A).obj (op (β.obj c))) :
    ((Kd A).map (β.map f).op).toFunctor.obj (((Kd A).map (β.map g).op).toFunctor.obj x) =
      ((Kd A).map (β.map (f ≫ g)).op).toFunctor.obj x := by
  rw [β.map_comp, op_comp, (Kd A).map_comp]; rfl
private def F_θ {a b : D} (f : a ⟶ b) (x : (Kd A).obj (op (β.obj b))) :
    (s.ev A b).obj x ⟶ (s.ev A a).obj (((Kd A).map (β.map f).op).toFunctor.obj x) := s.θ A f x
private theorem F_nat {a b : D} (f : a ⟶ b) {x y : (Kd A).obj (op (β.obj b))} (ξ : x ⟶ y) :
    (s.ev A b).map ξ ≫ s.F_θ A f y =
      s.F_θ A f x ≫ (s.ev A a).map (((Kd A).map (β.map f).op).toFunctor.map ξ) := s.θ_nat A f ξ
private theorem F_θid (a : D) (x : (Kd A).obj (op (β.obj a))) :
    s.F_θ A (𝟙 a) x = eqToHom (congrArg (s.ev A a).obj (F_id A a x).symm) :=
  s.θ_eq_eqToHom A (𝟙 a) rfl x _
private theorem F_θcomp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : (Kd A).obj (op (β.obj c))) :
    s.F_θ A (f ≫ g) x = s.F_θ A g x ≫ s.F_θ A f _ ≫
      eqToHom (congrArg (s.ev A a).obj (F_comp A f g x)) := s.θ_comp A f g x _
private theorem F_fill (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (d : D)
    {x y : (Kd A).obj (op (β.obj d))} {e : A.action.Grothendieck} (a : e ⟶ (s.ev A d).obj x)
    (b : e ⟶ (s.ev A d).obj y)
    (h : (Pseudofunctor.Grothendieck.forget A.action).map a ≫
      eqToHom ((s.F_base A d x).trans (s.F_base A d y).symm) =
        (Pseudofunctor.Grothendieck.forget A.action).map b) :
    ∃! ξ : x ⟶ y, a ≫ (s.ev A d).map ξ = b := s.ev_fill A hF d a b h

/-- The evaluation at the marked points, in the form used to lift diagrams. -/
@[blueprint "pointed_torsor_family_evaluation"]
def evaluation (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    StrictEvaluation (Kd A) β (Pseudofunctor.Grothendieck.forget A.action) where
  ev d := s.ev A d
  base d := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj d).base)
  base_eq := s.F_base A
  fill := s.F_fill A hF
  θ := s.F_θ A
  θ_nat := s.F_nat A
  id_obj := F_id A
  θ_id := s.F_θid A
  comp_obj := F_comp A
  θ_comp := s.F_θcomp A
end Fields

/-- The base part of an arrow of an equivariant map is the label arrow. -/
private theorem map_base {Q : Mod (Over S) G.X} (x : CoherentEquivariantMaps G A Q)
    {l m : SchemeActionLabels G Q} (f : l ⟶ m) :
    (x.val.map f).base = eqToHom (Functor.congr_obj x.property l) ≫ f.base ≫
      eqToHom (Functor.congr_obj x.property m).symm :=
  Functor.congr_hom x.property f

/-- The base part of the comparison of evaluations. -/
private theorem θ_base {a b : D} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b)))
    (h : ((s.ev A b).obj x).base =
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj b).base))
    (h' : (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj a).base) =
      ((s.ev A a).obj ((coherentEquivariantMapsPrecomp G A
        ((torsorTotalSpace G).map (β.map f))).obj x)).base) :
    (s.θ A f x).base = eqToHom h ≫
      (yonedaGrp.obj G).singleObjSection.toFunctor.map (β.map f).base.op ≫ eqToHom h' := by
  let m : s.pt b ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (β.map f))).obj (s.pt a) :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.map (β.map f).base.op, Discrete.eqToHom (by
      change (1 : (β.obj a).base ⟶ G.X) • ((β.map f).base ≫ s.sec b) =
        s.sec a ≫ ((torsorTotalSpace G).map (β.map f)).hom
      rw [one_smul, s.sec_map])⟩
  exact (congrArg (fun t => (x.val.map t).base) ((s.ptInitial b).hom_ext _ m)).trans
    (map_base A x m)

private theorem conj_map_base {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x x' y y' w : E} (i : x ≅ x') (m : x' ⟶ y') (j : y ≅ y') (t : x ⟶ w) {c d : B} (r : c ⟶ d)
    (hi : p.obj x = p.obj x') (hi' : p.map i.hom = eqToHom hi)
    (hj : p.obj y = p.obj y') (hj' : p.map j.hom = eqToHom hj)
    (h₁ : p.obj x' = c) (h₂ : d = p.obj y') (hm : p.map m = eqToHom h₁ ≫ r ≫ eqToHom h₂)
    (h₃ : p.obj x = c) (h₄ : d = p.obj w) (ht : p.map t = eqToHom h₃ ≫ r ≫ eqToHom h₄)
    (h : p.obj y = p.obj w) :
    p.map (i.hom ≫ m ≫ j.inv) ≫ eqToHom h = p.map t := by
  have hjinv : p.map j.inv = eqToHom hj.symm :=
    Stacks.SheafOfModules.map_inv_eq_of_map_hom_eq p j (eqToIso hj) hj'
  rw [p.map_comp, p.map_comp, hjinv, hi', hm, ht]
  simp

/-- The evaluation of an equivariant map at the marked points. -/
theorem evaluation_ev_obj (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (d : D)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d))) :
    ((s.evaluation A hF).ev d).obj x =
      (Functor.Fiber.fiberInclusion.obj x).obj (unitLabel (s.sec d)) := by rfl

/-- Evaluations of modifications are vertical. -/
theorem evaluation_ev_lift (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (d : D)
    {x y : (Kd A).obj (op (β.obj d))} (ξ : x ⟶ y) :
    (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj d).base)))
      (((s.evaluation A hF).ev d).map ξ) := by
  refine IsHomLift.of_fac' _ _ _ (s.F_base A d x) (s.F_base A d y) ?_
  refine (hom_app_base A ξ (s.pt d) ((s.F_base A d x).trans (s.F_base A d y).symm)).trans ?_
  rw [Category.id_comp, eqToHom_trans]

/-- The comparison of evaluations lies over the restriction of unit labels. -/
theorem evaluation_θ_lift (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) {a b : D} (f : a ⟶ b)
    (x : (Kd A).obj (op (β.obj b))) :
    (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      ((yonedaGrp.obj G).singleObjSection.toFunctor.map (β.map f).base.op)
      ((s.evaluation A hF).θ f x) :=
  IsHomLift.of_fac' _ _ _ (s.F_base A b x)
    (s.F_base A a (((Kd A).map (β.map f).op).toFunctor.obj x)) (s.θ_base A f x _ _)

/-- Equivariant maps whose values at the marked points form a functor `t` on `D` are the fibre
parts of a functor from `D` to the total category of the action quotient. -/
@[blueprint "pointed_torsor_family_lift"]
theorem exists_strictLiftData (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (t : Dᵒᵖ ⥤ A.action.Grothendieck)
    (x : ∀ d, CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d)))
    (i : ∀ d, (Functor.Fiber.fiberInclusion.obj (x d)).obj (unitLabel (s.sec d)) ≅ t.obj (op d))
    (h : ∀ d, ((Functor.Fiber.fiberInclusion.obj (x d)).obj (unitLabel (s.sec d))).base = (t.obj (op d)).base)
    (hi : ∀ d, (i d).hom.base = eqToHom (h d))
    (hb : ∀ d, (t.obj (op d)).base =
      (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (β.obj d).base))
    (ht : ∀ {a b : D} (f : a ⟶ b), (t.map f.op).base = eqToHom (hb b) ≫
      (yonedaGrp.obj G).singleObjSection.toFunctor.map (β.map f).base.op ≫
        eqToHom (hb a).symm) :
    ∃ L : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A) β,
      ∀ d, L.pt d = x d := by
  obtain ⟨L, hL, -⟩ := (s.evaluation A hF).exists_strictLiftData t x i (fun {a b} f =>
    conj_map_base (Pseudofunctor.Grothendieck.forget A.action) (i b) (t.map f.op) (i a)
      (s.θ A f (x b)) ((yonedaGrp.obj G).singleObjSection.toFunctor.map (β.map f).base.op)
      (h b) (hi b) (h a) (hi a) (hb b) (hb a).symm (ht f) ((h b).trans (hb b))
      (s.F_base A a (((Kd A).map (β.map f).op).toFunctor.obj (x b))).symm
      (s.θ_base A f (x b) _ _) _)
  exact ⟨L, fun d => congrFun hL d⟩

end PointedTorsorFamily

end HodgeAtoms.Stack
