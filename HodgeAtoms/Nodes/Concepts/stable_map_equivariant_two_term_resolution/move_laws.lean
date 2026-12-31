module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_move
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (cartesianLift domainCartesianLift)
open scoped Bicategory MonObj
open HodgeAtoms.Stack
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
  {A : FrameTransportSystem.{u,w} F} {G : Over S} [GrpObj G] {D : FrameBasisAction A G}
  {R : FrameTotalTransport A D} {T : Grp (Over S)} (act : StrictSliceGroupAction T F)

set_option backward.isDefEq.respectTransparency false in
/-- On objects of the total category a strict action respects the unit and product of group points as equalities. -/
theorem frameTotalActionObjects (x : F.CoGrothendieck) :
    act.totalObj x 1 = x ∧
      ∀ g h : (yonedaGrp.obj T).obj (op x.base),
        act.totalObj (act.totalObj x h) g = act.totalObj x (g * h) := by
  constructor
  · have e := StrictSliceGroupAction.fiberObj_one act
      (show (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).Fiber x.base.left from
        ⟨x,rfl⟩) 1 rfl
    exact congrArg Subtype.val e
  · intro g h
    have mul : ((act.fiberAction_V x.base ▸ (act.fiberAction x.base).ρ (g * h)).asHom).toFunctor =
        ((act.fiberAction_V x.base ▸ (act.fiberAction x.base).ρ h).asHom).toFunctor ⋙
          ((act.fiberAction_V x.base ▸ (act.fiberAction x.base).ρ g).asHom).toFunctor := by
      rw [map_mul]
      have aux : ∀ {C B : Cat.{u,u+1}} (e : C = B) (f k : End C),
          ((e ▸ (f * k)).asHom).toFunctor =
            ((e ▸ k).asHom).toFunctor ⋙ ((e ▸ f).asHom).toFunctor := by
        intro C B e f k
        subst e
        rfl
      exact aux (act.fiberAction_V x.base) _ _
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq (congrArg (fun H => H.obj x.fiber) mul.symm)

variable {act} (W : FrameTotalLinearization R act)
include W
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- A linearization of frames acts on the representing torsors by equivariant maps over identities, naturally for all arrows of the total category and compatibly with the unit and multiplication. -/
theorem frameMoveLaws
    (Q : ∀ x : F.CoGrothendieck, QuotientStackObj G (Over.mk (𝟙 S)) x.base)
    (τ : ∀ x, A.Fr (Q x).E ((F.map (Q x).π.op.toLoc).toFunctor.obj x.fiber))
    (X : ∀ x, FrameTotalCoordinates R x (Q x).π (τ x)) :
    let M := fun {x y : F.CoGrothendieck} (f : x ⟶ y) =>
      (X y).point (cartesianLift x.fiber (Q x).π ≫ f) (τ x)
    ∃ m : ∀ (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base)),
        (Q x).E ⟶ (Q (act.totalObj x g)).E,
      (∀ x g, m x g ≫ (Q (act.totalObj x g)).π = (Q x).π) ∧
      (∀ x g (U : Over S) (k : U ⟶ G) (l : U ⟶ (Q x).E), (k • l) ≫ m x g = k • (l ≫ m x g)) ∧
      (∀ {x y : F.CoGrothendieck} (f : x ⟶ y) {g : (yonedaGrp.obj T).obj (op x.base)}
        {h : (yonedaGrp.obj T).obj (op y.base)} (e : (yonedaGrp.obj T).map f.base.op h = g),
        M f ≫ m y h = m x g ≫ M (act.totalMap f e)) ∧
      (∀ x, HEq (m x 1) (𝟙 (Q x).E)) ∧
      ∀ x g h, HEq (m x h ≫ m (act.totalObj x h) g) (m x (g * h)) := by
  intro M
  choose m hp he rule using fun x g => (frameMoveCoordinate W g (X x) (X (act.totalObj x g))).exists
  have cmp {z y z' y' : F.CoGrothendieck} (hz : z = z') (hy : y = y')
      {f : z ⟶ y} {f' : z' ⟶ y'} (hf : HEq f f')
      {v : A.Fr z.base z.fiber} {v' : A.Fr z'.base z'.fiber} (hv : HEq v v') :
      HEq ((X y).point f v) ((X y').point f' v') := by
    subst z' y'
    rw [eq_of_heq hf, eq_of_heq hv]
  have atSelf (x : F.CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base))
      (z : F.CoGrothendieck) (a : z ⟶ x) (v : A.Fr z.base z.fiber)
      (l : (yonedaGrp.obj T).obj (op z.base)) (e : (yonedaGrp.obj T).map a.base.op g = l) :=
    rule x g z a l e v
  refine ⟨m, hp, he, ?_, ?_, ?_⟩
  · intro x y f g h e
    let z := domainCartesianLift x.fiber (Q x).π
    let a := cartesianLift x.fiber (Q x).π
    let l := (yonedaGrp.obj T).map a.base.op g
    have el : (yonedaGrp.obj T).map (a ≫ f).base.op h = l := by
      change (yonedaGrp.obj T).map (f.base.op ≫ a.base.op) h = l
      rw [CategoryTheory.Functor.map_comp]
      change (yonedaGrp.obj T).map a.base.op ((yonedaGrp.obj T).map f.base.op h) = l
      rw [e]
    have H := atSelf x g z a (τ x) l rfl
    rw [(X x).self, Category.id_comp] at H
    refine (atSelf y h z (a ≫ f) (τ x) l el).trans ?_
    rw [StrictSliceGroupAction.totalMap_comp act a f (show (yonedaGrp.obj T).map a.base.op g = l from rfl) e el, H]
    exact ((frameTotalMorphism (X _) (X _) (act.totalMap f e)).2 _ _ _).symm
  · intro x
    let a := cartesianLift x.fiber (Q x).π
    have e : (yonedaGrp.obj T).map a.base.op 1 = 1 := map_one _
    have H := rule x 1 _ a 1 e (τ x)
    rw [(X x).self, Category.id_comp] at H
    exact (heq_of_eq H).trans ((cmp (frameTotalActionObjects act _).1
      (frameTotalActionObjects act x).1 (StrictSliceGroupAction.totalMap_one act a 1 1 rfl rfl e)
      (W.unit (domainCartesianLift x.fiber (Q x).π) (τ x))).trans (heq_of_eq (X x).self))
  · intro x g h
    let z := domainCartesianLift x.fiber (Q x).π
    let a := cartesianLift x.fiber (Q x).π
    let l := (yonedaGrp.obj T).map a.base.op g
    let k := (yonedaGrp.obj T).map a.base.op h
    have e : (yonedaGrp.obj T).map a.base.op (g * h) = l * k := map_mul _ _ _
    have H := rule x h z a k rfl (τ x)
    have K := rule x (g * h) z a (l * k) e (τ x)
    rw [(X x).self, Category.id_comp] at H K
    rw [H, K, rule (act.totalObj x h) g (act.totalObj z k) (act.totalMap a (ga := k) (gb := h) rfl) l rfl (W.move z k (τ x))]
    exact cmp ((frameTotalActionObjects act z).2 l k) ((frameTotalActionObjects act x).2 g h)
      (StrictSliceGroupAction.totalMap_mul act a l k g h rfl rfl e) (W.mul z l k (τ x)).symm

end HodgeAtoms
