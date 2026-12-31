module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.Defs
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection.api
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.torsor_equivariant_descent
import HodgeAtoms.Nodes.Concepts.scheme_action_section_restriction_arrow
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.Data.Fintype.Order
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Descent.FibredSiteLocalization

public section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Opposite HodgeAtoms HodgeAtoms.Stack
open scoped Bicategory MonObj

universe u

private theorem groth_joint_cancel {B C : Type*} [Category* B] [Category* C]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1}) (L : Cᵒᵖ ⥤ B)
    {U : C} {J : Type*} {V : J → C} (p : ∀ i, V i ⟶ U)
    (hf : ((L.toPseudofunctor.comp P).toDescentData p).Faithful)
    (hg : ∀ b, IsGroupoid (P.obj ⟨b⟩))
    {a b : Pseudofunctor.Grothendieck P} (r s : a ⟶ b) (h : r.base = s.base)
    (e : b.base = L.obj (op U))
    (hres : ∀ i, ∃ (c : Pseudofunctor.Grothendieck P) (k : b ⟶ c)
        (d : c.base = L.obj (op (V i))),
        k.base ≫ eqToHom d = eqToHom e ≫ L.map (p i).op ∧ r ≫ k = s ≫ k) :
    r = s := by
  rcases b with ⟨b, y⟩
  dsimp only at e
  subst b
  rcases r with ⟨t, r⟩
  rcases s with ⟨t', s⟩
  dsimp only at h
  subst t'
  suffices r = s by subst s; rfl
  apply ((L.toPseudofunctor.comp P).toDescentData p).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  obtain ⟨⟨c, z⟩, ⟨k, m⟩, d, hk, he⟩ := hres i
  dsimp only at d
  subst c
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hk
  subst k
  have hc := Pseudofunctor.Grothendieck.Hom.congr he
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl] at hc
  erw [Category.id_comp] at hc
  have := hg (L.obj (op (V i)))
  let e₀ := (Cat.Hom.toNatIso (P.mapComp t.toLoc (L.map (p i).op).toLoc)).app a.fiber
  have h₀ := (cancel_epi e₀.hom).1 hc
  exact (cancel_mono m).1 h₀

private theorem congr_hom_comp_eqToHom {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ eqToHom (Functor.congr_obj h Y) =
      eqToHom (Functor.congr_obj h X) ≫ G.map f := by
  rw [Functor.congr_hom h f]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem coherentEquivariantMaps_hom_ext_at_identity {S : Scheme.{u}}
    (G : Grp (Over S)) {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (Q : Mod (Over S) G.X)
    {x y : CoherentEquivariantMaps G A Q} (α β : x ⟶ y)
    (h : (Functor.Fiber.fiberInclusion.map α).app
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op Q.X), ⟨⟨𝟙 Q.X⟩⟩⟩ =
      (Functor.Fiber.fiberInclusion.map β).app
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op Q.X), ⟨⟨𝟙 Q.X⟩⟩⟩) :
    α = β := by
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op Q.X), ⟨⟨𝟙 Q.X⟩⟩⟩
  let α' := Functor.Fiber.fiberInclusion.map α
  let β' := Functor.Fiber.fiberInclusion.map β
  have h' : α'.app o = β'.app o := h
  let π := Pseudofunctor.Grothendieck.forget A.action
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have hα : K.IsHomLift (𝟙 b) α' := α.property
  have hβ : K.IsHomLift (𝟙 b) β' := β.property
  have hp := (IsHomLift.fac' K (𝟙 b) α').trans (IsHomLift.fac' K (𝟙 b) β').symm
  have hb : ∀ p : SchemeActionLabels G Q, (α'.app p).base = (β'.app p).base := fun p =>
    congrArg (fun t => NatTrans.app t p) hp
  apply Functor.Fiber.hom_ext
  refine NatTrans.ext (funext fun p => ?_)
  obtain ⟨⟨b₀, f₀⟩, pt⟩ := p
  have hθ : Nonempty (o ⟶ ⟨⟨b₀, f₀⟩, pt⟩) := by
    refine ⟨⟨⟨pt.down.as.op, (1 : b₀.unop ⟶ G.X)⟩, Discrete.eqToHom ?_⟩⟩
    change (1 : b₀.unop ⟶ G.X) • (pt.down.as ≫ 𝟙 Q.X) = pt.down.as
    simp only [one_smul]
    exact Category.comp_id _
  obtain ⟨θ⟩ := hθ
  have hn : x.val.map θ ≫ α'.app ⟨⟨b₀, f₀⟩, pt⟩ =
      x.val.map θ ≫ β'.app ⟨⟨b₀, f₀⟩, pt⟩ :=
    (α'.naturality θ).trans ((congrArg (· ≫ y.val.map θ) h').trans (β'.naturality θ).symm)
  have hgroup : IsGroupoid (A.action.obj ⟨(x.val.obj ⟨⟨b₀, f₀⟩, pt⟩).base⟩) :=
    action_fiber_isGroupoid A hF (x.val.obj ⟨⟨b₀, f₀⟩, pt⟩).base
  exact HodgeAtoms.groth_cancel (x.val.map θ) _ _ (hb ⟨⟨b₀, f₀⟩, pt⟩) hn

namespace HodgeAtoms.Stack

instance stackActionQuotientProjection_isFibered {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    (stackActionQuotientProjection G A).IsFibered := by
  unfold stackActionQuotientProjection
  exact isFibered_comp _ _

/-- The canonical torsor model: its strict fibres are groupoids and its projection to the
scheme slice is an fppf stack. -/
@[blueprint "stack_action_quotient_total_is_stack"]
theorem stackActionQuotientTotal_isStack_and_isGroupoid {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    (∀ U : Over S, IsGroupoid ((stackActionQuotientProjection G A).Fiber U)) ∧
      (Stacks.CategoryTheory.Functor.IsStack (stackActionQuotientProjection G A))
        (Scheme.fppfTopology.over S) := by
  refine ⟨stackActionQuotientProjection_fibres_groupoid G A X.property.1, ?_⟩
  let T : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    quotientSlice G.X (Over.mk (𝟙 S))
  let P : LocallyDiscrete T.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have hTotalCover :
      CoverPreserving
        (Stacks.CategoryTheory.Functor.inheritedTopology
          (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.over S))
        (Scheme.fppfTopology.over S) (torsorTotalSpace G ⋙ Mod.forget G.X) := by
    constructor
    intro y R hR
    let t : QuotientStackObj G.X (Over.mk (𝟙 S)) y.base := y.fiber
    have h :=
      (Stacks.CategoryTheory.Functor.coverPreserving_inheritedTopology
        (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.over S)).cover_preserve hR
    refine (Scheme.fppfTopology.over S).superset_covering ?_
      ((Scheme.fppfTopology.over S).pullback_stable t.π h)
    intro V f hf
    obtain ⟨x, m, b, hm, e⟩ := hf
    change f ≫ t.π = b ≫ m.base at e
    have sq := torsorTotalSpaceCartesianSquare G m
    exact ⟨x, m, sq.lift f b e, hm, (sq.lift_fst f b e).symm⟩
  have hP : P.IsStack
      (Stacks.CategoryTheory.Functor.inheritedTopology
        (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.over S)) := by
    apply Pseudofunctor.IsStack.of_isStackFor
    intro U R hR
    let F := torsorTotalSpace G ⋙ Mod.forget G.X
    let f := fun i : R.arrows.category => i.obj.hom
    have hS : Sieve.ofArrows _ (fun i : R.arrows.category => F.map (f i)) ∈
        (Scheme.fppfTopology.over S) (F.obj U) := by
      rw [← Sieve.functorPushforward_ofArrows, Sieve.ofArrows_category]
      exact hTotalCover.cover_preserve hR
    let L := (yonedaGrp.obj G).singleObjSection.toFunctor
    let Xid := L.toPseudofunctor.comp A.action
    have hXid : Xid.IsStack (Scheme.fppfTopology.over S) := by
      change ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
        A.action).IsStack (Scheme.fppfTopology.over S)
      rw [A.restrict]
      exact X.property.2
    have := hXid
    have hXeq := Xid.isEquivalence_toDescentData
      (fun i : R.arrows.category => F.map (f i)) hS
    refine ⟨{ faithful := ?_, full := ?_, essSurj := ?_ }⟩
    · constructor
      intro M N α β h
      let Q := (torsorTotalSpace G).obj U
      let o : SchemeActionLabels G Q :=
        ⟨L.obj (op Q.X), ⟨⟨𝟙 Q.X⟩⟩⟩
      let inc : CoherentEquivariantMaps G A Q ⥤ _ := Functor.Fiber.fiberInclusion
      let α' := inc.map α
      let β' := inc.map β
      let π := Pseudofunctor.Grothendieck.forget A.action
      let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
      let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
      have hα : K.IsHomLift (𝟙 b) α' := α.property
      have hβ : K.IsHomLift (𝟙 b) β' := β.property
      have hp := (IsHomLift.fac' K (𝟙 b) α').trans (IsHomLift.fac' K (𝟙 b) β').symm
      have hb : ∀ p : SchemeActionLabels G Q, (α'.app p).base = (β'.app p).base := fun p =>
        congrArg (fun t => NatTrans.app t p) hp
      have hres : ∀ i : R.arrows.category,
          ∃ (c : Pseudofunctor.Grothendieck A.action) (k : (N.val.obj o) ⟶ c)
            (d : c.base = L.obj (op (F.obj i.obj.left))),
            k.base ≫ eqToHom d = eqToHom (Functor.congr_obj N.property o) ≫
              L.map (F.map (f i)).op ∧
            (α'.app o) ≫ k = (β'.app o) ≫ k := by
        intro i
        let u := (torsorTotalSpace G).map (f i)
        let Qi := (torsorTotalSpace G).obj i.obj.left
        let oi : SchemeActionLabels G Qi := ⟨L.obj (op Qi.X), ⟨⟨𝟙 Qi.X⟩⟩⟩
        let δ := schemeActionSectionRestrictionArrow G u (F.map (f i))
          (𝟙 Qi.X) (𝟙 Q.X) (by
            change (F.map (f i)) ≫ 𝟙 Q.X = 𝟙 Qi.X ≫ u.hom
            simp only [Category.id_comp]
            exact Category.comp_id _)
        let k := N.val.map δ.val
        let d := Functor.congr_obj N.property ((schemeActionLabelsMap G u).obj oi)
        have hlocal :
            (α'.app ((schemeActionLabelsMap G u).obj oi)) =
              (β'.app ((schemeActionLabelsMap G u).obj oi)) := by
          let incQi : CoherentEquivariantMaps G A Qi ⥤ _ :=
            Functor.Fiber.fiberInclusion
          have hi : (incQi.map ((P.map (f i).op.toLoc).toFunctor.map α)).app oi =
              (incQi.map ((P.map (f i).op.toLoc).toFunctor.map β)).app oi :=
            congrArg (fun t => (incQi.map t).app oi)
              (congrArg (fun z => Pseudofunctor.DescentData.Hom.hom z i) h)
          exact hi
        refine ⟨N.val.obj ((schemeActionLabelsMap G u).obj oi), k, d, ?_, ?_⟩
        · have hk' : k.base ≫ eqToHom d =
              eqToHom (Functor.congr_obj N.property o) ≫ δ.val.base :=
            congr_hom_comp_eqToHom N.property δ.val
          exact hk'.trans
            (congrArg (fun t => eqToHom (Functor.congr_obj N.property o) ≫ t)
              δ.property.1)
        · have hnα := α'.naturality δ.val
          have hnβ := β'.naturality δ.val
          exact hnα.symm.trans
            ((congrArg (fun t => (inc.obj M).map δ.val ≫ t) hlocal).trans hnβ)
      have hgrp : ∀ z, IsGroupoid (A.action.obj ⟨z⟩) :=
        fun z => action_fiber_isGroupoid A X.property.1 z
      have hfaith :
          (Xid.toDescentData (fun i : R.arrows.category => F.map (f i))).Faithful :=
        hXeq.faithful
      have hcomp := groth_joint_cancel A.action L
        (fun i : R.arrows.category => F.map (f i)) hfaith hgrp
        (α'.app o) (β'.app o) (hb o) (Functor.congr_obj N.property o) hres
      exact coherentEquivariantMaps_hom_ext_at_identity G A X.property.1 Q α β hcomp
    · have := X.property.2
      exact (torsor_equivariantMaps_descent G A X.property.1 f hS).1
    · have := X.property.2
      exact (torsor_equivariantMaps_descent G A X.property.1 f hS).2
  apply stackActionQuotientProjection_isStack_of_relative G A
  dsimp only
  exact (pseudofunctor_isStack_iff_forget P
    (Stacks.CategoryTheory.Functor.inheritedTopology
      (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.over S))).1 hP

end HodgeAtoms.Stack
