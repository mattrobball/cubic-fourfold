module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.Concepts.action_label_invariant_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Forget the group labels in the Grothendieck category of the restricted trivial action.
It is a transparent abbreviation for the composite of the `grothendieckPrecomp` functors so
its action on objects and morphisms matches the definitional projections in
`IsTorsorQuotientCoconeEvaluation`. -/
noncomputable abbrev trivialActionForgetLabels {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck ⥤ Z.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x := (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z).action ⋙
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z).map_id x
  map_comp f g := (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map (𝟙 G))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) (trivialCoherentAction (yonedaGrp.obj G) Z).action ⋙
    grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z).map_comp f g

lemma trivialActionForgetLabels_forget {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    trivialActionForgetLabels G Z ⋙ Pseudofunctor.Grothendieck.forget Z =
      Pseudofunctor.Grothendieck.forget _ ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)) := rfl

lemma trivialActionForgetLabels_hom_ext {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x y : ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck}
    {f g : x ⟶ y} (hb : f.base = g.base)
    (hm : (trivialActionForgetLabels G Z).map f = (trivialActionForgetLabels G Z).map g) :
    f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  dsimp only at hb
  subst hb
  have hfiber : ff = gf := eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj hm).2
  subst hfiber
  rfl

lemma trivialActionForgetLabels_lift_hom {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x y : ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
      (yonedaGrp.map (𝟙 G))).action.Grothendieck}
    (g : x.base ⟶ y.base)
    (u : (trivialActionForgetLabels G Z).obj x ⟶ (trivialActionForgetLabels G Z).obj y)
    (hu : u.base = g.base) :
    ∃ v : x ⟶ y, v.base = g ∧ (trivialActionForgetLabels G Z).map v = u := by
  rcases u with ⟨ub, uf⟩
  dsimp only at hu
  subst hu
  exact ⟨⟨g, uf⟩, rfl, rfl⟩

theorem trivialActionPost_isEquivalence {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let labels := yonedaGrp.map (𝟙 G)
    let P := stackActionQuotientSlicePresentation G F (A.restrictGroup labels)
    let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G
      (CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := A) (𝟙 A.action))
    post.IsEquivalence := by
  intro A labels P post
  have hc : CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := A)
      (𝟙 A.action) = 𝟙 ((A.restrictGroup labels).action) :=
    CoherentGroupPresheafAction.restrictGroupHom_id_of_id (yonedaGrp.map_id G)
  obtain ⟨θ, -⟩ := exists_stackActionQuotientTotalMap_id_iso G (A.restrictGroup labels)
  have : (stackActionQuotientTotalMap G
      (CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := A)
        (𝟙 A.action))).IsEquivalence := by
    rw [hc]
    exact Functor.isEquivalence_of_iso θ.symm
  exact inferInstance

private lemma trivialPullback_op {S : Scheme.{u}} (G : Grp (Over S))
    (q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj q)} (a : l ⟶ l') :
    (l.fiber.down.as ≫ q.fiber.π).op ≫ a.base.base = (l'.fiber.down.as ≫ q.fiber.π).op := by
  let Q_mod := (torsorTotalSpace G).obj q
  let P_inv := actionLabelInvariantProjection G Q_mod q.fiber.π q.fiber.isTorsor.actOver
  have h : a.base.base.unop ≫ l.fiber.down.as ≫ q.fiber.π = l'.fiber.down.as ≫ q.fiber.π :=
    CategoryTheory.Over.w (P_inv.map a).unop
  have h' := congrArg Quiver.Hom.op h
  rw [CategoryTheory.op_comp, Quiver.Hom.op_unop] at h'
  exact h'

private lemma trivialPullback_kappa_nat {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (x : Z.obj ⟨op q.base⟩)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj q)} (a : l ⟶ l') :
    (⟨(l.fiber.down.as ≫ q.fiber.π).op,
        𝟙 ((Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩ :
        (⟨op q.base, x⟩ : Z.Grothendieck) ⟶
          (trivialActionForgetLabels G Z).obj
            (⟨l.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩ :
              ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
                (yonedaGrp.map (𝟙 G))).action.Grothendieck)) ≫
      (trivialActionForgetLabels G Z).map
        (⟨a.base,
          (Z.mapComp (l.fiber.down.as ≫ q.fiber.π).op.toLoc a.base.base.toLoc).inv.toNatTrans.app x ≫
            eqToHom (congrArg (fun u' : op q.base ⟶ l'.base.base =>
              (Z.map u'.toLoc).toFunctor.obj x) (trivialPullback_op G q a))⟩ :
          (⟨l.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩ :
            ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
              (yonedaGrp.map (𝟙 G))).action.Grothendieck) ⟶
            ⟨l'.base, (Z.map (l'.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩) =
      ⟨(l'.fiber.down.as ≫ q.fiber.π).op,
        𝟙 ((Z.map (l'.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩ := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (trivialPullback_op G q a) ?_
  let mapCompF := Z.mapComp (l.fiber.down.as ≫ q.fiber.π).op.toLoc a.base.base.toLoc
  have hE : (Z.map ((l.fiber.down.as ≫ q.fiber.π).op ≫ a.base.base).toLoc).toFunctor.obj x =
      (Z.map (l'.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x :=
    congrArg (fun u' : op q.base ⟶ l'.base.base =>
      (Z.map u'.toLoc).toFunctor.obj x) (trivialPullback_op G q a)
  let κl : (⟨op q.base, x⟩ : Z.Grothendieck) ⟶
      ⟨l.base.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩ :=
    ⟨(l.fiber.down.as ≫ q.fiber.π).op,
      𝟙 ((Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩
  let fa : (⟨l.base.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩ :
        Z.Grothendieck) ⟶
      ⟨l'.base.base, (Z.map (l'.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩ :=
    ⟨a.base.base, mapCompF.inv.toNatTrans.app x ≫ eqToHom hE⟩
  have hcomp : (κl ≫ fa).fiber = eqToHom hE := by
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
    change mapCompF.hom.toNatTrans.app x ≫
      (Z.map a.base.base.toLoc).toFunctor.map (𝟙 _) ≫
        (mapCompF.inv.toNatTrans.app x ≫ eqToHom hE) = eqToHom hE
    rw [(Z.map a.base.base.toLoc).toFunctor.map_id]
    have hid : 𝟙 ((Z.map a.base.base.toLoc).toFunctor.obj
          ((Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)) ≫
        (mapCompF.inv.toNatTrans.app x ≫ eqToHom hE) =
        mapCompF.inv.toNatTrans.app x ≫ eqToHom hE := Category.id_comp _
    rw [hid, ← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app mapCompF x, Category.id_comp]
    rfl
  change eqToHom hE.symm ≫ (κl ≫ fa).fiber = 𝟙 _
  rw [hcomp, eqToHom_trans, eqToHom_refl]

private noncomputable def trivialPullbackFunctor {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (x : Z.obj ⟨op q.base⟩) :
    SchemeActionLabels G ((torsorTotalSpace G).obj q) ⥤
      ((trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup
        (yonedaGrp.map (𝟙 G))).action.Grothendieck where
  obj l := ⟨l.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩
  map {l l'} a := ⟨a.base,
    (Z.mapComp (l.fiber.down.as ≫ q.fiber.π).op.toLoc a.base.base.toLoc).inv.toNatTrans.app x ≫
      eqToHom (congrArg (fun u' : op q.base ⟶ l'.base.base =>
        (Z.map u'.toLoc).toFunctor.obj x) (trivialPullback_op G q a))⟩
  map_id l := by
    let : ∀ b : LocallyDiscrete (Over S)ᵒᵖ, IsGroupoid (Z.obj b) := fun b => hZ b.as
    refine trivialActionForgetLabels_hom_ext G Z rfl ?_
    rw [(trivialActionForgetLabels G Z).map_id]
    refine groth_cancel (P := Z)
      (⟨(l.fiber.down.as ≫ q.fiber.π).op,
        𝟙 ((Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩ :
        (⟨op q.base, x⟩ : Z.Grothendieck) ⟶
          ⟨l.base.base, (Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩)
      _ (𝟙 _) rfl ?_
    rw [Category.comp_id]
    exact trivialPullback_kappa_nat G Z q x (𝟙 l)
  map_comp {l₁ l₂ l₃} a b := by
    let : ∀ b : LocallyDiscrete (Over S)ᵒᵖ, IsGroupoid (Z.obj b) := fun b => hZ b.as
    refine trivialActionForgetLabels_hom_ext G Z rfl ?_
    refine groth_cancel (P := Z)
      (⟨(l₁.fiber.down.as ≫ q.fiber.π).op,
        𝟙 ((Z.map (l₁.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩ :
        (⟨op q.base, x⟩ : Z.Grothendieck) ⟶
          ⟨l₁.base.base, (Z.map (l₁.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x⟩)
      _ _ rfl ?_
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
      trivialPullback_kappa_nat G Z q x (a ≫ b),
      trivialPullback_kappa_nat G Z q x a, trivialPullback_kappa_nat G Z q x b]

/-- Pull an object of `Z` back along a torsor to obtain a coherent equivariant map for the
restricted trivial action, together with its canonical cocone. -/
noncomputable def trivialPullbackEquivariantMap {S : Scheme.{u}} (G : Grp (Over S))
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (q : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (x : Z.obj ⟨op q.base⟩) :
    let A' := (trivialCoherentAction (yonedaGrp.obj G) Z).restrictGroup (yonedaGrp.map (𝟙 G))
    { φ : CoherentEquivariantMaps G A' ((torsorTotalSpace G).obj q) //
      ∃ κ : ∀ l : SchemeActionLabels G ((torsorTotalSpace G).obj q),
          (⟨op q.base, x⟩ : Z.Grothendieck) ⟶
            (trivialActionForgetLabels G Z).obj (φ.val.obj l),
        (∀ l, (κ l).base = (l.fiber.down.as ≫ q.fiber.π).op ≫
          eqToHom (congrArg (fun V : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) =>
            V.base) (Functor.congr_obj φ.property l).symm)) ∧
        (∀ {l l'} (a : l ⟶ l'),
          κ l ≫ (trivialActionForgetLabels G Z).map (φ.val.map a) = κ l') } :=
  ⟨⟨trivialPullbackFunctor G Z hZ q x, rfl⟩,
   ⟨fun l => ⟨(l.fiber.down.as ≫ q.fiber.π).op,
      𝟙 ((Z.map (l.fiber.down.as ≫ q.fiber.π).op.toLoc).toFunctor.obj x)⟩,
    fun _ => (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (eqToHom_refl _ _).symm),
    fun a => trivialPullback_kappa_nat G Z q x a⟩⟩

lemma coGrothendieck_eq_of_reverse_eq {C : Type*} [Category* C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [∀ V, IsGroupoid (Z.obj V)]
    {a b : Z.CoGrothendieck} {f g : a ⟶ b}
    (h : (⟨f.base.op, inv f.fiber⟩ : (⟨op b.base, b.fiber⟩ : Z.Grothendieck) ⟶ ⟨op a.base, a.fiber⟩) =
         ⟨g.base.op, inv g.fiber⟩) : f = g := by
  rcases f with ⟨fb, ff⟩
  rcases g with ⟨gb, gf⟩
  have hb : fb = gb := Quiver.Hom.op_inj (congrArg Pseudofunctor.Grothendieck.Hom.base h)
  subst hb
  have hf : inv ff = inv gf := eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h).2
  have hf' : ff = gf := IsIso.inv_eq_inv.1 hf
  subst hf'
  rfl

private lemma toPseudofunctor_comp_id_map {C : Type*} [Category* C]
    (K : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}) {x y : C} (f : x ⟶ y) :
    (K.toPseudofunctor.comp (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').map f.op.toLoc =
      K.map f.op := rfl

lemma stackActionQuotientTotal_fiber_eq {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {q₁ q₂ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (f : q₁ ⟶ q₂) (φ : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj q₂)) :
    ((((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').map f.op.toLoc).toFunctor.obj φ =
    (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map f)).obj φ := by
  have h1 := toPseudofunctor_comp_id_map
    ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A) f
  rw [h1]
  exact coherentEquivariantMapsFunctor_map_op_obj G A ((torsorTotalSpace G).map f) φ

end HodgeAtoms.Stack
