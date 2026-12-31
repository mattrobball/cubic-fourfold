module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.action_at_point.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant_map_chart_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.translate_loop.api

/-!
# A point of a chart isomorphic to its translates
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The map of stacks given by a map of schemes over the base. -/
local notation "sch(" f ")" => ofPresheafHom (yoneda.map (CommaMorphism.left f))
/-- The value of a map from a scheme to a stack at a point of the scheme. -/
local notation "pt(" p "; " V ", " v ")" =>
  (Pseudofunctor.StrongTrans.app p ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk v))
/-- The map from `G ×_S W` to `G ×_S X`. -/
local notation "GLift(" G ", " X ", " W ")" =>
  actionProductLiftOfSchemes G W (fst (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left
    (snd (Grp.X G) Chart(W, StackOver.toBase (OnBase X))).left ((Over.w _).trans (Over.w _).symm)
/-- The restriction of a labelled diagram to the trivial labels. -/
local notation "res(" H "; " act ")" =>
  (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor.comp act

/-- A chart `W` of the stack given by `Y` is given by an object of `Y` over `W`, whose pullback along
a map `x` to `W` is the point `x` of the chart. -/
theorem exists_chart_object {S : Scheme.{u}} (Y : FppfSliceStack S)
    (W : SchemeChartEtaleObjectData (OnBase Y).X.toSchPseudofunctor) :
    ∃ y₀ : Y.val.obj ⟨op Chart(W, (OnBase Y).toBase)⟩,
      ∀ (V : Over S) (x : V ⟶ Chart(W, (OnBase Y).toBase)),
        Nonempty (pt(W.toX; V.left, x.left) ≅ SliceExtension.mk (F := Y.val) V.hom
          ((Y.val.map x.op.toLoc).toFunctor.obj y₀)) := by
  obtain ⟨g, y, hy⟩ : ∃ (g : W.U ⟶ S) (y : Y.val.obj ⟨op (Over.mk g)⟩),
      pt(W.toX; W.U, 𝟙 W.U) = SliceExtension.mk (F := Y.val) g y :=
    ⟨_, _, (SliceExtension.mk_eta (F := Y.val) pt(W.toX; W.U, 𝟙 W.U)).symm⟩
  have hg : schemeChartToBase W (OnBase Y).toBase = g := by
    have h1 := congrArg (fun φ : StackInGroupoids.Hom (schemeStack W.U) (schemeStack S) =>
      (φ.app ⟨op W.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W.U))))
      (schemeChartToX_vcomp_toBase W (OnBase Y).toBase)
    have h2 := (congrArg ((OnBase Y).toBase.app ⟨op W.U⟩).toFunctor.obj hy).trans
      (StackOver.ofSlice_toBase_mk Y.property.1 Y.property.2 g y)
    have h3 := congrArg (fun a : (schemeStack S).toSchPseudofunctor.obj ⟨op W.U⟩ => a.down.as)
      (h1.symm.trans h2)
    exact (Category.id_comp _).symm.trans h3
  subst hg
  refine ⟨y, fun V x => ?_⟩
  obtain ⟨j⟩ := nonempty_schemeStack_map_point_iso W.toX x.left
  exact ⟨j ≪≫ eqToIso (congrArg
    (((OnBase Y).X.toSchPseudofunctor.map ⟨x.left.op⟩).toFunctor.obj) hy) ≪≫
      eqToIso (Stack.pullObj_mk (F := Y.val) x y).symm⟩

/-- Let a group scheme `H` act on `Y`, and let `x` be a map from `T` to a chart of `Y`. If the point
`x` of the chart is isomorphic, over `H × T`, to its translate by the universal point of `H`, then the
object of `Y` over `T` given by `x` has, over `H × T`, an arrow to itself whose label is the universal
point of `H`. -/
theorem exists_loop_of_chart_cell {S : Scheme.{u}} {H : Grp (Over S)} (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
    (W : SchemeChartEtaleObjectData (OnBase Y).X.toSchPseudofunctor)
    (T : Over S) (x : T ⟶ Chart(W, (OnBase Y).toBase))
    (hx : Nonempty (Cell(schemeStack (H.X ⊗ T).left, (OnBase Y).X;
      sch(snd _ _ ≫ x).vcomp W.toX, sch(H.X ◁ x).vcomp
        (GLift(H, Y, W).vcomp (coherentActionMorphism (X := Y) B).left)))) :
    ∃ y : Y.val.obj ⟨op T⟩,
      Nonempty (pt(W.toX; T.left, x.left) ≅ SliceExtension.mk (F := Y.val) T.hom y) ∧
      ∃ n : (actionFiberInclusion B (H.X ⊗ T)).obj
            ((Y.val.map (snd H.X T).op.toLoc).toFunctor.obj y) ⟶
          (actionFiberInclusion B (H.X ⊗ T)).obj
            ((Y.val.map (snd H.X T).op.toLoc).toFunctor.obj y),
        n.base = eqToHom (actionFiberInclusion_obj_base B (H.X ⊗ T) _) ≫
          Stack.singleObjSectionLabel (P := yonedaGrp.obj H) (op (H.X ⊗ T)) (fst H.X T) ≫
            eqToHom (actionFiberInclusion_obj_base B (H.X ⊗ T) _).symm := by
  obtain ⟨y₀, hy₀⟩ := exists_chart_object Y W
  obtain ⟨F, hG, hS⟩ := Y
  obtain ⟨act, hr⟩ := B
  change _ = F at hr
  subst hr
  let Y₀ : FppfSliceStack S := ⟨res(H; act), hG, hS⟩
  let P : Over S := H.X ⊗ T
  let s : P ⟶ Chart(W, (OnBase Y₀).toBase) := snd H.X T ≫ x
  let k : P.left ⟶ (H.X ⊗ Chart(W, (OnBase Y₀).toBase)).left := 𝟙 _ ≫ (H.X ◁ x).left
  let y₁ := ((res(H; act)).map s.op.toLoc).toFunctor.obj y₀
  let m : (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op P) ⟶
    (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op P) := ⟨𝟙 _, fst H.X T⟩
  refine ⟨((res(H; act)).map x.op.toLoc).toFunctor.obj y₀, hy₀ T x, ?_⟩
  obtain ⟨c⟩ := hx
  -- the two sides of the given isomorphism, at the identity of `H × T`
  have e₀ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op P.left⟩)).app
    (ULift.up (Discrete.mk (𝟙 P.left)))
  obtain ⟨e₁⟩ := hy₀ P s
  have hk₁ : k ≫ (fst H.X Chart(W, (OnBase Y₀).toBase)).left = (fst H.X T).left := by
    dsimp only [k]
    rw [Category.id_comp, ← Over.comp_left, whiskerLeft_fst]
  have hk₂ : k ≫ (snd H.X Chart(W, (OnBase Y₀).toBase)).left = s.left := by
    dsimp only [k]
    rw [Category.id_comp, ← Over.comp_left, whiskerLeft_snd]
  have h₁ : Nonempty ((pt(GLift(H, Y₀, W); P.left, k)).fst ≅
      ULift.up (Discrete.mk (fst H.X T).left)) :=
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (actionProductLiftOfSchemes_fstIso (X := Y₀) H W
        (fst H.X Chart(W, (OnBase Y₀).toBase)).left (snd H.X Chart(W, (OnBase Y₀).toBase)).left
          ((Over.w _).trans (Over.w _).symm)) ⟨op P.left⟩)).app _ ≪≫
      eqToIso (congrArg (fun l => ULift.up (Discrete.mk l)) hk₁)⟩
  have h₂ : Nonempty ((pt(GLift(H, Y₀, W); P.left, k)).snd ≅
      SliceExtension.mk (F := res(H; act)) P.hom y₁) :=
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (actionProductLiftOfSchemes_sndIso (X := Y₀) H W
        (fst H.X Chart(W, (OnBase Y₀).toBase)).left (snd H.X Chart(W, (OnBase Y₀).toBase)).left
          ((Over.w _).trans (Over.w _).symm)) ⟨op P.left⟩)).app _ ≪≫
      eqToIso (congrArg (fun l => pt(W.toX; P.left, l)) hk₂) ≪≫ e₁⟩
  obtain ⟨a⟩ := nonempty_coherentActionMorphism_obj_iso act hG hS P (fst H.X T) y₁ _ h₁ h₂
  have d : SliceExtension.mk (F := res(H; act)) P.hom y₁ ≅
      SliceExtension.mk (F := res(H; act)) P.hom ((act.map ⟨m⟩).toFunctor.obj y₁) :=
    e₁.symm ≪≫ eqToIso (congrArg (fun l => pt(W.toX; P.left, l)) (Category.id_comp s.left).symm) ≪≫
      e₀ ≪≫ a
  let b : y₁ ≅ (act.map ⟨m⟩).toFunctor.obj y₁ :=
    (inclFibre (F := res(H; act)) P.left P.hom).preimageIso d
  let q : y₁ ≅ ((res(H; act)).map (snd H.X T).op.toLoc).toFunctor.obj
      (((res(H; act)).map x.op.toLoc).toFunctor.obj y₀) :=
    (Cat.Hom.toNatIso ((res(H; act)).mapComp x.op.toLoc (snd H.X T).op.toLoc)).app y₀
  exact exists_loop_of_translate act P m _
    (((act.map ⟨m⟩).toFunctor.map q.inv) ≫ b.inv ≫ q.hom)

end HodgeAtoms
