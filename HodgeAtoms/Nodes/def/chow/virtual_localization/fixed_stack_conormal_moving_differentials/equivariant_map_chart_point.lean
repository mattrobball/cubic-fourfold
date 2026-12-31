module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.action_at_point.api

public noncomputable section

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
/-- The scheme of a chart, over the base. -/
local notation "Chart(" W ", " b ")" => Over.mk (schemeChartToBase W b)
/-- The value of a map from a scheme to a stack at a point of the scheme. -/
local notation "pt(" p "; " V ", " v ")" =>
  (Pseudofunctor.StrongTrans.app p ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk v))
/-- The restriction of a labelled diagram to the trivial labels. -/
local notation "res(" H "; " act ")" =>
  (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor.comp act

/-- The value of a map `p` from a scheme `U` to a stack at a point `v` of `U` is the restriction
along `v` of its value at the identity. -/
theorem nonempty_schemeStack_map_point_iso {X : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X) (v : V ⟶ U) :
    Nonempty (pt(p; V, v) ≅ (X.toSchPseudofunctor.map ⟨v.op⟩).toFunctor.obj pt(p; U, 𝟙 U)) := by
  have h : ((schemeStack U).toSchPseudofunctor.map ⟨v.op⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 U))) = ULift.up (Discrete.mk v) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
    erw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
  exact ⟨eqToIso (congrArg (p.app ⟨op V⟩).toFunctor.obj h.symm) ≪≫
    (Cat.Hom.toNatIso (p.naturality ⟨v.op⟩)).app _⟩

/-- Let `W` be a chart of `Y` with an action of `H`, and let `f` be a coherent equivariant map from
`W` to `Y` whose value at the identity of `W` is the point of the chart. Then the value of `f` at
every point `x` of `W` is the point of `Y` given by `x` and the chart. -/
theorem chart_point_iso_of_equivariantMap {S : Scheme.{u}} {H : Grp (Over S)}
    (Y : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
    (W : SchemeChartEtaleObjectData (OnBase Y).X.toSchPseudofunctor)
    (M : ModObj H.X Chart(W, (OnBase Y).toBase))
    (f : CoherentEquivariantMaps H B { X := Chart(W, (OnBase Y).toBase), mod := M })
    (hf : Nonempty (pt(W.toX; W.U, 𝟙 W.U) ≅
      SliceExtension.mk (F := Y.val) (schemeChartToBase W (OnBase Y).toBase)
        (Stack.coherentEquivariantMap_at H B _ _ (𝟙 _) f)))
    (V : Over S) (x : V ⟶ Chart(W, (OnBase Y).toBase)) :
    Nonempty (pt(W.toX; V.left, x.left) ≅ SliceExtension.mk (F := Y.val) V.hom
      (Stack.coherentEquivariantMap_at H B _ V x f)) := by
  obtain ⟨F, hG, hS⟩ := Y
  obtain ⟨act, hr⟩ := B
  change _ = F at hr
  subst hr
  obtain ⟨T, ⟨⟨⟩⟩, g⟩ := V
  obtain ⟨l, hl, rfl⟩ : ∃ (l : T ⟶ W.U) (hl : l ≫ schemeChartToBase W (StackOver.ofSlice (res(H; act)) hG hS).toBase = g),
      x = Over.homMk l hl := ⟨x.left, Over.w x, rfl⟩
  subst hl
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := nonempty_schemeStack_map_point_iso W.toX l
  obtain ⟨k⟩ := coherentEquivariantMap_at_restrict act hG f (Over.homMk l rfl :
    Over.mk (l ≫ schemeChartToBase W (StackOver.ofSlice (res(H; act)) hG hS).toBase) ⟶
      Chart(W, (StackOver.ofSlice (res(H; act)) hG hS).toBase)) (𝟙 _)
  rw [Category.comp_id] at k
  exact ⟨j ≪≫ ((sliceExtension _).map ⟨l.op⟩).toFunctor.mapIso i ≪≫
    (inclFibre (F := res(H; act)) T
      (l ≫ schemeChartToBase W (StackOver.ofSlice (res(H; act)) hG hS).toBase)).mapIso k⟩

/-- Let `W` be a chart of `Y` with an action of `H`, and let `f` be a coherent equivariant map from
`W` to `Y` whose value at the identity of `W` is the point of the chart. The action of `H` on `Y`
sends the point `(h, x)` of `H × W` to the value of `f` at `h • x`. -/
theorem coherentActionMorphism_point_at {S : Scheme.{u}} {H : Grp (Over S)} (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
    (W : SchemeChartEtaleObjectData (OnBase Y).X.toSchPseudofunctor)
    (M : ModObj H.X Chart(W, (OnBase Y).toBase))
    (f : CoherentEquivariantMaps H B { X := Chart(W, (OnBase Y).toBase), mod := M })
    (hf : Nonempty (pt(W.toX; W.U, 𝟙 W.U) ≅
      SliceExtension.mk (F := Y.val) (schemeChartToBase W (OnBase Y).toBase)
        (Stack.coherentEquivariantMap_at H B _ _ (𝟙 _) f)))
    (V : Over S) (h : V ⟶ H.X) (x : V ⟶ Chart(W, (OnBase Y).toBase)) :
    Nonempty (((coherentActionMorphism (X := Y) B).left.app ⟨op V.left⟩).toFunctor.obj
        pt(actionProductLiftOfSchemes (X := Y) H W h.left x.left (h.w.trans x.w.symm);
          V.left, 𝟙 V.left) ≅
      SliceExtension.mk (F := Y.val) V.hom
        (Stack.coherentEquivariantMap_at H B _ V
          (lift h x ≫ γ[H.X, Chart(W, (OnBase Y).toBase)]) f)) := by
  obtain ⟨c⟩ := chart_point_iso_of_equivariantMap Y B W M f hf V x
  obtain ⟨F, hG, hS⟩ := Y
  obtain ⟨act, hr⟩ := B
  change _ = F at hr
  subst hr
  let F₀ := (yonedaGrp.obj H).singleObjSection.toFunctor.toPseudofunctor.comp act
  let Y₀ : FppfSliceStack S := ⟨F₀, hG, hS⟩
  have h₁ : Nonempty ((pt(actionProductLiftOfSchemes (X := Y₀) H W h.left x.left
      (h.w.trans x.w.symm); V.left, 𝟙 V.left)).fst ≅ ULift.up (Discrete.mk h.left)) :=
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (actionProductLiftOfSchemes_fstIso (X := Y₀) H W h.left x.left (h.w.trans x.w.symm))
        ⟨op V.left⟩)).app _ ≪≫ eqToIso (congrArg (fun k => ULift.up (Discrete.mk k))
          (Category.id_comp h.left))⟩
  have h₂ : Nonempty ((pt(actionProductLiftOfSchemes (X := Y₀) H W h.left x.left
      (h.w.trans x.w.symm); V.left, 𝟙 V.left)).snd ≅ SliceExtension.mk (F := F₀) V.hom
        (Stack.coherentEquivariantMap_at H ⟨act, rfl⟩ _ V x f)) :=
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (actionProductLiftOfSchemes_sndIso (X := Y₀) H W h.left x.left (h.w.trans x.w.symm))
        ⟨op V.left⟩)).app _ ≪≫ eqToIso (congrArg (fun k => pt(W.toX; V.left, k))
          (Category.id_comp x.left)) ≪≫ c⟩
  obtain ⟨a⟩ := nonempty_coherentActionMorphism_obj_iso act hG hS V h _ _ h₁ h₂
  obtain ⟨k⟩ := coherentEquivariantMap_at_translate act hG f h x
  exact ⟨a ≪≫ (inclFibre (F := F₀) V.left V.hom).mapIso k⟩

end HodgeAtoms
