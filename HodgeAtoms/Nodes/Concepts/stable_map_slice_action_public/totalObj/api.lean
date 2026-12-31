module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_private.helpers_0
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberMap
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.totalObj

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v







/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/





/-- For an object of the contravariant Grothendieck construction and a `T`-point over its
slice base, the induced total-category action sends the identity arrow to the identity of
the acted object. -/
theorem StrictSliceGroupAction.totalMap_id {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) (a : Pseudofunctor.CoGrothendieck F)
    (ga : (yonedaGrp.obj T).obj (op a.base))
    (hga : (yonedaGrp.obj T).map (𝟙 a.base).op ga = ga) :
    act.totalMap (𝟙 a) hga = 𝟙 (act.totalObj a ga) := by
  have hHomExt : ∀ {x y : Pseudofunctor.CoGrothendieck F} {f g : x ⟶ y},
      f.base = g.base → HEq f.fiber g.fiber → f = g := by
    intro x y f g hb hf; cases f; cases g; simp only at hb hf; subst hb; subst hf; rfl
  refine hHomExt rfl (heq_of_eq ?_)
  change ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map
      ((F.mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber) ≫ eqToHom _ =
    (F.mapId ⟨op a.base⟩).inv.toNatTrans.app
      (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.obj a.fiber)
  rw [act.act_mapId a.base ga a.fiber, Category.assoc]
  have hcancel : ∀ {z x y : F.obj ⟨op a.base⟩} (f : z ⟶ x) (h1 : x = y) (h2 : y = x),
      f ≫ eqToHom h1 ≫ eqToHom h2 = f := by
    intro z x y f h1 h2; subst h1; simp
  exact hcancel _ _ _

/-- For composable total-category arrows and group points compatible by restriction along
each arrow and their composite, acting on the composite agrees with composing the two
induced total-category arrows. -/
theorem StrictSliceGroupAction.totalMap_comp {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {a b c : Pseudofunctor.CoGrothendieck F}
    (α : a ⟶ b) (β : b ⟶ c)
    {ga : (yonedaGrp.obj T).obj (op a.base)}
    {gb : (yonedaGrp.obj T).obj (op b.base)}
    {gc : (yonedaGrp.obj T).obj (op c.base)}
    (hα : (yonedaGrp.obj T).map α.base.op gb = ga)
    (hβ : (yonedaGrp.obj T).map β.base.op gc = gb)
    (hcomp : (yonedaGrp.obj T).map (α ≫ β).base.op gc = ga) :
    act.totalMap (α ≫ β) hcomp = act.totalMap α hα ≫ act.totalMap β hβ := by
  have hHomExt : ∀ {x y : Pseudofunctor.CoGrothendieck F} {f g : x ⟶ y},
      f.base = g.base → HEq f.fiber g.fiber → f = g := by
    intro x y f g hb hf; cases f; cases g; simp only at hb hf; subst hb; subst hf; rfl
  refine hHomExt rfl (heq_of_eq ?_)
  change ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map
      (α.fiber ≫ (F.map α.base.op.toLoc).toFunctor.map β.fiber ≫
        (F.mapComp β.base.op.toLoc α.base.op.toLoc).inv.toNatTrans.app c.fiber) ≫
      eqToHom _ =
    (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map α.fiber ≫
        eqToHom _) ≫
      (F.map α.base.op.toLoc).toFunctor.map
        (((act.fiberAction_V b.base ▸ (act.fiberAction b.base).ρ gb).asHom).toFunctor.map β.fiber ≫
          eqToHom _) ≫
      (F.mapComp β.base.op.toLoc α.base.op.toLoc).inv.toNatTrans.app
        (((act.fiberAction_V c.base ▸ (act.fiberAction c.base).ρ gc).asHom).toFunctor.obj c.fiber)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc]
  congr 1
  have hpull_α :
      ((act.fiberAction_V b.base ▸ (act.fiberAction b.base).ρ gb).asHom).toFunctor ⋙
          (F.map α.base.op.toLoc).toFunctor =
        (F.map α.base.op.toLoc).toFunctor ⋙
          ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor := by
    simpa only [hα] using act.act_pull α.base gb
  have hnat_β := Functor.congr_hom hpull_α.symm β.fiber
  change ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map
        ((F.map α.base.op.toLoc).toFunctor.map β.fiber) =
      eqToHom _ ≫ (F.map α.base.op.toLoc).toFunctor.map
        (((act.fiberAction_V b.base ▸ (act.fiberAction b.base).ρ gb).asHom).toFunctor.map β.fiber) ≫
        eqToHom _ at hnat_β
  have hcomp_act := act.act_mapComp β.base α.base gc c.fiber
  have hga_eq : (yonedaGrp.obj T).map (α.base ≫ β.base).op gc = ga := hcomp
  have hcomp_act' :
      ((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga).asHom).toFunctor.map
          ((F.mapComp β.base.op.toLoc α.base.op.toLoc).inv.toNatTrans.app c.fiber) ≫
        eqToHom (by
          have h := congrArg (fun H => H.obj c.fiber) (act.act_pull (α.base ≫ β.base) gc)
          rw [hga_eq] at h
          exact h.symm) =
      eqToHom (by
        have h1 := congrArg (fun H => H.obj c.fiber) (act.act_pull β.base gc)
        have h2 := congrArg (fun H => H.obj ((F.map β.base.op.toLoc).toFunctor.obj c.fiber))
          (act.act_pull α.base ((yonedaGrp.obj T).map β.base.op gc))
        have h3 := congrArg ((F.map α.base.op.toLoc).toFunctor.obj) h1
        rw [hβ] at h2 h3
        have h4 : (yonedaGrp.obj T).map α.base.op gb = ga := hα
        rw [h4] at h2
        exact h2.symm.trans h3.symm) ≫
        (F.mapComp β.base.op.toLoc α.base.op.toLoc).inv.toNatTrans.app
          (((act.fiberAction_V c.base ▸ (act.fiberAction c.base).ρ gc).asHom).toFunctor.obj c.fiber) := by
    cases hga_eq
    rw [hcomp_act]
    have hcancel : ∀ {w z x y : F.obj ⟨op a.base⟩} (e : w = z) (f : z ⟶ x)
        (h1 : x = y) (h2 : y = x),
        (eqToHom e ≫ f ≫ eqToHom h1) ≫ eqToHom h2 = eqToHom e ≫ f := by
      intro w z x y e f h1 h2; subst h1; simp
    exact hcancel _ _ _ _
  rw [hcomp_act', hnat_β]
  simp only [Category.assoc]
  congr 1; congr 1
  have hmid : ∀ {u v : F.obj ⟨op b.base⟩} {y w : F.obj ⟨op a.base⟩}
      (h1 : (F.map α.base.op.toLoc).toFunctor.obj u = y)
      (h2 : y = (F.map α.base.op.toLoc).toFunctor.obj v)
      (h3 : u = v) (f : (F.map α.base.op.toLoc).toFunctor.obj v ⟶ w),
      eqToHom h1 ≫ eqToHom h2 ≫ f = (F.map α.base.op.toLoc).toFunctor.map (eqToHom h3) ≫ f := by
    intro u v y w h1 h2 h3 f; subst h3; subst h1; simp
  exact hmid _ _ _ _

/-- Acting on the chosen Cartesian lift of a map in `Over S` agrees with pulling back the
acted object, using strict pullback compatibility for the restricted `T`-point. -/
theorem StrictSliceGroupAction.totalMap_cartesianLift {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {U' U : Over S} (f : U' ⟶ U)
    (x : F.obj ⟨op U⟩) (g : (yonedaGrp.obj T).obj (op U)) :
    act.totalMap (Pseudofunctor.CoGrothendieck.cartesianLift x f) rfl =
      eqToHom (congrArg (fun y => (⟨U', y⟩ : Pseudofunctor.CoGrothendieck F))
        (congrArg (fun H => H.obj x) (act.act_pull f g)).symm) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj x) f := by
  have hHomExt : ∀ {x y : Pseudofunctor.CoGrothendieck F} {f g : x ⟶ y},
      f.base = g.base → HEq f.fiber g.fiber → f = g := by
    intro x y f g hb hf; cases f; cases g; simp only at hb hf; subst hb; subst hf; rfl
  have hEq : ∀ {b c : Over S} {y₁ y₂ : F.obj ⟨op b⟩} (e : y₁ = y₂)
      {z : F.obj ⟨op c⟩}
      (α : (⟨b, y₂⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨c, z⟩),
      eqToHom (congrArg (fun y => (⟨b, y⟩ : Pseudofunctor.CoGrothendieck F)) e) ≫ α =
        ⟨α.base, eqToHom e ≫ α.fiber⟩ := by
    intro b c y₁ y₂ e z α
    subst e
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  refine Eq.trans ?_ (hEq (congrArg (fun H => H.obj x) (act.act_pull f g)).symm
    (Pseudofunctor.CoGrothendieck.cartesianLift
      (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj x) f)).symm
  refine hHomExt rfl (heq_of_eq ?_)
  change ((act.fiberAction_V U' ▸ (act.fiberAction U').ρ ((yonedaGrp.obj T).map f.op g)).asHom).toFunctor.map
        (𝟙 ((F.map f.op.toLoc).toFunctor.obj x)) ≫ eqToHom _ =
      eqToHom _ ≫ 𝟙 ((F.map f.op.toLoc).toFunctor.obj
        (((act.fiberAction_V U ▸ (act.fiberAction U).ρ g).asHom).toFunctor.obj x))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]









/-- Successive action on total-category morphisms equals action by the product. -/
theorem StrictSliceGroupAction.totalMap_mul {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : StrictSliceGroupAction T F) {a b : Pseudofunctor.CoGrothendieck F}
    (φ : a ⟶ b)
    (ga₁ ga₂ : (yonedaGrp.obj T).obj (op a.base))
    (gb₁ gb₂ : (yonedaGrp.obj T).obj (op b.base))
    (h₂ : (yonedaGrp.obj T).map φ.base.op gb₂ = ga₂)
    (h₁ : (yonedaGrp.obj T).map φ.base.op gb₁ = ga₁)
    (h₁₂ : (yonedaGrp.obj T).map φ.base.op (gb₁ * gb₂) = ga₁ * ga₂) :
    HEq (act.totalMap (act.totalMap φ h₂) h₁) (act.totalMap φ h₁₂) := by
  have hmul : ∀ (U : Over S) (g₁ g₂ : (yonedaGrp.obj T).obj (op U)),
      ((act.fiberAction_V U ▸ (act.fiberAction U).ρ (g₁ * g₂)).asHom).toFunctor =
        ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₂).asHom).toFunctor ⋙
          ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₁).asHom).toFunctor := by
    intro U g₁ g₂
    rw [map_mul]
    have aux : ∀ {C D : Cat.{u, u + 1}} (h : C = D) (f₁ f₂ : End C),
        ((h ▸ (f₁ * f₂)).asHom).toFunctor =
          ((h ▸ f₂).asHom).toFunctor ⋙ ((h ▸ f₁).asHom).toFunctor := by
      intro C D h f₁ f₂; subst h; rfl
    exact aux (act.fiberAction_V U) _ _
  have hobj (z : Pseudofunctor.CoGrothendieck F) (g₁ g₂ : (yonedaGrp.obj T).obj (op z.base)) :
      act.totalObj (act.totalObj z g₂) g₁ = act.totalObj z (g₁ * g₂) := by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq (congrArg (fun H => H.obj z.fiber) (hmul z.base g₁ g₂).symm)
  have hrec : ∀ {x y x' y' : Pseudofunctor.CoGrothendieck F}
      (hx : x = x') (hy : y = y') (α : x ⟶ y) (β : x' ⟶ y'),
      α.base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hx) ≫ β.base ≫
        eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hy.symm) →
      HEq α.fiber β.fiber → HEq α β := by
    intro x y x' y' hx hy α β hbase hfib
    subst hx; subst hy
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hbase
    cases α; cases β; dsimp at hbase hfib
    subst hbase; cases hfib; exact HEq.rfl
  refine hrec (hobj a _ _) (hobj b _ _) _ _ (by
    change φ.base = eqToHom rfl ≫ φ.base ≫ eqToHom rfl
    simp) ?_
  have hcomp_eq : ∀ {w₁ w₂ w₃ : F.obj ⟨op a.base⟩} (f : w₁ ⟶ w₂) (e : w₂ = w₃),
      HEq (f ≫ eqToHom e) f := by
    intro _ _ _ f e
    subst e
    simp
  have hmap {H K : F.obj ⟨op a.base⟩ ⥤ F.obj ⟨op a.base⟩}
      (hHK : H = K) {X Y : F.obj ⟨op a.base⟩} (f : X ⟶ Y) :
      HEq (H.map f) (K.map f) := by
    subst hHK
    rfl
  have hmap_comp (H : F.obj ⟨op a.base⟩ ⥤ F.obj ⟨op a.base⟩)
      {W X Y Z : F.obj ⟨op a.base⟩} (f : W ⟶ X) (p : X = Y) (q : H.obj Y = Z) :
      HEq (H.map (f ≫ eqToHom p) ≫ eqToHom q) (H.map f) := by
    subst Y
    subst Z
    simp
  change HEq (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga₁).asHom).toFunctor.map
        (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ ga₂).asHom).toFunctor.map φ.fiber ≫
          eqToHom _) ≫
      eqToHom _)
      (((act.fiberAction_V a.base ▸ (act.fiberAction a.base).ρ (ga₁ * ga₂)).asHom).toFunctor.map
        φ.fiber ≫ eqToHom _)
  exact (hmap_comp _ _ _ _).trans
    ((hmap (hmul a.base ga₁ ga₂).symm φ.fiber).trans (hcomp_eq _ _).symm)


/-- Successive action on projection-fiber morphisms equals action by the product. -/
@[blueprint "HodgeAtoms.StrictSliceGroupAction.fiberMap_mul"]
theorem GroupPresheafSliceAction.fiberMap_mul {C : Type v} [Category.{u, v} C]
    {S : C} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (act : GroupPresheafSliceAction G F) {V : C} {a b : (totalProj F).Fiber V}
    (φ : a ⟶ b)
    (ga₁ ga₂ : G.obj (op a.1.base))
    (gb₁ gb₂ : G.obj (op b.1.base))
    (h₂ : G.map φ.1.base.op gb₂ = ga₂)
    (h₁ : G.map φ.1.base.op gb₁ = ga₁)
    (h₁₂ : G.map φ.1.base.op (gb₁ * gb₂) = ga₁ * ga₂) :
    HEq (act.fiberMap (act.fiberMap φ h₂) h₁) (act.fiberMap φ h₁₂) := by
  have hmul : ∀ (U : Over S) (g₁ g₂ : G.obj (op U)),
      ((act.fiberAction_V U ▸ (act.fiberAction U).ρ (g₁ * g₂)).asHom).toFunctor =
        ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₂).asHom).toFunctor ⋙
          ((act.fiberAction_V U ▸ (act.fiberAction U).ρ g₁).asHom).toFunctor := by
    intro U g₁ g₂
    rw [map_mul]
    have aux : ∀ {D E : Cat.{u, u + 1}} (h : D = E) (f₁ f₂ : End D),
        ((h ▸ (f₁ * f₂)).asHom).toFunctor =
          ((h ▸ f₂).asHom).toFunctor ⋙ ((h ▸ f₁).asHom).toFunctor := by
      intro D E h f₁ f₂; subst h; rfl
    exact aux (act.fiberAction_V U) _ _
  have hobj (z : Pseudofunctor.CoGrothendieck F) (g₁ g₂ : G.obj (op z.base)) :
      act.totalObj (act.totalObj z g₂) g₁ = act.totalObj z (g₁ * g₂) := by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq (congrArg (fun H => H.obj z.fiber) (hmul z.base g₁ g₂).symm)
  have hrec : ∀ {x y x' y' : Pseudofunctor.CoGrothendieck F}
      (hx : x = x') (hy : y = y') (α : x ⟶ y) (β : x' ⟶ y'),
      α.base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hx) ≫ β.base ≫
        eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hy.symm) →
      HEq α.fiber β.fiber → HEq α β := by
    intro x y x' y' hx hy α β hbase hfib
    subst hx; subst hy
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hbase
    cases α; cases β; dsimp at hbase hfib
    subst hbase; cases hfib; exact HEq.rfl
  have htotal : HEq (act.totalMap (act.totalMap φ.1 h₂) h₁)
      (act.totalMap φ.1 h₁₂) := by
    have hcomp_eq : ∀ {w₁ w₂ w₃ : F.obj ⟨op a.1.base⟩} (f : w₁ ⟶ w₂) (e : w₂ = w₃),
        HEq (f ≫ eqToHom e) f := by
      intro _ _ _ f e
      subst e
      simp
    have hmap {H K : F.obj ⟨op a.1.base⟩ ⥤ F.obj ⟨op a.1.base⟩}
        (hHK : H = K) {X Y : F.obj ⟨op a.1.base⟩} (f : X ⟶ Y) :
        HEq (H.map f) (K.map f) := by
      subst hHK
      rfl
    have hmap_comp (H : F.obj ⟨op a.1.base⟩ ⥤ F.obj ⟨op a.1.base⟩)
        {W X Y Z : F.obj ⟨op a.1.base⟩} (f : W ⟶ X) (p : X = Y) (q : H.obj Y = Z) :
        HEq (H.map (f ≫ eqToHom p) ≫ eqToHom q) (H.map f) := by
      subst Y
      subst Z
      simp
    refine hrec (hobj a.1 ga₁ ga₂) (hobj b.1 gb₁ gb₂) _ _ (by
      change φ.1.base = eqToHom rfl ≫ φ.1.base ≫ eqToHom rfl
      simp) ?_
    change HEq (((act.fiberAction_V a.1.base ▸ (act.fiberAction a.1.base).ρ ga₁).asHom).toFunctor.map
          (((act.fiberAction_V a.1.base ▸ (act.fiberAction a.1.base).ρ ga₂).asHom).toFunctor.map φ.1.fiber ≫
            eqToHom _) ≫
        eqToHom _)
        (((act.fiberAction_V a.1.base ▸ (act.fiberAction a.1.base).ρ (ga₁ * ga₂)).asHom).toFunctor.map
          φ.1.fiber ≫ eqToHom _)
    exact (hmap_comp _ _ _ _).trans
      ((hmap (hmul a.1.base ga₁ ga₂).symm φ.1.fiber).trans (hcomp_eq _ _).symm)
  have hobjFiber (z : (totalProj F).Fiber V) (g₁ g₂ : G.obj (op z.1.base)) :
      act.fiberObj (act.fiberObj z g₂) g₁ = act.fiberObj z (g₁ * g₂) := by
    apply Subtype.ext
    exact hobj z.1 g₁ g₂
  have hhom {x y x' y' : (totalProj F).Fiber V} (hx : x = x') (hy : y = y')
      (f : x ⟶ y) (g : x' ⟶ y') (h : HEq f.1 g.1) : HEq f g := by
    subst hx
    subst hy
    exact heq_of_eq (SliceExtension.hom_ext (eq_of_heq h))
  exact hhom (hobjFiber a ga₁ ga₂) (hobjFiber b gb₁ gb₂) _ _ htotal

end HodgeAtoms
