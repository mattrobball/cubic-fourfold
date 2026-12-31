module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.vertical_extension

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

namespace HodgeAtoms

universe u v r w z

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- A universal section of the group over U, with faithful restriction at the unit,
allows every vertical arrow between evaluations to lift to a morphism of fixed objects. -/
theorem HomotopyFixedFiber.evaluate_vertical_full (ρ : H ⟶ G)
    (A : CoherentGroupPresheafAction G F) (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U W : C} (π : W ⟶ U) (e : U ⟶ W) (he : e ≫ π = 𝟙 U)
    (g : H.obj (op W)) (hg : (H.map e.op).hom g = 1)
    (univ : ∀ (V : C) (f : V ⟶ U) (k : H.obj (op V)),
      ∃ t : V ⟶ W, t ≫ π = f ∧ (H.map t.op).hom g = k)
    (hf : (F.map e.op.toLoc).toFunctor.Faithful)
    (x y : HomotopyFixedFiber ρ A U)
    (δ : (HomotopyFixedFiber.evaluate ρ A U).obj x ⟶
      (HomotopyFixedFiber.evaluate ρ A U).obj y)
    (hδ : ∃ h, δ.base = eqToHom h) :
    ∃ m : x ⟶ y, (HomotopyFixedFiber.evaluate ρ A U).map m = δ := by
  let o := fixedLabelIdentity H U
  let a : FixedLabels H U := ⟨op (Over.mk π), SingleObj.star (H.obj (op W))⟩
  let b : ∀ j : FixedLabels H U, o.base ⟶ j.base :=
    fun j => (Over.mkIdTerminal.from j.base.unop).op
  let r : ∀ j : FixedLabels H U, o ⟶ j := fun j => ⟨b j, (1 : H.obj (op j.base.unop.left))⟩
  let d : o ⟶ a := ⟨b a, g⟩
  let s : a ⟶ o := ⟨(Over.homMk e he : Over.mk (𝟙 U) ⟶ Over.mk π).op, (1 : H.obj (op U))⟩
  have ext : ∀ {j : FixedLabels H U} (m n : o ⟶ j),
      (show H.obj (op j.base.unop.left) from m.fiber) = n.fiber → m = n := by
    intro j m n hm
    refine Grothendieck.ext _ _ (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _)) ?_
    rw [eqToHom_refl, Category.id_comp]
    exact hm
  have hr : r o = 𝟙 o := ext _ _ rfl
  have hrs : r a ≫ s = 𝟙 o := by
    apply ext
    change (1 : H.obj (op U)) * (H.map e.op).hom 1 * 1 = 1
    rw [_root_.map_one, one_mul, one_mul]
  have hds : d ≫ s = 𝟙 o := by
    apply ext
    change (1 : H.obj (op U)) * (H.map e.op).hom g * 1 = 1
    rw [hg, one_mul, one_mul]
  have fac : ∀ (j : FixedLabels H U) (m : o ⟶ j),
      ∃ p : a ⟶ j, r a ≫ p = r j ∧ d ≫ p = m := by
    intro j m
    let k : H.obj (op j.base.unop.left) := m.fiber
    obtain ⟨t, ht, hk⟩ := univ _ j.base.unop.hom k
    let p : a ⟶ j := ⟨(Over.homMk t ht : j.base.unop ⟶ Over.mk π).op,
      (1 : H.obj (op j.base.unop.left))⟩
    refine ⟨p, ext _ _ ?_, ext _ _ ?_⟩
    · change (1 : H.obj (op j.base.unop.left)) * (H.map t.op).hom 1 * 1 = 1
      rw [_root_.map_one, one_mul, one_mul]
    · change (1 : H.obj (op j.base.unop.left)) * (H.map t.op).hom g * 1 = k
      rw [one_mul, mul_one, hk]
  have hs : (fixedLabelsToAction ρ U).map s = G.singleObjSection.toFunctor.map e.op := by
    refine Grothendieck.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    simp [s, fixedLabelsToAction]
    exact map_one (ρ.app (op U)).hom
  have ha : (A.action.map (G.singleObjSection.toFunctor.map e.op).toLoc).toFunctor.Faithful := by
    rw [← A.restrict] at hf
    exact hf
  unfold HomotopyFixedFiber.evaluate HomotopyFixedFiber at *
  let L := x.1
  let M := y.1
  let P := Pseudofunctor.Grothendieck.forget A.action
  have hL : L ⋙ P = fixedLabelsToAction ρ U := x.2
  have hM : M ⋙ P = fixedLabelsToAction ρ U := y.2
  have hfaith : (A.action.map (M.map s).base.toLoc).toFunctor.Faithful := by
    change (A.action.map ((M ⋙ P).map s).toLoc).toFunctor.Faithful
    rw [hM, hs]
    exact ha
  have : ∀ q, IsGroupoid (A.action.obj q) := fun q => action_fiber_isGroupoid A hF q.as
  obtain ⟨ξ, hξ, h0⟩ := Stack.groth_vertical_of_universal r hr d s hrs hds fac L M
    (hL.trans hM.symm) hfaith δ hδ.choose_spec
  let p := (Functor.whiskeringRight (FixedLabels H U) _ _).obj P
  have lift : p.IsHomLift (𝟙 (fixedLabelsToAction ρ U)) ξ := by
    refine IsHomLift.of_fac' p _ _ hL hM ?_
    rw [Category.id_comp, eqToHom_trans]
    change Functor.whiskerRight ξ P = _
    ext j : 2
    rw [eqToHom_app]
    exact hξ j
  exact ⟨⟨ξ, lift⟩, h0⟩

/-- Fullness of evaluation in the fibre when the labelling group is isomorphic to one
with a universal section admitting a faithful unit test. -/
theorem HomotopyFixedFiber.full_of_faithful_unit {K : Cᵒᵖ ⥤ GrpCat.{r}} (i : H ≅ K)
    (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U W : C} (π : W ⟶ U) (e : U ⟶ W) (he : e ≫ π = 𝟙 U)
    (g : K.obj (op W)) (hg : (K.map e.op).hom g = 1)
    (univ : ∀ (V : C) (f : V ⟶ U) (k : K.obj (op V)),
      ∃ t : V ⟶ W, t ≫ π = f ∧ (K.map t.op).hom g = k)
    (hf : (F.map e.op.toLoc).toFunctor.Faithful)
    (E : HomotopyFixedFiber ρ A U ⥤ F.obj ⟨op U⟩)
    (hE : E ⋙ actionFiberInclusion A U = HomotopyFixedFiber.evaluate ρ A U) : E.Full := by
  let g' := (i.inv.app (op W)).hom g
  have res : ∀ {V : C} (t : V ⟶ W),
      (H.map t.op).hom g' = (i.inv.app (op V)).hom ((K.map t.op).hom g) :=
    fun t => (ConcreteCategory.congr_hom (i.inv.naturality t.op) g).symm
  have hg' : (H.map e.op).hom g' = 1 := by rw [res, hg, _root_.map_one]
  have univ' : ∀ (V : C) (f : V ⟶ U) (k : H.obj (op V)),
      ∃ t : V ⟶ W, t ≫ π = f ∧ (H.map t.op).hom g' = k := by
    intro V f k
    obtain ⟨t, ht, hk⟩ := univ V f ((i.hom.app (op V)).hom k)
    refine ⟨t, ht, ?_⟩
    rw [res, hk]
    exact ConcreteCategory.congr_hom (i.hom_inv_id_app (op V)) k
  have hl := HomotopyFixedFiber.evaluate_vertical_full ρ A hF π e he g' hg' univ' hf
  rw [← hE] at hl
  refine ⟨fun {x y} f => ?_⟩
  obtain ⟨m, hm⟩ := hl x y ((actionFiberInclusion A U).map f) ⟨rfl, rfl⟩
  exact ⟨m, actionFiberInclusion_map_injective A U _ _ hm⟩

end HodgeAtoms
