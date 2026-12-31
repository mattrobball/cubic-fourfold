module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.vertical_transformation_extension
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- Changing labels along a homomorphism over an identity arrow only changes the labels. -/
private theorem changeFixedLabels_identity_eq_map {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H)
    (U : C) :
    changeFixedLabels σ (𝟙 U) = Grothendieck.map (Functor.whiskerLeft (Over.forget U).op
      (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) := by
  have h := changeFixedLabels_id H U
  unfold changeFixedLabels at h ⊢
  rw [Functor.whiskerRight_id', Functor.whiskerLeft_id', Grothendieck.map_id_eq,
    Functor.id_comp] at h
  rw [h]
  exact Functor.comp_id _

/-- Changing labels over an identity arrow is bijective on objects. -/
private theorem changeFixedLabels_obj_bijective {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H)
    (U : C) : Function.Bijective (changeFixedLabels σ (𝟙 U)).obj := by
  rw [changeFixedLabels_identity_eq_map]
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    have h' := congrArg Grothendieck.base h
    change a = b at h'
    subst h'
    cases x
    cases y
    rfl
  · rintro ⟨a, x⟩
    refine ⟨⟨a, SingleObj.star (K.obj (op a.unop.left))⟩, ?_⟩
    cases x
    rfl

/-- A label arrow whose group section lifts through `σ` is an image of a label arrow. -/
private theorem changeFixedLabels_exists_map {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (U : C)
    {x y : FixedLabels H U} (p : x ⟶ y) (k : K.obj (op y.base.unop.left))
    (hk : (σ.app (op y.base.unop.left)).hom k = p.fiber) :
    ∃ (a b : FixedLabels K U) (ha : (changeFixedLabels σ (𝟙 U)).obj a = x)
      (hb : (changeFixedLabels σ (𝟙 U)).obj b = y) (f : a ⟶ b),
      p = eqToHom ha.symm ≫ (changeFixedLabels σ (𝟙 U)).map f ≫ eqToHom hb := by
  rw [changeFixedLabels_identity_eq_map]
  obtain ⟨xb, ⟨⟩⟩ := x
  obtain ⟨yb, ⟨⟩⟩ := y
  obtain ⟨pb, pf⟩ := p
  refine ⟨⟨xb, SingleObj.star (K.obj (op xb.unop.left))⟩,
    ⟨yb, SingleObj.star (K.obj (op yb.unop.left))⟩, rfl, rfl, ⟨pb, k⟩, ?_⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine hk.symm.trans ?_
  simp [Grothendieck.map]
  rfl

/-- The group section of a composite with a label arrow of trivial group section is the
restriction of the first group section. -/
private theorem fixedLabels_comp_fiber_of_fiber_eq_one {H : Cᵒᵖ ⥤ GrpCat.{r}} {U : C}
    {x y t : FixedLabels H U} (n : x ⟶ y) (p : y ⟶ t)
    (hp : (show H.obj (op t.base.unop.left) from p.fiber) = 1) :
    (show H.obj (op t.base.unop.left) from (n ≫ p).fiber) =
      (H.map p.base.unop.left.op).hom (show H.obj (op y.base.unop.left) from n.fiber) := by
  change (show H.obj (op t.base.unop.left) from p.fiber) *
    (H.map p.base.unop.left.op).hom (show H.obj (op y.base.unop.left) from n.fiber) * 1 = _
  rw [hp, one_mul, mul_one]

/-- The label functor sends a label arrow of trivial group section to the pullback arrow of
the identity section. -/
private theorem fixedLabelsToAction_map_of_fiber_eq_one {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {U W : C} (y : FixedLabels H U) (g : W ⟶ y.base.unop.left) :
    (fixedLabelsToAction ρ U).map
        (⟨(Over.homMk g : Over.mk (g ≫ y.base.unop.hom) ⟶ y.base.unop).op,
            (1 : H.obj (op W))⟩ :
          y ⟶ ⟨op (Over.mk (g ≫ y.base.unop.hom)), SingleObj.star (H.obj (op W))⟩) =
      G.singleObjSection.toFunctor.map g.op := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  simp [fixedLabelsToAction]
  exact map_one (ρ.app (op W)).hom

/-- In a Grothendieck construction, two arrows with the same base which become equal after a
further arrow into a groupoid fibre have equal fibre components after restriction. -/
private theorem grothendieck_map_fiber_eq_of_comp_eq {𝒮 : Type*} [Category 𝒮]
    {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} {a b c : Pseudofunctor.Grothendieck P}
    (b0 : a.base ⟶ b.base) (φ φ' : (P.map b0.toLoc).toFunctor.obj a.fiber ⟶ b.fiber)
    (f : b ⟶ c) [IsGroupoid (P.obj ⟨c.base⟩)]
    (h : (show a ⟶ b from Pseudofunctor.Grothendieck.Hom.mk b0 φ) ≫ f =
      (show a ⟶ b from Pseudofunctor.Grothendieck.Hom.mk b0 φ') ≫ f) :
    (P.map f.base.toLoc).toFunctor.map φ = (P.map f.base.toLoc).toFunctor.map φ' := by
  have hc := Pseudofunctor.Grothendieck.Hom.congr h
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl] at hc
  erw [Category.id_comp] at hc
  exact (cancel_mono f.fiber).1 ((cancel_epi _).1 hc)

/-- For a prestack, two arrows of the action category with the same base are equal when they
agree after the identity-section pullbacks along a covering sieve. -/
private theorem action_hom_ext_of_cover {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsPrestack J] {V : C} {R : Sieve V} (hR : R ∈ J V)
    {a b : A.action.Grothendieck} (hb : b.base = G.singleObjSection.toFunctor.obj (op V))
    (α β : a ⟶ b) (hbase : α.base = β.base)
    (h : ∀ ⦃W : C⦄ (π : W ⟶ V), R π →
      ∃ (c : A.action.Grothendieck) (hc : c.base = G.singleObjSection.toFunctor.obj (op W))
        (m : b ⟶ c),
        m.base = eqToHom hb ≫ G.singleObjSection.toFunctor.map π.op ≫ eqToHom hc.symm ∧
          α ≫ m = β ≫ m) :
    α = β := by
  obtain ⟨bb, bf⟩ := b
  change bb = _ at hb
  subst hb
  obtain ⟨αb, αf⟩ := α
  obtain ⟨βb, βf⟩ := β
  change αb = βb at hbase
  subst hbase
  suffices αf = βf by rw [this]
  have hP : (G.singleObjSection.toFunctor.toPseudofunctor.comp A.action).IsPrestack J :=
    A.restrict.symm ▸ inferInstance
  refine CategoryTheory.Pseudofunctor.IsPrestack.hom_ext
    (F := G.singleObjSection.toFunctor.toPseudofunctor.comp A.action) hR fun W π hπ => ?_
  obtain ⟨c, hc, m, hm, heq⟩ := h π hπ
  obtain ⟨cb, cf⟩ := c
  change cb = _ at hc
  subst hc
  obtain ⟨mb, mf⟩ := m
  change mb = _ at hm
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  subst hm
  have : IsGroupoid (A.action.obj ⟨G.singleObjSection.toFunctor.obj (op W)⟩) :=
    action_fiber_isGroupoid A hF _
  exact grothendieck_map_fiber_eq_of_comp_eq (P := A.action) αb αf βf ⟨_, mf⟩ heq

/-- A vertical transformation of the lifting functors is a morphism of fixed objects. -/
private theorem homotopyFixedFiber_exists_hom {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C)
    (x y : HomotopyFixedFiber ρ A U)
    (ψ : (HomotopyFixedFiber.inclusion ρ A U).obj x ⟶
      (HomotopyFixedFiber.inclusion ρ A U).obj y)
    (hx : (HomotopyFixedFiber.inclusion ρ A U).obj x ⋙
      Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U)
    (hy : (HomotopyFixedFiber.inclusion ρ A U).obj y ⋙
      Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U)
    (hψ : Functor.whiskerRight ψ (Pseudofunctor.Grothendieck.forget A.action) =
      eqToHom (hx.trans hy.symm)) :
    ∃ ψ' : x ⟶ y, (HomotopyFixedFiber.inclusion ρ A U).map ψ' = ψ := by
  unfold HomotopyFixedFiber.inclusion HomotopyFixedFiber at *
  let p := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  have : p.IsHomLift (𝟙 (fixedLabelsToAction ρ U)) ψ := by
    refine IsHomLift.of_fac' p _ _ hx hy ?_
    rw [Category.id_comp, eqToHom_trans]
    exact hψ
  exact ⟨⟨ψ, this⟩, rfl⟩

/-- Morphisms of fixed objects are determined by their transformations of lifting functors. -/
private theorem homotopyFixedFiber_inclusion_map_injective {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) (U : C) (x y : HomotopyFixedFiber ρ A U)
    (f g : x ⟶ y) (h : (HomotopyFixedFiber.inclusion ρ A U).map f =
      (HomotopyFixedFiber.inclusion ρ A U).map g) : f = g := by
  unfold HomotopyFixedFiber.inclusion HomotopyFixedFiber at *
  exact Functor.Fiber.hom_ext h

/-- Restriction of coherent fixed objects along a homomorphism of group presheaves is full
over an identity arrow when the pseudofunctor is a prestack and every local section of the
target group presheaf lifts through the homomorphism on a covering sieve. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_full"]
theorem HomotopyFixedFiber.restrict_full {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsPrestack J]
    (hlift : ∀ {W : C} (s : H.obj (op W)), ∃ (W' : C) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ J W ∧
      ∃ k : K.obj (op W'), (σ.app (op W')).hom k = (H.map π.op).hom s)
    (U : C) : (HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).Full := by
  refine ⟨fun {x y} φ => ?_⟩
  let j := changeFixedLabels σ (𝟙 U)
  let L := (HomotopyFixedFiber.inclusion ρ A U).obj x
  let M := (HomotopyFixedFiber.inclusion ρ A U).obj y
  have hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U :=
    Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const ρ A U) x
  have hM : M ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U :=
    Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const ρ A U) y
  have e : L ⋙ Pseudofunctor.Grothendieck.forget A.action =
      M ⋙ Pseudofunctor.Grothendieck.forget A.action := hL.trans hM.symm
  let φ' : j ⋙ L ⟶ j ⋙ M := (HomotopyFixedFiber.inclusion τ A U).map φ
  have hφ : ∀ a, (Pseudofunctor.Grothendieck.forget A.action).map (φ'.app a) =
      eqToHom (Functor.congr_obj e (j.obj a)) := by
    intro a
    have hv := NatTrans.congr_app
      (Functor.congr_hom (HomotopyFixedFiber.inclusion_comp_eq_const τ A U) φ) a
    simp only [Functor.comp_map, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      Functor.const_obj_map] at hv
    refine hv.trans ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, eqToHom_app, eqToHom_app]
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
  have hS : ∀ {x0 y0 : FixedLabels H U} (n : x0 ⟶ y0),
      ∃ S : ∀ ⦃t : FixedLabels H U⦄, (y0 ⟶ t) → Prop,
        (∀ ⦃t : FixedLabels H U⦄ (p : y0 ⟶ t), S p →
          (∃ (a b : FixedLabels K U) (ha : j.obj a = y0) (hb : j.obj b = t) (f : a ⟶ b),
            p = eqToHom ha.symm ≫ j.map f ≫ eqToHom hb) ∧
          ∃ (a b : FixedLabels K U) (ha : j.obj a = x0) (hb : j.obj b = t) (f : a ⟶ b),
            n ≫ p = eqToHom ha.symm ≫ j.map f ≫ eqToHom hb) ∧
        ∀ α β : L.obj x0 ⟶ M.obj y0,
          (Pseudofunctor.Grothendieck.forget A.action).map α =
            (Pseudofunctor.Grothendieck.forget A.action).map β →
          (∀ ⦃t : FixedLabels H U⦄ (p : y0 ⟶ t), S p → α ≫ M.map p = β ≫ M.map p) →
          α = β := by
    intro x0 y0 n
    refine ⟨fun t p => (show H.obj (op t.base.unop.left) from p.fiber) = 1 ∧
      ∃ k : K.obj (op t.base.unop.left), (σ.app (op t.base.unop.left)).hom k =
        (H.map p.base.unop.left.op).hom (show H.obj (op y0.base.unop.left) from n.fiber),
      ?_, ?_⟩
    · rintro t p ⟨hp, k, hk⟩
      refine ⟨changeFixedLabels_exists_map σ U p 1 ((map_one _).trans hp.symm), ?_⟩
      exact changeFixedLabels_exists_map σ U (n ≫ p) k
        (hk.trans (fixedLabels_comp_fiber_of_fiber_eq_one n p hp).symm)
    · intro α β hαβ hsep
      obtain ⟨W', π, hπ, k, hk⟩ := hlift (W := y0.base.unop.left)
        (show H.obj (op y0.base.unop.left) from n.fiber)
      refine action_hom_ext_of_cover A hF hπ (Functor.congr_obj hM y0) α β hαβ ?_
      rintro W g ⟨_, t, _, ⟨⟩, rfl⟩
      let p : y0 ⟶ ⟨op (Over.mk ((t ≫ π) ≫ y0.base.unop.hom)), SingleObj.star (H.obj (op W))⟩ :=
        ⟨(Over.homMk (t ≫ π) :
          Over.mk ((t ≫ π) ≫ y0.base.unop.hom) ⟶ y0.base.unop).op, (1 : H.obj (op W))⟩
      refine ⟨M.obj ⟨op (Over.mk ((t ≫ π) ≫ y0.base.unop.hom)), SingleObj.star (H.obj (op W))⟩,
        Functor.congr_obj hM _, M.map p, ?_, hsep p ⟨rfl, (K.map t.op).hom k, ?_⟩⟩
      · refine (Functor.congr_hom hM p).trans ?_
        rw [fixedLabelsToAction_map_of_fiber_eq_one ρ y0 (t ≫ π)]
        rfl
      · change (σ.app (op W)).hom ((K.map t.op).hom k) =
          (H.map (t ≫ π).op).hom (show H.obj (op y0.base.unop.left) from n.fiber)
        rw [op_comp, H.map_comp, GrpCat.comp_apply, ← hk]
        exact ConcreteCategory.congr_hom (σ.naturality t.op) k
  obtain ⟨ψ, ⟨hψ, hψv⟩, -⟩ := HodgeAtoms.Stack.existsUnique_vertical_extension
    (Pseudofunctor.Grothendieck.forget A.action) j (changeFixedLabels_obj_bijective σ U)
    e hS φ' hφ
  have hψ' : Functor.whiskerRight ψ (Pseudofunctor.Grothendieck.forget A.action) =
      eqToHom (hL.trans hM.symm) := by
    ext a : 2
    rw [eqToHom_app]
    exact hψv a
  obtain ⟨ψ', hψ''⟩ := homotopyFixedFiber_exists_hom ρ A U x y ψ hL hM hψ'
  refine ⟨ψ', homotopyFixedFiber_inclusion_map_injective τ A U _ _ _ _ ?_⟩
  have hr : (HomotopyFixedFiber.inclusion τ A U).map
        ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).map ψ') =
      Functor.whiskerLeft j ((HomotopyFixedFiber.inclusion ρ A U).map ψ') := by
    rfl
  rw [hr, hψ'']
  exact hψ

end HodgeAtoms
