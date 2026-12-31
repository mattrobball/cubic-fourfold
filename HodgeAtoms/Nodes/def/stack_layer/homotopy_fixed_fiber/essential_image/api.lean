module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict_full.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.descent.api
import HodgeAtoms.Nodes.«def».stack_layer.prestack_grothendieck_exists_hom
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- The label object of a homomorphism of group presheaves over a given arrow to the test
object. -/
private abbrev essLabel (K : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (a : (Over U)ᵒᵖ) : FixedLabels K U :=
  ⟨a, SingleObj.star (K.obj (op a.unop.left))⟩

/-- Change of the group labels, over the identity of the test object. -/
private abbrev essChange {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (U : C) :
    FixedLabels K U ⥤ FixedLabels H U :=
  Grothendieck.map (Functor.whiskerLeft (Over.forget U).op
    (Functor.whiskerRight σ (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))

/-- The fibre of a composite of label arrows. -/
private theorem essComp_fiber {K : Cᵒᵖ ⥤ GrpCat.{r}} {U : C} {x y t : FixedLabels K U}
    (n : x ⟶ y) (p : y ⟶ t) :
    (show K.obj (op t.base.unop.left) from (n ≫ p).fiber) =
      (show K.obj (op t.base.unop.left) from p.fiber) *
        (K.map p.base.unop.left.op).hom (show K.obj (op y.base.unop.left) from n.fiber) := by
  change (show K.obj (op t.base.unop.left) from p.fiber) *
    (K.map p.base.unop.left.op).hom (show K.obj (op y.base.unop.left) from n.fiber) * 1 = _
  rw [mul_one]

/-- The composite of two label arrows. -/
private theorem essMk_comp {K : Cᵒᵖ ⥤ GrpCat.{r}} {U : C} {a c d : (Over U)ᵒᵖ} (b : a ⟶ c)
    (k : K.obj (op c.unop.left)) (b' : c ⟶ d) (k' : K.obj (op d.unop.left)) :
    (show essLabel K U a ⟶ essLabel K U c from ⟨b, k⟩) ≫
        (show essLabel K U c ⟶ essLabel K U d from ⟨b', k'⟩) =
      (show essLabel K U a ⟶ essLabel K U d from
        ⟨b ≫ b', k' * (K.map b'.unop.left.op).hom k⟩) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  exact essComp_fiber (x := essLabel K U a) (y := essLabel K U c) (t := essLabel K U d)
    ⟨b, k⟩ ⟨b', k'⟩

/-- Label arrows with equal base and label are equal. -/
private theorem essMk_congr {K : Cᵒᵖ ⥤ GrpCat.{r}} {U : C} {a c : (Over U)ᵒᵖ} {b b' : a ⟶ c}
    {k k' : K.obj (op c.unop.left)} (hb : b = b') (hk : k = k') :
    (show essLabel K U a ⟶ essLabel K U c from ⟨b, k⟩) =
      (show essLabel K U a ⟶ essLabel K U c from ⟨b', k'⟩) := by
  subst hb hk
  rfl

/-- A label arrow whose group label dies in the target group acts by the restriction of the
identity section. -/
private theorem essAction_map_of_eq_one {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    {a c : (Over U)ᵒᵖ} (b : a ⟶ c) (k : H.obj (op c.unop.left))
    (hk : (ρ.app (op c.unop.left)).hom k = 1) :
    (fixedLabelsToAction ρ U).map (show essLabel H U a ⟶ essLabel H U c from ⟨b, k⟩) =
      G.singleObjSection.toFunctor.map b.unop.left.op := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  simp [fixedLabelsToAction]
  exact hk

/-- A label arrow with trivial group label acts by the restriction of the identity section. -/
private theorem essAction_map_one {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    {a c : (Over U)ᵒᵖ} (b : a ⟶ c) :
    (fixedLabelsToAction ρ U).map
        (show essLabel H U a ⟶ essLabel H U c from ⟨b, (1 : H.obj (op c.unop.left))⟩) =
      G.singleObjSection.toFunctor.map b.unop.left.op :=
  essAction_map_of_eq_one ρ U b 1 (map_one (ρ.app (op c.unop.left)).hom)

/-- The image of a label arrow under a change of group labels. -/
private theorem essChange_map {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (U : C)
    {a c : (Over U)ᵒᵖ} (b : a ⟶ c) (k : K.obj (op c.unop.left)) :
    (essChange σ U).map (show essLabel K U a ⟶ essLabel K U c from ⟨b, k⟩) =
      (show essLabel H U a ⟶ essLabel H U c from ⟨b, (σ.app (op c.unop.left)).hom k⟩) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  simp
  rfl

/-- A functor on labels which is trivial on the kernel of a change of group labels factors
through it on arrows. -/
private theorem essMap_eq_of_change_eq {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (U : C)
    {E : Type*} [Category E] (M : FixedLabels K U ⥤ E)
    (hK : ∀ (t : FixedLabels K U) (p : t ⟶ t), (essChange σ U).map p = 𝟙 _ → M.map p = 𝟙 _)
    {a c : (Over U)ᵒᵖ} (f f' : essLabel K U a ⟶ essLabel K U c)
    (hf : (essChange σ U).map f = (essChange σ U).map f') : M.map f = M.map f' := by
  obtain ⟨b, k⟩ := f
  obtain ⟨b', k'⟩ := f'
  change a ⟶ c at b b'
  change K.obj (op c.unop.left) at k k'
  have h1 := essChange_map σ U b k
  have h2 := essChange_map σ U b' k'
  have h3 := h1.symm.trans (hf.trans h2)
  have hb : b = b' := congrArg Grothendieck.Hom.base h3
  subst hb
  have hk : (σ.app (op c.unop.left)).hom k = (σ.app (op c.unop.left)).hom k' := by
    have h4 := Grothendieck.congr h3
    rw [eqToHom_refl, Category.id_comp] at h4
    exact h4
  let l : essLabel K U c ⟶ essLabel K U c := ⟨𝟙 c, k * k'⁻¹⟩
  have hl : (essChange σ U).map l = 𝟙 _ := by
    refine (essChange_map σ U (𝟙 c) (k * k'⁻¹)).trans ?_
    refine Grothendieck.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    change (σ.app (op c.unop.left)).hom (k * k'⁻¹) = 1
    rw [map_mul, _root_.map_inv, hk, mul_inv_cancel]
  have e : (show essLabel K U a ⟶ essLabel K U c from ⟨b, k⟩) =
      (show essLabel K U a ⟶ essLabel K U c from ⟨b, k'⟩) ≫ l := by
    refine (essMk_congr (Category.comp_id b).symm ?_).trans
      (essMk_comp b k' (𝟙 c) (k * k'⁻¹)).symm
    change k = k * k'⁻¹ * (K.map (𝟙 (op c.unop.left))).hom k'
    rw [K.map_id]
    exact (inv_mul_cancel_right k k').symm
  rw [show (⟨b, k⟩ : essLabel K U a ⟶ essLabel K U c) = _ from e, M.map_comp, hK _ l hl,
    Category.comp_id]

/-- A vertical automorphism in a Grothendieck construction and a morphism of the fibres:
its transport along any arrow is trivial exactly when the restricted fibre automorphism is. -/
private theorem essVertical_trivial_iff {𝒮 : Type*} [Category 𝒮]
    {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (hP : ∀ q : 𝒮, IsGroupoid (P.obj ⟨q⟩))
    {q : 𝒮} (a : Pseudofunctor.Grothendieck P) (ha : a.base = q) (m : a ⟶ a)
    (hm : m.base = 𝟙 a.base) :
    ∃ (x : P.obj ⟨q⟩) (γ : x ⟶ x), ∀ {q' : 𝒮} (f : q ⟶ q') (c : Pseudofunctor.Grothendieck P)
      (hc : c.base = q') (R : a ⟶ c), R.base = eqToHom ha ≫ f ≫ eqToHom hc.symm →
      ∀ m' : c ⟶ c, m'.base = 𝟙 c.base → m ≫ R = R ≫ m' →
        (m' = 𝟙 c ↔ (P.map f.toLoc).toFunctor.map γ = 𝟙 _) := by
  obtain ⟨s, x⟩ := a
  change s = q at ha
  subst s
  change m.base = 𝟙 q at hm
  obtain ⟨mb, mf⟩ := m
  change mb = 𝟙 q at hm
  subst mb
  refine ⟨x, (P.mapId ⟨q⟩).inv.toNatTrans.app x ≫ mf, ?_⟩
  intro q' f c hc R hR m' hm' hsq
  obtain ⟨s', y⟩ := c
  change s' = q' at hc
  subst s'
  obtain ⟨rb, rf⟩ := R
  change rb = 𝟙 q ≫ f ≫ 𝟙 q' at hR
  rw [Category.id_comp, Category.comp_id] at hR
  subst rb
  let Q : Pseudofunctor.Grothendieck P := ⟨q, x⟩
  let Q' : Pseudofunctor.Grothendieck P := ⟨q', y⟩
  let v0 : Q ⟶ Q := ⟨𝟙 q, mf⟩
  let R : Q ⟶ Q' := ⟨f, rf⟩
  change m' = 𝟙 Q' ↔ _
  change v0 ≫ R = R ≫ m' at hsq
  have hmf : mf = (P.mapId ⟨q⟩).hom.toNatTrans.app x ≫
      ((P.mapId ⟨q⟩).inv.toNatTrans.app x ≫ mf) :=
    ((Category.id_comp mf).symm.trans (congrArg (· ≫ mf)
      ((Cat.Hom.toNatIso (P.mapId ⟨q⟩)).hom_inv_id_app x).symm)).trans (Category.assoc _ _ _)
  have hv0 : v0 = ⟨𝟙 q, (P.mapId ⟨q⟩).hom.toNatTrans.app x ≫
      ((P.mapId ⟨q⟩).inv.toNatTrans.app x ≫ mf)⟩ :=
    congrArg (fun z => (⟨𝟙 q, z⟩ : Q ⟶ Q)) hmf
  have hcomp : v0 ≫ R =
      ⟨f, (P.map f.toLoc).toFunctor.map ((P.mapId ⟨q⟩).inv.toNatTrans.app x ≫ mf) ≫ rf⟩ := by
    rw [hv0]
    exact groth_incl_comp _ _
  have h1 : m' = 𝟙 Q' ↔ R ≫ m' = R := by
    constructor
    · intro h
      rw [h, Category.comp_id]
    · intro h
      obtain ⟨v, -, hu⟩ := Stack.groth_existsUnique_vertical R R rfl (Category.comp_id _)
      exact (hu m' ⟨hm', h⟩).trans (hu (𝟙 _) ⟨rfl, Category.comp_id _⟩).symm
  have := hP q'
  have : IsIso rf := IsGroupoid.all_isIso rf
  rw [h1, ← hsq, hcomp]
  constructor
  · intro h
    have h2 := Pseudofunctor.Grothendieck.Hom.congr h
    rw [eqToHom_refl, Category.id_comp] at h2
    exact (cancel_mono rf).1 (h2.trans (Category.id_comp _).symm)
  · intro h
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    exact (congrArg (· ≫ rf) h).trans (Category.id_comp _)

/-- A label which dies in the acting group defines an automorphism of an object of the fibre,
whose restrictions are trivial exactly when the restricted labels act trivially. -/
@[blueprint "homotopy_fixed_fiber_label_automorphism"]
theorem HomotopyFixedFiber.exists_label_automorphism {G K : Cᵒᵖ ⥤ GrpCat.{r}} (τ : K ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) (U : C) (y : HomotopyFixedFiber τ A U)
    (a : Over U) (k : K.obj (op a.left)) (hk : (τ.app (op a.left)).hom k = 1) :
    ∃ (x : F.obj ⟨op a.left⟩) (γ : x ⟶ x), ∀ (b : Over U) (h : b ⟶ a),
      ((HomotopyFixedFiber.inclusion τ A U).obj y).map
          (show (⟨op b, SingleObj.star (K.obj (op b.left))⟩ : FixedLabels K U) ⟶
              ⟨op b, SingleObj.star (K.obj (op b.left))⟩ from
            ⟨𝟙 (op b), (K.map h.left.op).hom k⟩) = 𝟙 _ ↔
        (F.map h.left.op.toLoc).toFunctor.map γ = 𝟙 _ := by
  obtain ⟨action, restrict⟩ := A
  subst restrict
  have hM : (HomotopyFixedFiber.inclusion τ ⟨action, rfl⟩ U).obj y ⋙
      Pseudofunctor.Grothendieck.forget action = fixedLabelsToAction τ U :=
    Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const τ ⟨action, rfl⟩ U) y
  generalize (HomotopyFixedFiber.inclusion τ ⟨action, rfl⟩ U).obj y = M at hM ⊢
  have hbase : ∀ (c : Over U) (s : K.obj (op c.left)), (τ.app (op c.left)).hom s = 1 →
      (M.map (show essLabel K U (op c) ⟶ essLabel K U (op c) from ⟨𝟙 (op c), s⟩)).base =
        𝟙 _ := by
    intro c s hs
    refine (Functor.congr_hom hM _).trans ?_
    have h1 : (fixedLabelsToAction τ U).map
          (show essLabel K U (op c) ⟶ essLabel K U (op c) from ⟨𝟙 (op c), s⟩) =
        𝟙 ((fixedLabelsToAction τ U).obj (essLabel K U (op c))) :=
      (essAction_map_of_eq_one τ U (𝟙 (op c)) s hs).trans
        (CategoryTheory.Functor.map_id G.singleObjSection.toFunctor (op c.left))
    rw [h1, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  have hob : ∀ c : Over U, (M.obj (essLabel K U (op c))).base =
      G.singleObjSection.toFunctor.obj (op c.left) := fun c =>
    Functor.congr_obj hM (essLabel K U (op c))
  have hPgr : ∀ q : Grothendieck (deloopedPresheaf G), IsGroupoid (action.obj ⟨q⟩) :=
    fun q => action_fiber_isGroupoid ⟨action, rfl⟩ hF q
  obtain ⟨x, γ, hγ⟩ := essVertical_trivial_iff hPgr (M.obj (essLabel K U (op a))) (hob a)
    (M.map (show essLabel K U (op a) ⟶ essLabel K U (op a) from ⟨𝟙 (op a), k⟩)) (hbase a k hk)
  refine ⟨x, γ, fun b h => ?_⟩
  let t : essLabel K U (op a) ⟶ essLabel K U (op b) := ⟨h.op, (1 : K.obj (op b.left))⟩
  have hkb : (τ.app (op b.left)).hom ((K.map h.left.op).hom k) = 1 := by
    have e := ConcreteCategory.congr_hom (τ.naturality h.left.op) k
    rw [GrpCat.comp_apply, GrpCat.comp_apply, hk, map_one] at e
    exact e
  refine hγ (G.singleObjSection.toFunctor.map h.left.op) _ (hob b) (M.map t) ?_ _
    (hbase b _ hkb) ?_
  · refine (Functor.congr_hom hM t).trans ?_
    have h1 : (fixedLabelsToAction τ U).map t =
        G.singleObjSection.toFunctor.map h.left.op := essAction_map_one τ U h.op
    rw [h1]
    rfl
  · rw [← M.map_comp, ← M.map_comp]
    refine congrArg M.map ((essMk_comp _ _ _ _).trans
      ((essMk_congr ?_ ?_).trans (essMk_comp _ _ _ _).symm))
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [_root_.map_one, _root_.one_mul, _root_.mul_one]
      rfl

section Extension

variable {G H K : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (σ : K ⟶ H) (U : C)
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)

/-- A functor on labels of the finer group, lying over the action of the coarser group and
trivial on the kernel, extends to a functor on the labels of the coarser group. -/
private theorem exists_essExtension (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsPrestack J]
    (hlift : ∀ {W : C} (s : H.obj (op W)), ∃ (W' : C) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ J W ∧
      ∃ k : K.obj (op W'), (σ.app (op W')).hom k = (H.map π.op).hom s)
    (M : FixedLabels K U ⥤ A.action.Grothendieck)
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget A.action =
      essChange σ U ⋙ fixedLabelsToAction ρ U)
    (hK : ∀ (t : FixedLabels K U) (p : t ⟶ t), (essChange σ U).map p = 𝟙 _ → M.map p = 𝟙 _) :
    ∃ L : FixedLabels H U ⥤ A.action.Grothendieck,
      L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U ∧
        essChange σ U ⋙ L = M := by
  have hP : (G.singleObjSection.toFunctor.toPseudofunctor.comp A.action).IsPrestack J :=
    A.restrict.symm ▸ inferInstance
  have hPgr : ∀ q : Grothendieck (deloopedPresheaf G), IsGroupoid (A.action.obj ⟨q⟩) :=
    fun q => action_fiber_isGroupoid A hF q
  -- the object over a label of the coarser group
  let ob : FixedLabels H U → A.action.Grothendieck := fun t => M.obj (essLabel K U t.base)
  have hob : ∀ t : FixedLabels H U, (ob t).base = (fixedLabelsToAction ρ U).obj t := fun t =>
    Functor.congr_obj hM (essLabel K U t.base)
  have hMmap : ∀ {a c : FixedLabels K U} (f : a ⟶ c),
      (M.map f).base = eqToHom (Functor.congr_obj hM a) ≫
        (fixedLabelsToAction ρ U).map ((essChange σ U).map f) ≫
          eqToHom (Functor.congr_obj hM c).symm := fun f => Functor.congr_hom hM f
  -- the restriction arrows of the finer labels
  let Z : ∀ (t : FixedLabels H U) {W : C}, (W ⟶ t.base.unop.left) → (Over U)ᵒᵖ :=
    fun t W π => op (Over.mk (π ≫ t.base.unop.hom))
  let g : ∀ (t : FixedLabels H U) {W : C} (π : W ⟶ t.base.unop.left),
      essLabel K U t.base ⟶ essLabel K U (Z t π) := fun t W π =>
    ⟨(Over.homMk π : (Z t π).unop ⟶ t.base.unop).op, (1 : K.obj (op W))⟩
  let f : ∀ {t t' : FixedLabels H U} (p : t ⟶ t') {W : C} (π : W ⟶ t'.base.unop.left),
      K.obj (op W) → (essLabel K U t.base ⟶ essLabel K U (Z t' π)) := fun {t t'} p W π k =>
    ⟨p.base ≫ (Over.homMk π : (Z t' π).unop ⟶ t'.base.unop).op, k⟩
  have hfg : ∀ {t t' : FixedLabels H U} (p : t ⟶ t') {W : C} (π : W ⟶ t'.base.unop.left)
      (k : K.obj (op W)),
      (σ.app (op W)).hom k = (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber) →
      (essChange σ U).map (f p π k) =
        (show (essChange σ U).obj (essLabel K U t.base) ⟶ t' from p) ≫
          (essChange σ U).map (g t' π) := by
    intro t t' p W π k hk
    have h1 : (essChange σ U).map (g t' π) =
        (show essLabel H U t'.base ⟶ essLabel H U (Z t' π) from
          ⟨(Over.homMk π : (Z t' π).unop ⟶ t'.base.unop).op, (1 : H.obj (op W))⟩) := by
      refine (essChange_map σ U _ _).trans ?_
      exact congrArg (Grothendieck.Hom.mk _) (map_one (σ.app (op W)).hom)
    refine (essChange_map σ U _ _).trans ?_
    rw [h1]
    refine Grothendieck.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.id_comp]
    refine Eq.trans ?_ (essComp_fiber (x := t) (y := t') (t := essLabel H U (Z t' π)) p
      ⟨(Over.homMk π : (Z t' π).unop ⟶ t'.base.unop).op, (1 : H.obj (op W))⟩).symm
    change (σ.app (op W)).hom k = 1 * (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber)
    rw [one_mul, hk]
  have hMf : ∀ {a c : (Over U)ᵒᵖ} (f₁ f₂ : essLabel K U a ⟶ essLabel K U c),
      (essChange σ U).map f₁ = (essChange σ U).map f₂ → M.map f₁ = M.map f₂ :=
    fun f₁ f₂ h => essMap_eq_of_change_eq σ U M hK f₁ f₂ h
  have hgbase : ∀ (t : FixedLabels H U) {W : C} (π : W ⟶ t.base.unop.left),
      (M.map (g t π)).base = eqToHom (hob t) ≫ G.singleObjSection.toFunctor.map π.op ≫
        eqToHom (Functor.congr_obj hM (essLabel K U (Z t π))).symm := by
    intro t W π
    refine (hMmap (g t π)).trans ?_
    have h1 : (essChange σ U).map (g t π) =
        (show essLabel H U t.base ⟶ essLabel H U (Z t π) from
          ⟨(Over.homMk π : (Z t π).unop ⟶ t.base.unop).op, (1 : H.obj (op W))⟩) := by
      refine (essChange_map σ U _ _).trans ?_
      exact congrArg (Grothendieck.Hom.mk _) (map_one (σ.app (op W)).hom)
    rw [h1]
    exact congrArg (fun q => eqToHom _ ≫ q ≫ eqToHom _) (essAction_map_one ρ U _)
  -- the sieve on which a label arrow lifts
  let R : ∀ {t t' : FixedLabels H U} (p : t ⟶ t'), Sieve t'.base.unop.left := fun {t t'} p =>
    { arrows := fun W π => ∃ k : K.obj (op W),
        (σ.app (op W)).hom k = (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber)
      downward_closed := fun {W W' π} ⟨k, hk⟩ q => ⟨(K.map q.op).hom k, by
        rw [op_comp, H.map_comp, GrpCat.comp_apply, ← hk]
        exact ConcreteCategory.congr_hom (σ.naturality q.op) k⟩ }
  have hR : ∀ {t t' : FixedLabels H U} (p : t ⟶ t'), R p ∈ J t'.base.unop.left := by
    intro t t' p
    obtain ⟨W, π, hπ, hk⟩ := hlift (show H.obj (op t'.base.unop.left) from p.fiber)
    refine J.superset_covering ?_ hπ
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact hk
  let B : ∀ {t t' : FixedLabels H U} (p : t ⟶ t'), (ob t).base ⟶ (ob t').base :=
    fun {t t'} p => eqToHom (hob t) ≫ (fixedLabelsToAction ρ U).map p ≫ eqToHom (hob t').symm
  -- existence of the arrow over a label arrow
  have ex : ∀ (t t' : FixedLabels H U) (p : t ⟶ t'), ∃ m : ob t ⟶ ob t', m.base = B p ∧
      ∀ {W : C} (π : W ⟶ t'.base.unop.left) (k : K.obj (op W)),
        (σ.app (op W)).hom k = (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber) →
        m ≫ M.map (g t' π) = M.map (f p π k) := by
    intro t t' p
    have hch : ∀ (W : C) (π : W ⟶ t'.base.unop.left), R p π → ∃ k : K.obj (op W),
        (σ.app (op W)).hom k = (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber) :=
      fun W π h => h
    choose k hk using hch
    obtain ⟨m, hm, hcomm⟩ := Stack.prestack_grothendieck_exists_hom A.action
      G.singleObjSection.toFunctor J hPgr (R p) (hR p) (a := ob t) (b := ob t') (hob t') (B p)
      (c := fun W π _ => M.obj (essLabel K U (Z t' π)))
      (hc := fun W π _ => Functor.congr_obj hM (essLabel K U (Z t' π)))
      (m := fun W π _ => M.map (g t' π))
      (n := fun W π h => M.map (f p π (k W π h)))
      (hm := fun W π _ => hgbase t' π)
      (hn := fun W π h => by
        have e : (essChange σ U).map (f p π (k W π h)) =
            (show (essChange σ U).obj (essLabel K U t.base) ⟶ t' from p) ≫
              (essChange σ U).map (g t' π) := hfg p π _ (hk W π h)
        refine (hMmap _).trans ?_
        refine (congrArg (fun z => eqToHom _ ≫ (fixedLabelsToAction ρ U).map z ≫ eqToHom _)
          e).trans ?_
        refine (congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _)
          (Functor.map_comp (fixedLabelsToAction ρ U) _ _)).trans ?_
        rw [hMmap (g t' π)]
        refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)))).trans
              (Category.assoc _ _ _).symm))))
      (comp := fun W W' π q h => by
        let r0 : essLabel K U (Z t' π) ⟶ essLabel K U (Z t' (q ≫ π)) :=
          ⟨(Over.homMk q (by simp [Z]) : (Z t' (q ≫ π)).unop ⟶ (Z t' π).unop).op,
            (1 : K.obj (op W'))⟩
        refine ⟨M.map r0, ?_, ?_, ?_⟩
        · refine (hMmap r0).trans ?_
          have h1 : (essChange σ U).map r0 =
              (show essLabel H U (Z t' π) ⟶ essLabel H U (Z t' (q ≫ π)) from
                ⟨r0.base, (1 : H.obj (op W'))⟩) := by
            refine (essChange_map σ U _ _).trans ?_
            exact congrArg (Grothendieck.Hom.mk _) (map_one (σ.app (op W')).hom)
          rw [h1]
          exact congrArg (fun q => eqToHom _ ≫ q ≫ eqToHom _) (essAction_map_one ρ U _)
        · rw [← M.map_comp]
          refine congrArg M.map ((essMk_comp _ _ _ _).trans (essMk_congr ?_ ?_))
          · exact Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)
          · rw [_root_.map_one, _root_.one_mul]
        · rw [← M.map_comp]
          have e : f p π (k W π h) ≫ r0 = f p (q ≫ π) ((K.map q.op).hom (k W π h)) := by
            refine (essMk_comp _ _ _ _).trans (essMk_congr ?_ ?_)
            · exact (Category.assoc _ _ _).trans
                (congrArg (p.base ≫ ·) (Quiver.Hom.unop_inj (Over.OverMorphism.ext rfl)))
            · exact _root_.one_mul _
          rw [e]
          refine hMf _ _ ?_
          rw [hfg p (q ≫ π) _ (hk W' (q ≫ π) _), hfg p (q ≫ π) _ (by
            rw [op_comp, H.map_comp, GrpCat.comp_apply, ← hk W π h]
            exact ConcreteCategory.congr_hom (σ.naturality q.op) (k W π h))])
    refine ⟨m, hm, fun {W} π k' hk' => ?_⟩
    have h : R p π := ⟨k', hk'⟩
    refine (hcomm π h).trans (hMf _ _ ?_)
    rw [hfg p π _ (hk _ π h), hfg p π _ hk']
  have uniq : ∀ {t t' : FixedLabels H U} (R' : Sieve t'.base.unop.left), R' ∈ J t'.base.unop.left →
      ∀ (α β : ob t ⟶ ob t'), α.base = β.base →
      (∀ ⦃W : C⦄ (π : W ⟶ t'.base.unop.left), R' π →
        α ≫ M.map (g t' π) = β ≫ M.map (g t' π)) → α = β := by
    intro t t' R' hR' α β hαβ hsep
    refine action_hom_ext_of_cover A hF hR' (hob t') α β hαβ fun W π hπ => ?_
    exact ⟨ob (essLabel H U (Z t' π)), Functor.congr_obj hM _, M.map (g t' π), hgbase t' π,
      hsep π hπ⟩
  choose m0 hm0base hm0 using ex
  let m : ∀ {t t' : FixedLabels H U}, (t ⟶ t') → (ob t ⟶ ob t') := fun p => m0 _ _ p
  have hmbase : ∀ {t t' : FixedLabels H U} (p : t ⟶ t'), (m p).base = B p := fun p =>
    hm0base _ _ p
  have hm : ∀ {t t' : FixedLabels H U} (p : t ⟶ t') {W : C} (π : W ⟶ t'.base.unop.left)
      (k : K.obj (op W)),
      (σ.app (op W)).hom k = (H.map π.op).hom (show H.obj (op t'.base.unop.left) from p.fiber) →
      m p ≫ M.map (g t' π) = M.map (f p π k) := fun p => hm0 _ _ p
  have mbase_self : ∀ t : FixedLabels H U, B (𝟙 t) = 𝟙 _ := fun t => by
    simp [B]
  have mid : ∀ t : FixedLabels H U, m (𝟙 t) = 𝟙 _ := by
    intro t
    refine uniq (R (𝟙 t)) (hR _) _ _ ((hmbase _).trans (mbase_self t)) fun W π hπ => ?_
    obtain ⟨k, hk⟩ := hπ
    rw [hm (𝟙 t) π k hk, Category.id_comp]
    refine hMf _ _ ?_
    rw [hfg (𝟙 t) π k hk]
    exact Category.id_comp _
  have mcomp : ∀ {t t' t'' : FixedLabels H U} (p : t ⟶ t') (p' : t' ⟶ t''),
      m (p ≫ p') = m p ≫ m p' := by
    intro t t' t'' p p'
    let q : ∀ {W : C}, (W ⟶ t''.base.unop.left) → (W ⟶ t'.base.unop.left) :=
      fun π => π ≫ p'.base.unop.left
    let R' : Sieve t''.base.unop.left := R p' ⊓ (R p).pullback p'.base.unop.left
    have hR' : R' ∈ J t''.base.unop.left :=
      J.intersection_covering (hR p') (J.pullback_stable _ (hR p))
    refine uniq R' hR' _ _ ?_ fun W π hπ => ?_
    · rw [hmbase]
      change B (p ≫ p') = (m p).base ≫ (m p').base
      rw [hmbase, hmbase]
      simp [B]
    · obtain ⟨⟨k', hk'⟩, ⟨k, hk⟩⟩ := hπ
      have hk2 : (σ.app (op W)).hom k = (H.map (q π).op).hom
          (show H.obj (op t'.base.unop.left) from p.fiber) := hk
      let l : essLabel K U (Z t' (q π)) ⟶ essLabel K U (Z t'' π) :=
        ⟨(Over.homMk (𝟙 W) (by
          change 𝟙 W ≫ (π ≫ p'.base.unop.left) ≫ t'.base.unop.hom = π ≫ t''.base.unop.hom
          rw [Category.id_comp, Category.assoc, Over.w]) :
            (Z t'' π).unop ⟶ (Z t' (q π)).unop).op, k'⟩
      have hl : g t' (q π) ≫ l = f p' π k' := by
        refine (essMk_comp _ _ _ _).trans (essMk_congr ?_ ?_)
        · refine Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)
          change 𝟙 W ≫ π ≫ p'.base.unop.left = π ≫ p'.base.unop.left
          exact Category.id_comp _
        · rw [_root_.map_one, _root_.mul_one]
      have hk'' : (σ.app (op W)).hom (k' * k) =
          (H.map π.op).hom (show H.obj (op t''.base.unop.left) from (p ≫ p').fiber) := by
        rw [essComp_fiber, map_mul, map_mul, hk', hk2]
        congr 1
        simp only [q, op_comp, H.map_comp]
        rfl
      rw [hm (p ≫ p') π _ hk'', Category.assoc, hm p' π k' hk', ← hl, M.map_comp,
        ← Category.assoc, hm p (q π) k hk2, ← M.map_comp]
      refine hMf _ _ ((hfg (p ≫ p') π _ hk'').trans (Eq.symm ?_))
      exact (Functor.map_comp (essChange σ U) _ _).trans
        ((congrArg (· ≫ _) (hfg p (q π) k hk2)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((Functor.map_comp (essChange σ U) _ _).symm.trans
            ((congrArg _ hl).trans (hfg p' π k' hk')))).trans (Category.assoc _ _ _).symm)))
  let L : FixedLabels H U ⥤ A.action.Grothendieck :=
    { obj := ob
      map := fun p => m p
      map_id := mid
      map_comp := fun p p' => mcomp p p' }
  have hL : L ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U := by
    refine CategoryTheory.Functor.ext hob fun t t' p => ?_
    exact hmbase p
  have hres : ∀ {a c : FixedLabels K U} (f0 : a ⟶ c),
      m (t := (essChange σ U).obj a) (t' := (essChange σ U).obj c) ((essChange σ U).map f0) =
        M.map f0 := by
    intro a c f0
    refine uniq (t := (essChange σ U).obj a) (t' := (essChange σ U).obj c)
      (R ((essChange σ U).map f0)) (hR _) _ _ ?_ fun W π hπ => ?_
    · rw [hmbase]
      exact (hMmap f0).symm
    · obtain ⟨k, hk⟩ := hπ
      exact (hm ((essChange σ U).map f0) π k hk).trans ((hMf _ _
        ((hfg _ π k hk).trans (Functor.map_comp (essChange σ U) f0 _).symm)).trans
        (M.map_comp f0 (g ((essChange σ U).obj c) π)))
  refine ⟨L, hL, CategoryTheory.Functor.ext (fun _ => rfl) fun a c f0 => ?_⟩
  exact (hres f0).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Extension

/-- An object of the finer homotopy fixed fibre comes from the coarser one exactly when the
kernel labels act trivially. -/
@[blueprint "homotopy_fixed_fiber_essential_image"]
theorem HomotopyFixedFiber.exists_restrict_iso_iff {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsPrestack J]
    (hlift : ∀ {W : C} (s : H.obj (op W)), ∃ (W' : C) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ J W ∧
      ∃ k : K.obj (op W'), (σ.app (op W')).hom k = (H.map π.op).hom s)
    (U : C) (y : HomotopyFixedFiber τ A U) :
    (∃ x : HomotopyFixedFiber ρ A U,
        Nonempty ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).obj x ≅ y)) ↔
      ∀ (t : FixedLabels K U) (p : t ⟶ t), (changeFixedLabels σ (𝟙 U)).map p = 𝟙 _ →
        ((HomotopyFixedFiber.inclusion τ A U).obj y).map p = 𝟙 _ := by
  have hj : changeFixedLabels σ (𝟙 U) = essChange σ U := changeFixedLabels_identity_eq_map σ U
  have hres : ∀ x : HomotopyFixedFiber ρ A U,
      (HomotopyFixedFiber.inclusion τ A U).obj
          ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).obj x) =
        changeFixedLabels σ (𝟙 U) ⋙ (HomotopyFixedFiber.inclusion ρ A U).obj x := fun x => by
    rfl
  constructor
  · rintro ⟨x, ⟨e⟩⟩ t p hp
    let E := ((HomotopyFixedFiber.inclusion τ A U).mapIso e).symm ≪≫ eqToIso (hres x)
    have n := E.hom.naturality p
    have h1 : (changeFixedLabels σ (𝟙 U) ⋙
        (HomotopyFixedFiber.inclusion ρ A U).obj x).map p = 𝟙 _ := by
      rw [Functor.comp_map, hp, CategoryTheory.Functor.map_id]
      rfl
    erw [h1, Category.comp_id] at n
    have := (cancel_mono (E.hom.app t)).1 (n.trans (Category.id_comp _).symm)
    exact this
  · intro hK
    have hτ : changeFixedLabels σ (𝟙 U) ⋙ fixedLabelsToAction ρ U = fixedLabelsToAction τ U := by
      rw [changeFixedLabels_comp_toAction, h]
    have hM : (HomotopyFixedFiber.inclusion τ A U).obj y ⋙
        Pseudofunctor.Grothendieck.forget A.action =
          essChange σ U ⋙ fixedLabelsToAction ρ U := by
      refine (Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const τ A U) y).trans ?_
      change fixedLabelsToAction τ U = _
      rw [← hτ, hj]
    obtain ⟨L, hL, e⟩ := exists_essExtension ρ σ U A hF hlift _ hM
      (fun t p hp => hK t p (by rw [hj]; exact hp))
    let x := HomotopyFixedFiber.mk ρ A U L hL
    refine ⟨x, ?_⟩
    have ex : (HomotopyFixedFiber.inclusion τ A U).obj
          ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).obj x) =
        (HomotopyFixedFiber.inclusion τ A U).obj y := by
      rw [hres, HomotopyFixedFiber.inclusion_obj_mk, hj]
      exact e
    have hx' : (HomotopyFixedFiber.inclusion τ A U).obj
          ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).obj x) ⋙
        Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction τ U :=
      Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const τ A U) _
    have hy' : (HomotopyFixedFiber.inclusion τ A U).obj y ⋙
        Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction τ U :=
      Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const τ A U) y
    have hψ : Functor.whiskerRight (eqToHom ex) (Pseudofunctor.Grothendieck.forget A.action) =
        eqToHom (hx'.trans hy'.symm) := by
      ext a
      simp only [Functor.whiskerRight_app, eqToHom_app, eqToHom_map]
    obtain ⟨ψ', -⟩ := homotopyFixedFiber_exists_hom τ A U _ y (eqToHom ex) hx' hy' hψ
    have := isGroupoid_homotopyFixedFiber τ A hF U
    have : IsIso ψ' := IsGroupoid.all_isIso ψ'
    exact ⟨asIso ψ'⟩

/-- A morphism conjugated by an identification of objects is trivial exactly when it is. -/
private theorem essConj_eq_id {E : Type*} [Category E] {a b : E} (p : a = b) (f : b ⟶ b) :
    eqToHom p ≫ f ≫ eqToHom p.symm = 𝟙 a ↔ f = 𝟙 b := by
  subst p
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The restriction of an object of the coarser-labelled fibre comes from the finer group after
restriction to another test object exactly when the kernel labels factoring through that test
object act trivially. -/
@[blueprint "homotopy_fixed_fiber_essential_image_restrict"]
theorem HomotopyFixedFiber.exists_restrict_iso_restrict_iff {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {J : GrothendieckTopology C} [F.IsPrestack J]
    (hlift : ∀ {W : C} (s : H.obj (op W)), ∃ (W' : C) (π : W' ⟶ W),
      Sieve.generate (Presieve.singleton π) ∈ J W ∧
      ∃ k : K.obj (op W'), (σ.app (op W')).hom k = (H.map π.op).hom s)
    {U U' : C} (g : U' ⟶ U) (y : HomotopyFixedFiber τ A U) :
    (∃ x : HomotopyFixedFiber ρ A U',
        Nonempty ((HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U')).obj x ≅
          (HomotopyFixedFiber.restrict τ (𝟙 K) τ (Category.id_comp _) A g).obj y)) ↔
      ∀ (b : Over U') (k : K.obj (op b.left)), (σ.app (op b.left)).hom k = 1 →
        ((HomotopyFixedFiber.inclusion τ A U).obj y).map
          (show (⟨op ((Over.map g).obj b), SingleObj.star (K.obj (op b.left))⟩ : FixedLabels K U) ⟶
              ⟨op ((Over.map g).obj b), SingleObj.star (K.obj (op b.left))⟩ from
            ⟨𝟙 (op ((Over.map g).obj b)), k⟩) = 𝟙 _ := by
  have hres := HomotopyFixedFiber.inclusion_obj_restrict τ (𝟙 K) τ (Category.id_comp _) A g y
  have key : ∀ (b : Over U') (k : K.obj (op b.left)),
      ((HomotopyFixedFiber.inclusion τ A U').obj
          ((HomotopyFixedFiber.restrict τ (𝟙 K) τ (Category.id_comp _) A g).obj y)).map
            (show essLabel K U' (op b) ⟶ essLabel K U' (op b) from ⟨𝟙 (op b), k⟩) = 𝟙 _ ↔
        ((HomotopyFixedFiber.inclusion τ A U).obj y).map
          (show essLabel K U (op ((Over.map g).obj b)) ⟶
              essLabel K U (op ((Over.map g).obj b)) from
            ⟨𝟙 (op ((Over.map g).obj b)), k⟩) = 𝟙 _ := by
    intro b k
    have hch : (changeFixedLabels (𝟙 K) g).map
          (show essLabel K U' (op b) ⟶ essLabel K U' (op b) from ⟨𝟙 (op b), k⟩) =
        (show essLabel K U (op ((Over.map g).obj b)) ⟶
            essLabel K U (op ((Over.map g).obj b)) from
          ⟨𝟙 (op ((Over.map g).obj b)), k⟩) := by
      refine (changeFixedLabels_map_mk K g (x := essLabel K U' (op b))
        (y := essLabel K U' (op b)) (𝟙 (op b)) k).trans ?_
      exact essMk_congr (CategoryTheory.Functor.map_id _ _) rfl
    have e := Functor.congr_hom hres
      (show essLabel K U' (op b) ⟶ essLabel K U' (op b) from ⟨𝟙 (op b), k⟩)
    rw [Functor.comp_map, hch] at e
    rw [e]
    exact essConj_eq_id _ _
  refine (HomotopyFixedFiber.exists_restrict_iso_iff ρ σ τ h A hF hlift U' _).trans ?_
  rw [changeFixedLabels_identity_eq_map σ U']
  constructor
  · intro hK b k hk
    refine (key b k).1 (hK (essLabel K U' (op b)) _ ?_)
    refine (essChange_map σ U' (𝟙 (op b)) k).trans ?_
    exact essMk_congr rfl hk
  · rintro hK ⟨⟨b⟩, u⟩ p hp
    obtain ⟨β, k⟩ := p
    change op b ⟶ op b at β
    change K.obj (op b.left) at k
    have h1 := (essChange_map σ U' β k).symm.trans hp
    have hβ : β = 𝟙 (op b) := congrArg Grothendieck.Hom.base h1
    subst hβ
    have hk : (σ.app (op b.left)).hom k = 1 := by
      have h2 := Grothendieck.congr h1
      rw [eqToHom_refl, Category.id_comp] at h2
      exact h2
    exact (key b k).2 (hK b k hk)

end HodgeAtoms
