module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.trivialized_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The underlying sheaf morphism of `(abelianQuotientStack.mapId).inv` at `P` is
`(J₀.overMapPullbackId (Type 0) U).inv.app P.torsor.sheaf`. -/
theorem abelianQuotientStack_mapId_inv {𝒞 : Type 1} [Category.{0} 𝒞]
    {J₀ : GrothendieckTopology 𝒞} {B₀ B₁ : Sheaf J₀ AddCommGrpCat.{0}} {d₀ : B₀ ⟶ B₁}
    (U : 𝒞) (P : sliceQuotientObjects J₀ B₀ B₁ d₀ U) :
    (((abelianQuotientStack J₀ B₀ B₁ d₀).mapId ⟨op U⟩).inv.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackId (Type 0) U).inv.app P.torsor.sheaf := by
  have hhom : (((abelianQuotientStack J₀ B₀ B₁ d₀).mapId ⟨op U⟩).hom.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackId (Type 0) U).hom.app P.torsor.sheaf := rfl
  have hid : (((abelianQuotientStack J₀ B₀ B₁ d₀).mapId ⟨op U⟩).inv.toNatTrans.app P).toIso.hom.hom ≫
      (((abelianQuotientStack J₀ B₀ B₁ d₀).mapId ⟨op U⟩).hom.toNatTrans.app P).toIso.hom.hom =
      𝟙 P.torsor.sheaf :=
    congrArg (fun k : P ⟶ P => k.toIso.hom.hom)
      (Cat.Hom.inv_hom_id_toNatTrans_app ((abelianQuotientStack J₀ B₀ B₁ d₀).mapId ⟨op U⟩) P)
  rw [hhom] at hid
  exact (cancel_mono ((J₀.overMapPullbackId (Type 0) U).hom.app P.torsor.sheaf)).mp
    (hid.trans ((J₀.overMapPullbackId (Type 0) U).inv_hom_id_app P.torsor.sheaf).symm)

/-- The underlying sheaf morphism of `(abelianQuotientStack.mapComp).inv` at `P` is
`(J₀.overMapPullbackComp (Type 0) a b).hom.app P.torsor.sheaf`. -/
theorem abelianQuotientStack_mapComp_inv {𝒞 : Type 1} [Category.{0} 𝒞]
    {J₀ : GrothendieckTopology 𝒞} {B₀ B₁ : Sheaf J₀ AddCommGrpCat.{0}} {d₀ : B₀ ⟶ B₁}
    {U V W₀ : 𝒞} (a : V ⟶ W₀) (b : W₀ ⟶ U) (P : sliceQuotientObjects J₀ B₀ B₁ d₀ U) :
    (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackComp (Type 0) a b).hom.app P.torsor.sheaf := by
  have hhom : (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app P).toIso.hom.hom =
      (J₀.overMapPullbackComp (Type 0) a b).inv.app P.torsor.sheaf := rfl
  have hid :
      (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).inv.toNatTrans.app P).toIso.hom.hom ≫
      (((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app P).toIso.hom.hom =
      𝟙 _ :=
    congrArg (fun k => k.toIso.hom.hom)
      (Cat.Hom.inv_hom_id_toNatTrans_app
        ((abelianQuotientStack J₀ B₀ B₁ d₀).mapComp b.op.toLoc a.op.toLoc) P)
  rw [hhom] at hid
  exact (cancel_mono ((J₀.overMapPullbackComp (Type 0) a b).inv.app P.torsor.sheaf)).mp
    (hid.trans ((J₀.overMapPullbackComp (Type 0) a b).hom_inv_id_app P.torsor.sheaf).symm)

/-- Extensionality for morphisms in a contravariant Grothendieck category with `eqToHom` on the
left-hand fibre morphism. -/
private theorem coGrothendieck_hom_ext {𝒞 : Type*} [Category* 𝒞]
    {F : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat}
    {x y : F.CoGrothendieck} (f g : x ⟶ y)
    (hb : f.base = g.base)
    (hf : f.fiber ≫ eqToHom (congrArg (fun u : x.base ⟶ y.base =>
      (F.map u.op.toLoc).toFunctor.obj y.fiber) hb) = g.fiber) :
    f = g := by
  cases f with | mk fb ff =>
  cases g with | mk gb gf =>
  dsimp only at hb hf
  subst hb
  simp only [eqToHom_refl, Category.comp_id] at hf
  subst hf
  rfl

/-- Evaluation of the fibre morphism of a composite in `(abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck`. -/
private theorem abelianQuotientStack_comp_fiber_app
    {𝒞 : Type 1} [Category.{0} 𝒞] {J : GrothendieckTopology 𝒞}
    {A₀ A₁ : Sheaf J AddCommGrpCat.{0}} {dAb : A₀ ⟶ A₁}
    {x y z : (abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck}
    (f : x ⟶ y) (g : y ⟶ z) (W : Over x.base)
    (p : x.fiber.torsor.sheaf.obj.obj (op W)) :
    (f ≫ g).fiber.toIso.hom.hom.hom.app (op W) p =
      z.fiber.torsor.sheaf.obj.map ((Over.mapComp f.base g.base).hom.app W).op
        (g.fiber.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
          (f.fiber.toIso.hom.hom.hom.app (op W) p)) :=
  congrArg (fun k =>
    k.hom.app (op W)
      (g.fiber.toIso.hom.hom.hom.app (op ((Over.map f.base).obj W))
        (f.fiber.toIso.hom.hom.hom.app (op W) p)))
    (abelianQuotientStack_mapComp_inv f.base g.base z.fiber)

/-- Evaluating a morphism postcomposed with `eqToHom` along an equality of pullback arrows. -/
private theorem quotientObject_pullback_eqToHom_app
    {𝒞 : Type 1} [Category.{0} 𝒞] {J : GrothendieckTopology 𝒞}
    {A₀ A₁ : Sheaf J AddCommGrpCat.{0}} {dAb : A₀ ⟶ A₁}
    {U V : 𝒞} {g₁ g₂ : U ⟶ V} (hg : g₁ = g₂)
    {Q : sliceQuotientObjects J A₀ A₁ dAb U}
    {P : sliceQuotientObjects J A₀ A₁ dAb V}
    (k : Q ⟶ QuotientObject.pullback J A₀ A₁ dAb g₁ P)
    (W : Over U) (x : Q.torsor.sheaf.obj.obj (op W)) :
    (k ≫ eqToHom (congrArg (fun u => QuotientObject.pullback J A₀ A₁ dAb u P) hg)).toIso.hom.hom.hom.app
        (op W) x =
      P.torsor.sheaf.obj.map
        (Over.homMk (𝟙 W.left) (by
          change 𝟙 W.left ≫ (W.hom ≫ g₁) = W.hom ≫ g₂
          rw [Category.id_comp, hg]) :
          (Over.map g₂).obj W ⟶ (Over.map g₁).obj W).op
        (k.toIso.hom.hom.hom.app (op W) x) := by
  subst hg
  rw [eqToHom_refl, Category.comp_id]
  have hid : (Over.homMk (𝟙 W.left) (by
      change 𝟙 W.left ≫ (W.hom ≫ g₁) = W.hom ≫ g₁
      rw [Category.id_comp]) :
      (Over.map g₁).obj W ⟶ (Over.map g₁).obj W) = 𝟙 _ :=
    Over.OverMorphism.ext rfl
  rw [hid, op_id]
  exact (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_id _) _).symm

/-- Two functors `F₁, F₂ : 𝒳 ⥤ (abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck` whose images
have equal base objects, compatible base morphisms, and trivializations with matching sections and
restriction laws are canonically naturally isomorphic over the given base equalities. -/
theorem abelianQuotientStack_natIso_of_trivializations
    {𝒞 : Type 1} [Category.{0} 𝒞] (J : GrothendieckTopology 𝒞)
    (A₀ A₁ : Sheaf J AddCommGrpCat.{0}) (dAb : A₀ ⟶ A₁)
    {𝒳 : Type 1} [Category.{0} 𝒳]
    (F₁ F₂ : 𝒳 ⥤ (abelianQuotientStack J A₀ A₁ dAb).CoGrothendieck)
    (hBase : ∀ y, (F₁.obj y).base = (F₂.obj y).base)
    (hBaseMap : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂),
      (F₁.map φ).base ≫ eqToHom (hBase y₂) = eqToHom (hBase y₁) ≫ (F₂.map φ).base)
    (b₁ : ∀ y, (A₁.over (F₁.obj y).base).obj.obj (op (Over.mk (𝟙 (F₁.obj y).base))))
    (e₁ : ∀ y, QuotientObject.Trivialization J A₀ A₁ dAb (F₁.obj y).base (F₁.obj y).fiber (b₁ y))
    (b₂ : ∀ y, (A₁.over (F₂.obj y).base).obj.obj (op (Over.mk (𝟙 (F₂.obj y).base))))
    (e₂ : ∀ y, QuotientObject.Trivialization J A₀ A₁ dAb (F₂.obj y).base (F₂.obj y).fiber (b₂ y))
    (hbMatch : ∀ y, A₁.obj.map (eqToHom (hBase y)).op (b₂ y) = b₁ y)
    (he₁Nat : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (W : (Over (F₁.obj y₁).base)ᵒᵖ),
      (F₁.map φ).fiber.toIso.hom.hom.hom.app W
        ((e₁ y₁).iso.hom.hom.hom.app W
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₁).base) W 1)) =
        (e₁ y₂).iso.hom.hom.hom.app (op ((Over.map (F₁.map φ).base).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base)
            (op ((Over.map (F₁.map φ).base).obj W.unop)) 1))
    (he₂Nat : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (W : (Over (F₂.obj y₁).base)ᵒᵖ),
      (F₂.map φ).fiber.toIso.hom.hom.hom.app W
        ((e₂ y₁).iso.hom.hom.hom.app W
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₁).base) W 1)) =
        (e₂ y₂).iso.hom.hom.hom.app (op ((Over.map (F₂.map φ).base).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base)
            (op ((Over.map (F₂.map φ).base).obj W.unop)) 1)) :
    ∃ η : F₁ ≅ F₂, ∀ y, (η.hom.app y).base = eqToHom (hBase y) := by
  classical
  let W_obj (y : 𝒳) : Over (F₂.obj y).base :=
    (Over.map (eqToHom (hBase y))).obj (Over.mk (𝟙 (F₁.obj y).base))
  let p_sec (y : 𝒳) :
      (QuotientObject.pullback J A₀ A₁ dAb (eqToHom (hBase y))
        (F₂.obj y).fiber).torsor.sheaf.obj.obj (op (Over.mk (𝟙 (F₁.obj y).base))) :=
    (e₂ y).iso.hom.hom.hom.app (op (W_obj y))
      (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y).base) (op (W_obj y)) 1)
  have hp_toB : ∀ y : 𝒳,
      (QuotientObject.pullback J A₀ A₁ dAb (eqToHom (hBase y))
        (F₂.obj y).fiber).toB (Over.mk (𝟙 (F₁.obj y).base)) (p_sec y) = b₁ y := by
    intro y
    change (F₂.obj y).fiber.toB (W_obj y) (p_sec y) = b₁ y
    have h1 := (e₂ y).toB_eq (W_obj y) 0
    rw [ofAdd_zero, map_zero, zero_add] at h1
    refine h1.trans ?_
    have hw : (W_obj y).hom = eqToHom (hBase y) := Category.id_comp _
    change A₁.obj.map (W_obj y).hom.op (b₂ y) = b₁ y
    rw [hw]
    exact hbMatch y
  choose fibHom hfibApp _ using fun y : 𝒳 =>
    existsUnique_hom_of_trivialization J A₀ A₁ dAb (F₁.obj y).base
      (F₁.obj y).fiber
      (QuotientObject.pullback J A₀ A₁ dAb (eqToHom (hBase y)) (F₂.obj y).fiber)
      (b₁ y) (e₁ y) (p_sec y) (hp_toB y)
  let ηHom (y : 𝒳) : F₁.obj y ⟶ F₂.obj y := ⟨eqToHom (hBase y), fibHom y⟩
  have hηIso : ∀ y : 𝒳, IsIso (ηHom y) := fun y =>
    totalCategory_isIso_of_isIso_base
      (fun S => abelianQuotientStack_isGroupoid J A₀ A₁ dAb S.unop)
      (ηHom y) (inferInstanceAs (IsIso (eqToHom (hBase y))))
  have hηNat : ∀ {y₁ y₂ : 𝒳} (φ : y₁ ⟶ y₂),
      F₁.map φ ≫ ηHom y₂ = ηHom y₁ ≫ F₂.map φ := by
    intro y₁ y₂ φ
    have hbm : (F₁.map φ ≫ ηHom y₂).base = (ηHom y₁ ≫ F₂.map φ).base := hBaseMap φ
    refine coGrothendieck_hom_ext (F₁.map φ ≫ ηHom y₂) (ηHom y₁ ≫ F₂.map φ) hbm ?_
    let fComp : (F₁.obj y₁).base ⟶ (F₂.obj y₂).base := eqToHom (hBase y₁) ≫ (F₂.map φ).base
    let tgt := QuotientObject.pullback J A₀ A₁ dAb fComp (F₂.obj y₂).fiber
    let orig₁ := (e₁ y₁).iso.hom.hom.hom.app (op (Over.mk (𝟙 (F₁.obj y₁).base)))
      (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₁).base)
        (op (Over.mk (𝟙 (F₁.obj y₁).base))) 1)
    let W_tgt : Over (F₂.obj y₂).base := (Over.map fComp).obj (Over.mk (𝟙 (F₁.obj y₁).base))
    let p_tgt : tgt.torsor.sheaf.obj.obj (op (Over.mk (𝟙 (F₁.obj y₁).base))) :=
      (e₂ y₂).iso.hom.hom.hom.app (op W_tgt)
        (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op W_tgt) 1)
    have hRhs : (ηHom y₁ ≫ F₂.map φ).fiber.toIso.hom.hom.hom.app
        (op (Over.mk (𝟙 (F₁.obj y₁).base))) orig₁ = p_tgt := by
      refine (abelianQuotientStack_comp_fiber_app (ηHom y₁) (F₂.map φ)
        (Over.mk (𝟙 (F₁.obj y₁).base)) orig₁).trans ?_
      let uR : op ((Over.map (F₂.map φ).base).obj (W_obj y₁)) ⟶ op W_tgt :=
        ((Over.mapComp (eqToHom (hBase y₁)) (F₂.map φ).base).hom.app
          (Over.mk (𝟙 (F₁.obj y₁).base))).op
      have hstep1 : (F₂.obj y₂).fiber.torsor.sheaf.obj.map uR
          ((F₂.map φ).fiber.toIso.hom.hom.hom.app (op (W_obj y₁))
            ((fibHom y₁).toIso.hom.hom.hom.app (op (Over.mk (𝟙 (F₁.obj y₁).base))) orig₁)) =
          (F₂.obj y₂).fiber.torsor.sheaf.obj.map uR
            ((e₂ y₂).iso.hom.hom.hom.app (op ((Over.map (F₂.map φ).base).obj (W_obj y₁)))
              (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base)
                (op ((Over.map (F₂.map φ).base).obj (W_obj y₁))) 1)) :=
        congrArg ((F₂.obj y₂).fiber.torsor.sheaf.obj.map uR)
          ((congrArg ((F₂.map φ).fiber.toIso.hom.hom.hom.app (op (W_obj y₁))) (hfibApp y₁)).trans
            (he₂Nat φ (op (W_obj y₁))))
      refine hstep1.trans ?_
      have hnatE2 := ConcreteCategory.congr_hom ((e₂ y₂).iso.hom.hom.hom.naturality uR)
        (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) _ 1)
      refine hnatE2.symm.trans ?_
      change (e₂ y₂).iso.hom.hom.hom.app (op W_tgt)
          (((abelianSheafToGrpSheaf _).obj (A₀.over (F₂.obj y₂).base)).obj.map uR
            (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) _ 1)) = _
      congr 1
      rw [map_one, map_one, map_one]
    have hp_tgt_toB : tgt.toB (Over.mk (𝟙 (F₁.obj y₁).base)) p_tgt = b₁ y₁ := by
      have h1 := (ηHom y₁ ≫ F₂.map φ).fiber.compatible (Over.mk (𝟙 (F₁.obj y₁).base)) orig₁
      have h2 := (e₁ y₁).toB_eq (Over.mk (𝟙 (F₁.obj y₁).base)) 0
      rw [ofAdd_zero, map_zero, zero_add] at h2
      refine (congrArg (tgt.toB (Over.mk (𝟙 (F₁.obj y₁).base))) hRhs.symm).trans
        (h1.trans (h2.trans ?_))
      change A₁.obj.map (𝟙 (F₁.obj y₁).base).op (b₁ y₁) = b₁ y₁
      rw [op_id]
      exact ConcreteCategory.congr_hom (A₁.obj.map_id _) _
    have huniq := existsUnique_hom_of_trivialization J A₀ A₁ dAb (F₁.obj y₁).base
      (F₁.obj y₁).fiber tgt (b₁ y₁) (e₁ y₁) p_tgt hp_tgt_toB
    have hLhs : (((F₁.map φ ≫ ηHom y₂).fiber ≫
        eqToHom (congrArg (fun u => QuotientObject.pullback J A₀ A₁ dAb u (F₂.obj y₂).fiber) hbm) :
        (F₁.obj y₁).fiber ⟶ tgt)).toIso.hom.hom.hom.app
          (op (Over.mk (𝟙 (F₁.obj y₁).base))) orig₁ = p_tgt := by
      let u3 : op ((Over.map ((F₁.map φ).base ≫ eqToHom (hBase y₂))).obj
          (Over.mk (𝟙 (F₁.obj y₁).base))) ⟶ op W_tgt :=
        (Over.homMk (𝟙 (F₁.obj y₁).base) (by
          change 𝟙 _ ≫ (𝟙 _ ≫ (F₁.map φ).base ≫ eqToHom (hBase y₂)) = 𝟙 _ ≫ fComp
          rw [Category.id_comp, hBaseMap φ]) :
          W_tgt ⟶ (Over.map ((F₁.map φ).base ≫ eqToHom (hBase y₂))).obj
            (Over.mk (𝟙 (F₁.obj y₁).base))).op
      let u2 : op ((Over.map (eqToHom (hBase y₂))).obj ((Over.map (F₁.map φ).base).obj
          (Over.mk (𝟙 (F₁.obj y₁).base)))) ⟶
          op ((Over.map ((F₁.map φ).base ≫ eqToHom (hBase y₂))).obj
            (Over.mk (𝟙 (F₁.obj y₁).base))) :=
        ((Over.mapComp (F₁.map φ).base (eqToHom (hBase y₂))).hom.app
          (Over.mk (𝟙 (F₁.obj y₁).base))).op
      refine (quotientObject_pullback_eqToHom_app hbm (F₁.map φ ≫ ηHom y₂).fiber
        (Over.mk (𝟙 (F₁.obj y₁).base)) orig₁).trans ?_
      refine (congrArg ((F₂.obj y₂).fiber.torsor.sheaf.obj.map u3)
        (abelianQuotientStack_comp_fiber_app (F₁.map φ) (ηHom y₂)
          (Over.mk (𝟙 (F₁.obj y₁).base)) orig₁)).trans ?_
      let u_from : (Over.map (F₁.map φ).base).obj (Over.mk (𝟙 (F₁.obj y₁).base)) ⟶
          Over.mk (𝟙 (F₁.obj y₂).base) := Over.mkIdTerminal.from _
      let u1 : op (W_obj y₂) ⟶
          op ((Over.map (eqToHom (hBase y₂))).obj ((Over.map (F₁.map φ).base).obj
            (Over.mk (𝟙 (F₁.obj y₁).base)))) :=
        ((Over.map (eqToHom (hBase y₂))).map u_from).op
      have hnat_e₁2 := ConcreteCategory.congr_hom ((e₁ y₂).iso.hom.hom.hom.naturality u_from.op)
        (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base)
          (op (Over.mk (𝟙 (F₁.obj y₂).base))) 1)
      have h1_eq : (e₁ y₂).iso.hom.hom.hom.app
          (op ((Over.map (F₁.map φ).base).obj (Over.mk (𝟙 (F₁.obj y₁).base))))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base) _ 1) =
          (F₁.obj y₂).fiber.torsor.sheaf.obj.map u_from.op
            ((e₁ y₂).iso.hom.hom.hom.app (op (Over.mk (𝟙 (F₁.obj y₂).base)))
              (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base) _ 1)) := by
        refine Eq.trans ?_ hnat_e₁2
        change _ = (e₁ y₂).iso.hom.hom.hom.app _
          (((abelianSheafToGrpSheaf _).obj (A₀.over (F₁.obj y₂).base)).obj.map u_from.op
            (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base) _ 1))
        congr 1
        rw [map_one, map_one, map_one]
      have hnat_fib2 := ConcreteCategory.congr_hom ((fibHom y₂).toIso.hom.hom.hom.naturality u_from.op)
        ((e₁ y₂).iso.hom.hom.hom.app (op (Over.mk (𝟙 (F₁.obj y₂).base)))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₁.obj y₂).base)
            (op (Over.mk (𝟙 (F₁.obj y₂).base))) 1))
      have hinner : (fibHom y₂).toIso.hom.hom.hom.app
          (op ((Over.map (F₁.map φ).base).obj (Over.mk (𝟙 (F₁.obj y₁).base))))
          ((F₁.map φ).fiber.toIso.hom.hom.hom.app (op (Over.mk (𝟙 (F₁.obj y₁).base))) orig₁) =
          (F₂.obj y₂).fiber.torsor.sheaf.obj.map u1
            ((e₂ y₂).iso.hom.hom.hom.app (op (W_obj y₂))
              (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op (W_obj y₂)) 1)) :=
        ((congrArg ((fibHom y₂).toIso.hom.hom.hom.app _)
          ((he₁Nat φ (op (Over.mk (𝟙 (F₁.obj y₁).base)))).trans h1_eq)).trans hnat_fib2).trans
          (congrArg ((F₂.obj y₂).fiber.torsor.sheaf.obj.map u1) (hfibApp y₂))
      refine (congrArg (fun x => (F₂.obj y₂).fiber.torsor.sheaf.obj.map u3
        ((F₂.obj y₂).fiber.torsor.sheaf.obj.map u2 x)) hinner).trans ?_
      have hcomp1 := (ConcreteCategory.congr_hom
        ((F₂.obj y₂).fiber.torsor.sheaf.obj.map_comp u1 u2)
        ((e₂ y₂).iso.hom.hom.hom.app (op (W_obj y₂))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op (W_obj y₂)) 1))).symm
      have hcomp2 := (ConcreteCategory.congr_hom
        ((F₂.obj y₂).fiber.torsor.sheaf.obj.map_comp (u1 ≫ u2) u3)
        ((e₂ y₂).iso.hom.hom.hom.app (op (W_obj y₂))
          (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op (W_obj y₂)) 1))).symm
      refine ((congrArg ((F₂.obj y₂).fiber.torsor.sheaf.obj.map u3) hcomp1).trans hcomp2).trans ?_
      have hnatE2 := ConcreteCategory.congr_hom
        ((e₂ y₂).iso.hom.hom.hom.naturality ((u1 ≫ u2) ≫ u3))
        (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op (W_obj y₂)) 1)
      refine hnatE2.symm.trans ?_
      change (e₂ y₂).iso.hom.hom.hom.app (op W_tgt)
          (((abelianSheafToGrpSheaf _).obj (A₀.over (F₂.obj y₂).base)).obj.map ((u1 ≫ u2) ≫ u3)
            (abelianSheafToGrpSheafObjEquiv (A₀.over (F₂.obj y₂).base) (op (W_obj y₂)) 1)) = _
      congr 1
      rw [map_one, map_one, map_one]
    exact huniq.unique hLhs hRhs
  let η : F₁ ≅ F₂ :=
    { hom := { app := ηHom, naturality := fun _ _ φ => hηNat φ }
      inv :=
        { app := fun y => @inv _ _ _ _ (ηHom y) (hηIso y)
          naturality := fun {y₁ y₂} φ => by
            have : IsIso (ηHom y₁) := hηIso y₁
            have : IsIso (ηHom y₂) := hηIso y₂
            rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
            exact (hηNat φ).symm }
      hom_inv_id := by
        apply NatTrans.ext; funext y
        have : IsIso (ηHom y) := hηIso y
        exact IsIso.hom_inv_id (ηHom y)
      inv_hom_id := by
        apply NatTrans.ext; funext y
        have : IsIso (ηHom y) := hηIso y
        exact IsIso.inv_hom_id (ηHom y) }
  exact ⟨η, fun _ => rfl⟩

end HodgeAtoms.Stack
