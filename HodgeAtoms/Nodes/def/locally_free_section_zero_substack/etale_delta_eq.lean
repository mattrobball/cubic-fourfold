module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_delta_sa_comp
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}}

/-- The two arrows built from a pair of big-site arrows to two scheme-chart lifts of one
point, by inverting the two chart arrows at a common overlap chart, are equal. -/
@[blueprint "etale_delta_eq"]
theorem etaleDelta_eq {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {ι : Type (u + 1)} {Q : ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (g : ∀ i, Q i ⟶ W) (hg : ∀ i, IsEtaleSpaceHom (g i).φ)
    {i₁ i₂ : ι} {j : W.V.obj.Elements}
    {j₁' : (Q i₁).V.obj.Elements} {j₂' : (Q i₂).V.obj.Elements}
    {e₁ : j ⟶ (NatTrans.mapElements (g i₁).φ.hom).obj j₁'}
    {e₂ : j ⟶ (NatTrans.mapElements (g i₂).φ.hom).obj j₂'}
    {d : Y.toSchPseudofunctor.CoGrothendieck}
    (u₁ : d ⟶ etaleElemToCoGroth (Q i₁) j₁') (u₂ : d ⟶ etaleElemToCoGroth (Q i₂) j₂')
    (hEq : u₁ ≫ (etaleSiteHomToCoGroth (g i₁) j₁' ≫ etaleElemHomToCoGroth W e₁) =
      u₂ ≫ (etaleSiteHomToCoGroth (g i₂) j₂' ≫ etaleElemHomToCoGroth W e₂))
    {P : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (a : P ⟶ Q i₁) (b : P ⟶ Q i₂) (hab : a ≫ g i₁ = b ≫ g i₂)
    (p : P.V.obj.obj (op d.base))
    (ha : a.φ.hom.app (op d.base) p = (Q i₁).V.obj.map u₁.base.op j₁'.2)
    (hb : b.φ.hom.app (op d.base) p = (Q i₂).V.obj.map u₂.base.op j₂'.2)
    (hpt : (g i₁).φ.hom.app (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2) =
      (g i₂).φ.hom.app (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2))
    (hbase : u₁.base ≫ e₁.hom.unop = u₂.base ≫ e₂.hom.unop)
    (inst₁ : IsIso (etaleElemHomToCoGroth (Q i₁) (⟨u₁.base.op, rfl⟩ : j₁' ⟶ Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2))).fiber)
    (inst₂ : IsIso (etaleElemHomToCoGroth (Q i₂) (⟨u₂.base.op, rfl⟩ : j₂' ⟶ Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2))).fiber)
    (hsa : IsIso (etaleSiteHomToCoGroth a (Functor.elementsMk P.V.obj (op d.base) p)))
    (hsb : IsIso (etaleSiteHomToCoGroth b (Functor.elementsMk P.V.obj (op d.base) p))) :
    let eu₁ : etaleElemToCoGroth (Q i₁)
        (Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2)) ⟶
        etaleElemToCoGroth (Q i₁) j₁' :=
      etaleElemHomToCoGroth (Q i₁) (⟨u₁.base.op, rfl⟩ : j₁' ⟶ Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2))
    let eu₂ : etaleElemToCoGroth (Q i₂)
        (Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2)) ⟶
        etaleElemToCoGroth (Q i₂) j₂' :=
      etaleElemHomToCoGroth (Q i₂) (⟨u₂.base.op, rfl⟩ : j₂' ⟶ Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2))
    let δsa₁ : d ⟶ etaleElemToCoGroth (Q i₁)
        (Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2)) :=
      ⟨𝟙 d.base, u₁.fiber ≫ @CategoryTheory.inv _ _ _ _ eu₁.fiber inst₁ ≫
        (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app _⟩
    let δsa₂ : d ⟶ etaleElemToCoGroth (Q i₂)
        (Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2)) :=
      ⟨𝟙 d.base, u₂.fiber ≫ @CategoryTheory.inv _ _ _ _ eu₂.fiber inst₂ ≫
        (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app _⟩
    let hma' : etaleElemToCoGroth (Q i₁)
        (Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2)) =
        etaleElemToCoGroth (Q i₁)
          ((NatTrans.mapElements a.φ.hom).obj (Functor.elementsMk P.V.obj (op d.base) p)) :=
      congrArg _ (show (NatTrans.mapElements a.φ.hom).obj
          (Functor.elementsMk P.V.obj (op d.base) p) =
          Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2) from
        by
          show Functor.elementsMk (Q i₁).V.obj (op d.base) (a.φ.hom.app _ p) =
            Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2)
          rw [ha]).symm
    let hmb' : etaleElemToCoGroth (Q i₂)
        (Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2)) =
        etaleElemToCoGroth (Q i₂)
          ((NatTrans.mapElements b.φ.hom).obj (Functor.elementsMk P.V.obj (op d.base) p)) :=
      congrArg _ (show (NatTrans.mapElements b.φ.hom).obj
          (Functor.elementsMk P.V.obj (op d.base) p) =
          Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2) from
        by
          show Functor.elementsMk (Q i₂).V.obj (op d.base) (b.φ.hom.app _ p) =
            Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2)
          rw [hb]).symm
    let δ1 : d ⟶ etaleElemToCoGroth P (Functor.elementsMk P.V.obj (op d.base) p) :=
      δsa₁ ≫ eqToHom hma' ≫ @CategoryTheory.inv _ _ _ _
        (etaleSiteHomToCoGroth a (Functor.elementsMk P.V.obj (op d.base) p)) hsa
    let δ2 : d ⟶ etaleElemToCoGroth P (Functor.elementsMk P.V.obj (op d.base) p) :=
      δsa₂ ≫ eqToHom hmb' ≫ @CategoryTheory.inv _ _ _ _
        (etaleSiteHomToCoGroth b (Functor.elementsMk P.V.obj (op d.base) p)) hsb
    δ1 = δ2 := by
  letI := hsa
  letI := hsb
  letI := inst₁
  letI := inst₂
  -- `etaleElemHomToCoGroth` is functorial in the element morphism.
  have elemHom_comp : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {a b c : U.V.obj.Elements} (g₁ : a ⟶ b) (g₂ : b ⟶ c),
      etaleElemHomToCoGroth U (g₁ ≫ g₂) =
        etaleElemHomToCoGroth U g₂ ≫ etaleElemHomToCoGroth U g₁ := by
    intro U a b c g₁ g₂
    show (Pseudofunctor.CoGrothendieck.map U.v).map _ =
      (Pseudofunctor.CoGrothendieck.map U.v).map _ ≫
        (Pseudofunctor.CoGrothendieck.map U.v).map _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · simp
    · exact Discrete.hom_eq
  have elemHom_id : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (j : U.V.obj.Elements),
      etaleElemHomToCoGroth U (𝟙 j) = 𝟙 (etaleElemToCoGroth U j) := by
    intro U j
    have hinner : ∀ (src : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck)
        (a : src ⟶ src), a.base = 𝟙 (src.base) →
        (Pseudofunctor.CoGrothendieck.map U.v).map a =
          𝟙 ((Pseudofunctor.CoGrothendieck.map U.v).obj src) := by
      intro src a ha
      have h0 : a = 𝟙 src := by
        ext
        · exact ha
        · letI : Subsingleton (src.fiber ⟶
              ((ofAlgSpace U.V).toSchPseudofunctor.map a.base.op.toLoc).toFunctor.obj
                src.fiber) :=
            HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              _ _ _
          exact Subsingleton.elim _ _
      rw [h0, CategoryTheory.Functor.map_id]
    show (Pseudofunctor.CoGrothendieck.map U.v).map _ =
      𝟙 ((Pseudofunctor.CoGrothendieck.map U.v).obj _)
    exact hinner _ _ (by simp)
  have elemHom_eqToHom : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {x y : U.V.obj.Elements} (g : x ⟶ y) (h : y = x),
      g.hom = eqToHom (congrArg Functor.Elements.obj h.symm) →
      etaleElemHomToCoGroth U g = eqToHom (congrArg (etaleElemToCoGroth U) h) := by
    intro U x y g h hg
    cases h
    have hgg : g = 𝟙 x := by
      ext
      exact congrArg Opposite.unop hg
    rw [hgg, elemHom_id]
    simp
  have siteHom_congr : ∀ {P W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f f' : P ⟶ W) (h : f = f') (j : P.V.obj.Elements),
      etaleSiteHomToCoGroth f j = etaleSiteHomToCoGroth f' j ≫
        eqToHom (congrArg (etaleElemToCoGroth W)
          (congrArg (fun φ => (NatTrans.mapElements φ.hom).obj j)
            (congrArg EtaleSiteHom.φ h)).symm) := by
    intro P W f f' h j
    cases h
    exact (Category.comp_id _).symm
  -- Postcomposition with an arrow whose fibre is an isomorphism is injective
  -- on arrows with identity base.
  have fiber_cancel : ∀ {X A Z : Y.toSchPseudofunctor.CoGrothendieck} (f g : X ⟶ A)
      (Φ : A ⟶ Z) (hXA : X.base = A.base),
      f.base = eqToHom hXA →
      g.base = eqToHom hXA → IsIso Φ.fiber →
      f ≫ Φ = g ≫ Φ → f = g := by
    intro X A Z f g Φ hXA hf hg hΦiso hΦ
    haveI := hΦiso
    have e0 : f.base = g.base := hf.trans hg.symm
    have stepMap : ∀ {b₁ b₂ : X.base ⟶ A.base} (e : b₁ = b₂)
        (t : A.fiber ⟶ (Y.toSchPseudofunctor.map Φ.base.op.toLoc).toFunctor.obj Z.fiber),
        eqToHom (congrArg
            (fun b => (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj A.fiber) e) ≫
          (Y.toSchPseudofunctor.map b₂.op.toLoc).toFunctor.map t =
          (Y.toSchPseudofunctor.map b₁.op.toLoc).toFunctor.map t ≫
            eqToHom (congrArg
              (fun b => (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
                ((Y.toSchPseudofunctor.map Φ.base.op.toLoc).toFunctor.obj Z.fiber)) e) := by
      intro b₁ b₂ e t
      subst e
      simp
    have stepComp : ∀ {b₁ b₂ : X.base ⟶ A.base} (e : b₁ = b₂),
        eqToHom (congrArg
            (fun b => (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((Y.toSchPseudofunctor.map Φ.base.op.toLoc).toFunctor.obj Z.fiber)) e) ≫
          (Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc b₂.op.toLoc).inv.toNatTrans.app
            Z.fiber =
          (Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc b₁.op.toLoc).inv.toNatTrans.app
            Z.fiber ≫
            eqToHom (congrArg
              (fun b => (Y.toSchPseudofunctor.map (b ≫ Φ.base).op.toLoc).toFunctor.obj
                Z.fiber) e) := by
      intro b₁ b₂ e
      subst e
      simp
    have h1 : f.fiber ≫
          (Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.map Φ.fiber ≫
          (Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
            Z.fiber =
        (g.fiber ≫
          (Y.toSchPseudofunctor.map g.base.op.toLoc).toFunctor.map Φ.fiber ≫
          (Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc g.base.op.toLoc).inv.toNatTrans.app
            Z.fiber) ≫
          eqToHom (congrArg
            (fun b => (Y.toSchPseudofunctor.map (b ≫ Φ.base).op.toLoc).toFunctor.obj
              Z.fiber) e0.symm) :=
      Pseudofunctor.CoGrothendieck.Hom.congr hΦ
    refine Pseudofunctor.CoGrothendieck.Hom.ext f g e0 ?_
    show f.fiber = g.fiber ≫ eqToHom (congrArg
      (fun b => (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj A.fiber) e0.symm)
    refine (CategoryTheory.cancel_mono
      ((Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.map Φ.fiber ≫
        (Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
          Z.fiber)).mp ?_
    rw [Category.assoc,
      ← Category.assoc
        (eqToHom (congrArg
          (fun b => (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj A.fiber) e0.symm))
        ((Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.map Φ.fiber)
        ((Y.toSchPseudofunctor.mapComp Φ.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
          Z.fiber),
      stepMap e0.symm Φ.fiber, Category.assoc, stepComp e0.symm]
    simp only [Category.assoc] at h1 ⊢
    exact h1
  set y₁Elem : (Q i₁).V.obj.Elements :=
    Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2) with hy₁Elem
  set y₂Elem : (Q i₂).V.obj.Elements :=
    Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2) with hy₂Elem
  set pe : P.V.obj.Elements := Functor.elementsMk P.V.obj (op d.base) p with hpe
  have hma : (NatTrans.mapElements a.φ.hom).obj pe = y₁Elem := by
    show Functor.elementsMk (Q i₁).V.obj (op d.base) (a.φ.hom.app _ p) =
      Functor.elementsMk (Q i₁).V.obj (op d.base) ((Q i₁).V.obj.map u₁.base.op j₁'.2)
    rw [ha]
  have hmb : (NatTrans.mapElements b.φ.hom).obj pe = y₂Elem := by
    show Functor.elementsMk (Q i₂).V.obj (op d.base) (b.φ.hom.app _ p) =
      Functor.elementsMk (Q i₂).V.obj (op d.base) ((Q i₂).V.obj.map u₂.base.op j₂'.2)
    rw [hb]
  set α₁ : j₁' ⟶ y₁Elem := ⟨u₁.base.op, rfl⟩ with hα₁def
  set α₂ : j₂' ⟶ y₂Elem := ⟨u₂.base.op, rfl⟩ with hα₂def
  have hα₁hom : α₁.hom = u₁.base.op := rfl
  have hα₂hom : α₂.hom = u₂.base.op := rfl
  set β₁ : y₁Elem ⟶ (NatTrans.mapElements a.φ.hom).obj pe :=
    ⟨𝟙 _, by
      show (Q i₁).V.obj.map (𝟙 (op d.base)) ((Q i₁).V.obj.map u₁.base.op j₁'.2) =
        a.φ.hom.app (op d.base) p
      simp only [CategoryTheory.Functor.map_id]
      exact ha.symm⟩ with hβ₁def
  set β₁' : (NatTrans.mapElements a.φ.hom).obj pe ⟶ y₁Elem :=
    ⟨𝟙 _, by
      show (Q i₁).V.obj.map (𝟙 (op d.base)) (a.φ.hom.app (op d.base) p) =
        (Q i₁).V.obj.map u₁.base.op j₁'.2
      simp only [CategoryTheory.Functor.map_id]
      exact ha⟩ with hβ₁'def
  set β₂' : (NatTrans.mapElements b.φ.hom).obj pe ⟶ y₂Elem :=
    ⟨𝟙 _, by
      show (Q i₂).V.obj.map (𝟙 (op d.base)) (b.φ.hom.app (op d.base) p) =
        (Q i₂).V.obj.map u₂.base.op j₂'.2
      simp only [CategoryTheory.Functor.map_id]
      exact hb⟩ with hβ₂'def
  have hβ₁hom : β₁.hom = 𝟙 _ := rfl
  have hβ₁'hom : β₁'.hom = 𝟙 _ := rfl
  have hβ₂'hom : β₂'.hom = 𝟙 _ := rfl
  set eu₁ : etaleElemToCoGroth (Q i₁) y₁Elem ⟶ etaleElemToCoGroth (Q i₁) j₁' :=
    etaleElemHomToCoGroth (Q i₁) α₁ with heu₁
  set eu₂ : etaleElemToCoGroth (Q i₂) y₂Elem ⟶ etaleElemToCoGroth (Q i₂) j₂' :=
    etaleElemHomToCoGroth (Q i₂) α₂ with heu₂
  set δsa₁ : d ⟶ etaleElemToCoGroth (Q i₁) y₁Elem :=
    ⟨𝟙 d.base, u₁.fiber ≫ @CategoryTheory.inv _ _ _ _ eu₁.fiber inst₁ ≫
      (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app _⟩ with hδsa₁def
  set δsa₂ : d ⟶ etaleElemToCoGroth (Q i₂) y₂Elem :=
    ⟨𝟙 d.base, u₂.fiber ≫ @CategoryTheory.inv _ _ _ _ eu₂.fiber inst₂ ≫
      (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app _⟩ with hδsa₂def
  have hma' : etaleElemToCoGroth (Q i₁) y₁Elem =
      etaleElemToCoGroth (Q i₁) ((NatTrans.mapElements a.φ.hom).obj pe) :=
    congrArg _ hma.symm
  have hmb' : etaleElemToCoGroth (Q i₂) y₂Elem =
      etaleElemToCoGroth (Q i₂) ((NatTrans.mapElements b.φ.hom).obj pe) :=
    congrArg _ hmb.symm
  set δ1 : d ⟶ etaleElemToCoGroth P pe :=
    δsa₁ ≫ eqToHom hma' ≫ @CategoryTheory.inv _ _ _ _
      (etaleSiteHomToCoGroth a pe) hsa with hδ1def
  set δ2 : d ⟶ etaleElemToCoGroth P pe :=
    δsa₂ ≫ eqToHom hmb' ≫ @CategoryTheory.inv _ _ _ _
      (etaleSiteHomToCoGroth b pe) hsb with hδ2def
  show δ1 = δ2
  have hδsa₁ : δsa₁ ≫ eu₁ = u₁ := etaleDeltaSa_comp u₁ inst₁
  have hδsa₂ : δsa₂ ≫ eu₂ = u₂ := etaleDeltaSa_comp u₂ inst₂
  have hδ1S : δ1 ≫ etaleSiteHomToCoGroth a pe = δsa₁ ≫ eqToHom hma' := by
    simp only [hδ1def, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hnat1 : eu₁ ≫ etaleSiteHomToCoGroth (g i₁) j₁' =
      etaleSiteHomToCoGroth (g i₁) y₁Elem ≫
        etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁) :=
    etaleSiteHomToCoGroth_naturality (g i₁) α₁
  have hnat2 : eu₂ ≫ etaleSiteHomToCoGroth (g i₂) j₂' =
      etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
        etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).map α₂) :=
    etaleSiteHomToCoGroth_naturality (g i₂) α₂
  have helem1' : eqToHom hma' = etaleElemHomToCoGroth (Q i₁) β₁' :=
    (elemHom_eqToHom β₁' hma.symm hβ₁'hom).symm
  have hnatβ1' : eqToHom hma' ≫
        etaleSiteHomToCoGroth (g i₁) ((NatTrans.mapElements a.φ.hom).obj pe) =
      etaleSiteHomToCoGroth (g i₁) y₁Elem ≫
        etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map β₁') := by
    rw [helem1']
    exact etaleSiteHomToCoGroth_naturality (g i₁) β₁'
  have helem2 : eqToHom hmb' = etaleElemHomToCoGroth (Q i₂) β₂' :=
    (elemHom_eqToHom β₂' hmb.symm hβ₂'hom).symm
  have hnatβ2 : eqToHom hmb' ≫
        etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe) =
      etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
        etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).map β₂') := by
    rw [helem2]
    exact etaleSiteHomToCoGroth_naturality (g i₂) β₂'
  have helemW : (NatTrans.mapElements (g i₁).φ.hom).obj
        ((NatTrans.mapElements a.φ.hom).obj pe) =
      (NatTrans.mapElements (g i₂).φ.hom).obj
        ((NatTrans.mapElements b.φ.hom).obj pe) :=
    congrArg (fun φ => (NatTrans.mapElements φ.hom).obj pe) (congrArg EtaleSiteHom.φ hab)
  have hw2 : etaleElemToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).obj
        ((NatTrans.mapElements a.φ.hom).obj pe)) =
      etaleElemToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).obj
        ((NatTrans.mapElements b.φ.hom).obj pe)) :=
    congrArg _ helemW
  have hSG : etaleSiteHomToCoGroth a pe ≫
        etaleSiteHomToCoGroth (g i₁) ((NatTrans.mapElements a.φ.hom).obj pe) =
      (etaleSiteHomToCoGroth b pe ≫
        etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe)) ≫
        eqToHom hw2.symm :=
    (etaleSiteHomToCoGroth_comp a (g i₁) pe).symm.trans
      ((siteHom_congr (a ≫ g i₁) (b ≫ g i₂) hab pe).trans
        (congrArg (· ≫ eqToHom hw2.symm) (etaleSiteHomToCoGroth_comp b (g i₂) pe)))
  set eqW : (NatTrans.mapElements (g i₁).φ.hom).obj
        ((NatTrans.mapElements a.φ.hom).obj pe) ⟶
      (NatTrans.mapElements (g i₂).φ.hom).obj
        ((NatTrans.mapElements b.φ.hom).obj pe) :=
    eqToHom helemW with heqWdef
  have hgeq : eqW.hom = 𝟙 _ := by
    rw [heqWdef, CategoryTheory.Functor.Elements.eqToHom_hom]
    exact eqToHom_refl _ _
  have helemW' : eqToHom hw2.symm = etaleElemHomToCoGroth W eqW :=
    (elemHom_eqToHom eqW helemW.symm hgeq).symm
  set α₁' : j₁' ⟶ (NatTrans.mapElements a.φ.hom).obj pe := α₁ ≫ β₁ with hα₁'def
  have hα₁'hom : α₁'.hom = u₁.base.op := by
    show α₁.hom ≫ β₁.hom = u₁.base.op
    rw [hα₁hom, hβ₁hom]
    show u₁.base.op ≫ 𝟙 (op d.base) = u₁.base.op
    exact Category.comp_id _
  have hαα : α₁' ≫ β₁' = α₁ := by
    ext
    show (α₁'.hom ≫ β₁'.hom).unop = α₁.hom.unop
    rw [hα₁'hom, hβ₁'hom, hα₁hom]
    show (u₁.base.op ≫ 𝟙 (op d.base)).unop = u₁.base.op.unop
    rw [Category.comp_id]
  set Θ : (NatTrans.mapElements (g i₁).φ.hom).obj j₁' ⟶
        (NatTrans.mapElements (g i₂).φ.hom).obj y₂Elem :=
    ((NatTrans.mapElements (g i₁).φ.hom).map α₁' ≫ eqW) ≫
      (NatTrans.mapElements (g i₂).φ.hom).map β₂' with hΘdef
  have helemEq : e₁ ≫ Θ =
      e₂ ≫ (NatTrans.mapElements (g i₂).φ.hom).map α₂ := by
    have hhom1 : (e₁ ≫ Θ).hom = e₁.hom ≫ u₁.base.op := by
      show e₁.hom ≫ (((NatTrans.mapElements (g i₁).φ.hom).map α₁').hom ≫
          eqW.hom) ≫ ((NatTrans.mapElements (g i₂).φ.hom).map β₂').hom =
        e₁.hom ≫ u₁.base.op
      rw [NatTrans.mapElements_map_hom, NatTrans.mapElements_map_hom, hα₁'hom, hgeq,
        hβ₂'hom]
      show e₁.hom ≫ ((u₁.base.op ≫ 𝟙 (op d.base)) ≫ 𝟙 (op d.base)) =
        e₁.hom ≫ u₁.base.op
      exact congrArg (e₁.hom ≫ ·)
        ((Category.comp_id (u₁.base.op ≫ 𝟙 (op d.base))).trans
          (Category.comp_id u₁.base.op))
    have hhom2 : (e₂ ≫ (NatTrans.mapElements (g i₂).φ.hom).map α₂).hom =
        e₂.hom ≫ u₂.base.op := by
      show e₂.hom ≫ ((NatTrans.mapElements (g i₂).φ.hom).map α₂).hom =
        e₂.hom ≫ u₂.base.op
      rw [NatTrans.mapElements_map_hom, hα₂hom]
    ext
    simp only [hhom1, hhom2, CategoryTheory.unop_comp, Opposite.unop_op]
    exact hbase
  -- The common postcomposition.
  set Φ : etaleElemToCoGroth P pe ⟶ etaleElemToCoGroth W j :=
    etaleSiteHomToCoGroth a pe ≫
      etaleSiteHomToCoGroth (g i₁) ((NatTrans.mapElements a.φ.hom).obj pe) ≫
      etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
      etaleElemHomToCoGroth W e₁ with hΦdef
  have hΦ1 : δ1 ≫ Φ =
      u₁ ≫ etaleSiteHomToCoGroth (g i₁) j₁' ≫ etaleElemHomToCoGroth W e₁ := by
    calc δ1 ≫ Φ = δsa₁ ≫ eqToHom hma' ≫
            etaleSiteHomToCoGroth (g i₁) ((NatTrans.mapElements a.φ.hom).obj pe) ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [hΦdef, ← Category.assoc, hδ1S]
      _ = δsa₁ ≫ etaleSiteHomToCoGroth (g i₁) y₁Elem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map β₁') ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, hnatβ1']
      _ = δsa₁ ≫ etaleSiteHomToCoGroth (g i₁) y₁Elem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁) ≫
            etaleElemHomToCoGroth W e₁ := by
          have hcomp1 : etaleElemHomToCoGroth W
                ((NatTrans.mapElements (g i₁).φ.hom).map β₁') ≫
              etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') =
              etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁) := by
            rw [← elemHom_comp, ← CategoryTheory.Functor.map_comp, hαα]
          simp only [← Category.assoc, hcomp1]
      _ = δsa₁ ≫ eu₁ ≫ etaleSiteHomToCoGroth (g i₁) j₁' ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, ← hnat1]
      _ = u₁ ≫ etaleSiteHomToCoGroth (g i₁) j₁' ≫ etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, hδsa₁]
  have hΦ2 : δ2 ≫ Φ =
      u₂ ≫ etaleSiteHomToCoGroth (g i₂) j₂' ≫ etaleElemHomToCoGroth W e₂ := by
    calc δ2 ≫ Φ = δsa₂ ≫ eqToHom hmb' ≫ inv (etaleSiteHomToCoGroth b pe) ≫
            etaleSiteHomToCoGroth a pe ≫
            etaleSiteHomToCoGroth (g i₁) ((NatTrans.mapElements a.φ.hom).obj pe) ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [hΦdef, hδ2def, ← Category.assoc]
      _ = δsa₂ ≫ eqToHom hmb' ≫ inv (etaleSiteHomToCoGroth b pe) ≫
            (etaleSiteHomToCoGroth b pe ≫
              etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe)) ≫
            eqToHom hw2.symm ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, hSG]
      _ = δsa₂ ≫ eqToHom hmb' ≫
            etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe) ≫
            eqToHom hw2.symm ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          rw [show δsa₂ ≫ eqToHom hmb' ≫ inv (etaleSiteHomToCoGroth b pe) ≫
              (etaleSiteHomToCoGroth b pe ≫
                etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe)) ≫
              eqToHom hw2.symm ≫
              etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
              etaleElemHomToCoGroth W e₁ =
            δsa₂ ≫ eqToHom hmb' ≫
              ((inv (etaleSiteHomToCoGroth b pe) ≫ etaleSiteHomToCoGroth b pe) ≫
                etaleSiteHomToCoGroth (g i₂) ((NatTrans.mapElements b.φ.hom).obj pe)) ≫
              eqToHom hw2.symm ≫
              etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
              etaleElemHomToCoGroth W e₁ from by simp only [Category.assoc],
            IsIso.inv_hom_id]
          simp only [Category.id_comp, Category.assoc]
      _ = δsa₂ ≫ etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).map β₂') ≫
            eqToHom hw2.symm ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, hnatβ2]
      _ = δsa₂ ≫ etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).map β₂') ≫
            etaleElemHomToCoGroth W eqW ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
            etaleElemHomToCoGroth W e₁ := by
          simp only [← Category.assoc, helemW']
      _ = δsa₂ ≫ etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
            etaleElemHomToCoGroth W Θ ≫ etaleElemHomToCoGroth W e₁ := by
          have hcomp2 : etaleElemHomToCoGroth W
                ((NatTrans.mapElements (g i₂).φ.hom).map β₂') ≫
              etaleElemHomToCoGroth W eqW ≫
              etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') =
              etaleElemHomToCoGroth W Θ := by
            rw [hΘdef, elemHom_comp, elemHom_comp]
          simp only [← Category.assoc, hcomp2]
      _ = δsa₂ ≫ etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
            etaleElemHomToCoGroth W
              (e₂ ≫ (NatTrans.mapElements (g i₂).φ.hom).map α₂) := by
          have hcomp3 : etaleElemHomToCoGroth W Θ ≫ etaleElemHomToCoGroth W e₁ =
              etaleElemHomToCoGroth W
                (e₂ ≫ (NatTrans.mapElements (g i₂).φ.hom).map α₂) := by
            rw [← elemHom_comp, helemEq]
          simp only [← Category.assoc, hcomp3]
      _ = δsa₂ ≫ etaleSiteHomToCoGroth (g i₂) y₂Elem ≫
            etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₂).φ.hom).map α₂) ≫
            etaleElemHomToCoGroth W e₂ := by
          simp only [← Category.assoc, elemHom_comp]
      _ = δsa₂ ≫ eu₂ ≫ etaleSiteHomToCoGroth (g i₂) j₂' ≫
            etaleElemHomToCoGroth W e₂ := by
          simp only [← Category.assoc, ← hnat2]
      _ = u₂ ≫ etaleSiteHomToCoGroth (g i₂) j₂' ≫ etaleElemHomToCoGroth W e₂ := by
          simp only [← Category.assoc, hδsa₂]
  have hΦ : δ1 ≫ Φ = δ2 ≫ Φ := by
    rw [hΦ1, hΦ2]
    exact hEq
  have hbase1 : δ1.base = 𝟙 d.base := by
    have e1 : (eqToHom hma').base = 𝟙 d.base := by
      rw [coGrothendieck_eqToHom_base]
      exact eqToHom_refl _ _
    have hinv1 : (inv (etaleSiteHomToCoGroth a pe)).base = 𝟙 d.base := by
      have h1 := congrArg Pseudofunctor.CoGrothendieck.Hom.base
        (CategoryTheory.IsIso.inv_hom_id (etaleSiteHomToCoGroth a pe))
      have h1' : (CategoryTheory.inv (etaleSiteHomToCoGroth a pe)).base ≫
          𝟙 (etaleElemToCoGroth P pe).base = 𝟙 (etaleElemToCoGroth P pe).base := h1
      exact (Category.comp_id _).symm.trans h1'
    simp only [hδ1def, hδsa₁def, e1, hinv1,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base]
    exact (congrArg (𝟙 d.base ≫ ·) (Category.comp_id (𝟙 d.base))).trans
      (Category.comp_id (𝟙 d.base))
  have hbase2 : δ2.base = 𝟙 d.base := by
    have e2 : (eqToHom hmb').base = 𝟙 d.base := by
      rw [coGrothendieck_eqToHom_base]
      exact eqToHom_refl _ _
    have hinv2 : (inv (etaleSiteHomToCoGroth b pe)).base = 𝟙 d.base := by
      have h1 := congrArg Pseudofunctor.CoGrothendieck.Hom.base
        (CategoryTheory.IsIso.inv_hom_id (etaleSiteHomToCoGroth b pe))
      have h1' : (CategoryTheory.inv (etaleSiteHomToCoGroth b pe)).base ≫
          𝟙 (etaleElemToCoGroth P pe).base = 𝟙 (etaleElemToCoGroth P pe).base := h1
      exact (Category.comp_id _).symm.trans h1'
    simp only [hδ2def, hδsa₂def, e2, hinv2,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_id_base]
    exact (congrArg (𝟙 d.base ≫ ·) (Category.comp_id (𝟙 d.base))).trans
      (Category.comp_id (𝟙 d.base))
  have siteHom_fiber_isIso : ∀ {U V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : U ⟶ V) (j : U.V.obj.Elements), IsIso (etaleSiteHomToCoGroth f j).fiber := by
    intro U V f j
    show IsIso ((f.α j.1 j.2).hom ≫
      (Y.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _)
    infer_instance
  have elemHom_fiber_isIso : ∀ {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      {x y : U.V.obj.Elements} (g : x ⟶ y), IsIso (etaleElemHomToCoGroth U g).fiber := by
    intro U x y g
    show IsIso (((U.v.app ⟨y.1⟩).toFunctor.map
        (homOfEq (M := ULift.up (Discrete.mk y.2))
          (N := ULift.up (Discrete.mk (U.V.obj.map g.1 x.2))) U.V.obj g.2.symm)) ≫
      ((U.v.naturality g.1.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x.2))))
    infer_instance
  have hfibercomp : ∀ {X Z W : Y.toSchPseudofunctor.CoGrothendieck} (f : X ⟶ Z)
      (g : Z ⟶ W) [IsIso f.fiber] [IsIso g.fiber], IsIso (f ≫ g).fiber := by
    intro X Z W f g hf hg
    show IsIso (f.fiber ≫
      (Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.map g.fiber ≫
      (Y.toSchPseudofunctor.mapComp g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app
        W.fiber)
    infer_instance
  have hΦiso : IsIso Φ.fiber := by
    haveI : IsIso (etaleSiteHomToCoGroth a pe).fiber := siteHom_fiber_isIso a pe
    haveI : IsIso (etaleSiteHomToCoGroth (g i₁)
        ((NatTrans.mapElements a.φ.hom).obj pe)).fiber := siteHom_fiber_isIso _ _
    haveI : IsIso (etaleElemHomToCoGroth W
        ((NatTrans.mapElements (g i₁).φ.hom).map α₁')).fiber := elemHom_fiber_isIso _
    haveI : IsIso (etaleElemHomToCoGroth W e₁).fiber := elemHom_fiber_isIso _
    haveI : IsIso (etaleElemHomToCoGroth W
        ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
        etaleElemHomToCoGroth W e₁).fiber := hfibercomp _ _
    haveI : IsIso (etaleSiteHomToCoGroth (g i₁)
        ((NatTrans.mapElements a.φ.hom).obj pe) ≫
        (etaleElemHomToCoGroth W ((NatTrans.mapElements (g i₁).φ.hom).map α₁') ≫
          etaleElemHomToCoGroth W e₁)).fiber := hfibercomp _ _
    exact hfibercomp _ _
  exact fiber_cancel δ1 δ2 Φ rfl hbase1 hbase2 hΦiso hΦ

end HodgeAtoms.Stack
