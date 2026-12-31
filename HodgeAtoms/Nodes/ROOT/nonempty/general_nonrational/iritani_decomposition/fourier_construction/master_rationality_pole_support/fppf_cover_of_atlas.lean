module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma schemeStack_hom_eq {U W : Scheme.{u}}
    {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩} (f g : a ⟶ b) : f = g := by
  cases f
  cases g
  congr 1

private lemma yoneda_preimage_eq_app_id {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y) :
    yoneda.preimage f = f.app (op X) (𝟙 X) := by
  have h : (yoneda.map (yoneda.preimage f)).app (op X) (𝟙 X) = yoneda.preimage f :=
    Category.id_comp (yoneda.preimage f)
  rw [yoneda.map_preimage] at h
  exact h.symm

private theorem sieve_generate_singleton_mem_bigFlat_etale {Z : StackInGroupoids.{u}}
    {w y : Z.toSchPseudofunctor.CoGrothendieck} (p : w ⟶ y)
    [Etale p.base] [Surjective p.base] :
    Sieve.generate (Presieve.singleton p) ∈
      (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology y := by
  have : Smooth p.base := inferInstance
  have : Flat p.base := inferInstance
  have : LocallyOfFinitePresentation p.base := inferInstance
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck
    (Scheme.Hom.singleton_mem_fppfPrecoverage p.base)

/-- Canonical arrow in `(schemeStack U).CoGrothendieck` from `⟨W, ⟨⟨f⟩⟩⟩` to `⟨U, ⟨⟨𝟙 U⟩⟩⟩`. -/
private def schemeStackToTop {U W : Scheme.{u}} (f : W ⟶ U) :
    (⟨W, ULift.up (Discrete.mk f)⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩ :=
  ⟨f, eqToHom (by
    change ULift.up (Discrete.mk f) = ULift.up (Discrete.mk (f ≫ 𝟙 U))
    rw [Category.comp_id])⟩

/-- Canonical arrow in `(schemeStack U).CoGrothendieck` lifting `g : W' ⟶ W` over `f : W ⟶ U`. -/
private def schemeStackLiftHom {U W' W : Scheme.{u}} (g : W' ⟶ W) (f : W ⟶ U) :
    (⟨W', ULift.up (Discrete.mk (g ≫ f))⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W, ULift.up (Discrete.mk f)⟩ :=
  ⟨g, eqToHom rfl⟩

private lemma schemeStackLiftHom_comp_toTop {U W' W : Scheme.{u}} (g : W' ⟶ W) (f : W ⟶ U) :
    schemeStackLiftHom g f ≫ schemeStackToTop f = schemeStackToTop (g ≫ f) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  exact schemeStack_hom_eq _ _

/-- Vertical morphism in `Z.CoGrothendieck` induced by a fibre morphism `α : x ⟶ y` over `W`. -/
private def vertHom {Z : StackInGroupoids.{u}} {W : Scheme.{u}}
    {x y : Z.toSchPseudofunctor.obj ⟨op W⟩} (α : x ⟶ y) :
    (⟨W, x⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨W, y⟩ :=
  ⟨𝟙 W, α ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app y⟩

private lemma vertHom_id {Z : StackInGroupoids.{u}} {W : Scheme.{u}}
    (x : Z.toSchPseudofunctor.obj ⟨op W⟩) :
    vertHom (Z := Z) (𝟙 x) = 𝟙 (⟨W, x⟩ : Z.toSchPseudofunctor.CoGrothendieck) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp [vertHom]

private lemma vertHom_comp {Z : StackInGroupoids.{u}} {W : Scheme.{u}}
    {x y z : Z.toSchPseudofunctor.obj ⟨op W⟩} (α : x ⟶ y) (β : y ⟶ z) :
    vertHom (Z := Z) (α ≫ β) = vertHom (Z := Z) α ≫ vertHom (Z := Z) β := by
  let hid : (⟨W, y⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨W, z⟩ := vertHom (Z := Z) β
  have h1 := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp hid)
  have hL : (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app y ≫
      (Z.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
        (β ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app z) ≫
      (Z.toSchPseudofunctor.mapComp (𝟙 W).op.toLoc (𝟙 W).op.toLoc).inv.toNatTrans.app z =
      (β ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app z) ≫ eqToHom (by simp) := h1
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp _).symm ?_
  change (α ≫ β) ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app z =
    ((α ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app y) ≫
      (Z.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
        (β ≫ (Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app z) ≫
      (Z.toSchPseudofunctor.mapComp (𝟙 W).op.toLoc (𝟙 W).op.toLoc).inv.toNatTrans.app z) ≫
      eqToHom (by simp)
  rw [Category.assoc α ((Z.toSchPseudofunctor.mapId ⟨op W⟩).inv.toNatTrans.app y), hL,
    Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma eqToHom_comp_map_schemeStackToTop {Z : StackInGroupoids.{u}} {U W : Scheme.{u}}
    (u : StackInGroupoids.Hom (schemeStack U) Z) {k₁ k₂ : W ⟶ U} (h : k₁ = k₂) :
    eqToHom (congrArg (fun k : W ⟶ U =>
        (Pseudofunctor.CoGrothendieck.map u).obj ⟨W, ULift.up (Discrete.mk k)⟩) h) ≫
      (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop k₂) =
    (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop k₁) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
private lemma eqToHom_comp_vertHom_comp_toTop {Z : StackInGroupoids.{u}} {U W : Scheme.{u}}
    (u : StackInGroupoids.Hom (schemeStack U) Z)
    {a₁ a₂ b₁ b₂ : W ⟶ U} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (φ₁ : (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk a₁)) ⟶
      (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₁)))
    (φ₂ : (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk a₂)) ⟶
      (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₂)))
    (hφ : (u.app ⟨op W⟩).toFunctor.map
        (eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) ha.symm)) ≫ φ₁ =
      φ₂ ≫ (u.app ⟨op W⟩).toFunctor.map
        (eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) hb.symm))) :
    eqToHom (congrArg (fun k : W ⟶ U =>
        (Pseudofunctor.CoGrothendieck.map u).obj ⟨W, ULift.up (Discrete.mk k)⟩) ha) ≫
      vertHom (Z := Z) φ₂ ≫
      (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop b₂) =
    vertHom (Z := Z) φ₁ ≫
      (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop b₁) := by
  subst ha
  subst hb
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hφ ⊢
  rw [hφ]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a vertical morphism along a `schemeStackLiftHom` arrow equals the vertical
morphism of the `twoFiberProduct.mapIso` isomorphism. -/
private lemma map_liftHom_comp_vertHom {Z : StackInGroupoids.{u}} {U W' W : Scheme.{u}}
    (u : StackInGroupoids.Hom (schemeStack U) Z)
    (g : W' ⟶ W) (b₁ b₂ : W ⟶ U)
    (θ : (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₁)) ≅
      (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₂))) :
    (Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₁) ≫ vertHom (Z := Z) θ.hom =
      vertHom (Z := Z)
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u g.op
          ⟨ULift.up (Discrete.mk b₁), ULift.up (Discrete.mk b₂), θ⟩).hom ≫
        (Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂) := by
  let F := Z.toSchPseudofunctor
  let y₁ := (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₁))
  let y₂ := (u.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk b₂))
  let y'₁ := (u.app ⟨op W'⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ b₁)))
  let y'₂ := (u.app ⟨op W'⟩).toFunctor.obj (ULift.up (Discrete.mk (g ≫ b₂)))
  have hcomp_id := Pseudofunctor.CoGrothendieck.Hom.congr
    (Category.comp_id (show (⟨W', (F.map g.op.toLoc).toFunctor.obj y₂⟩ : F.CoGrothendieck) ⟶
      ⟨W, y₂⟩ from ⟨g, 𝟙 _⟩))
  have hR_unit : (F.map g.op.toLoc).toFunctor.map ((F.mapId ⟨op W⟩).inv.toNatTrans.app y₂) ≫
      (F.mapComp (𝟙 W).op.toLoc g.op.toLoc).inv.toNatTrans.app y₂ = eqToHom (by simp) := by
    simpa [Category.assoc] using hcomp_id
  have hid_comp := Pseudofunctor.CoGrothendieck.Hom.congr
    (Category.id_comp ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂)))
  have hL_unit : (F.mapId ⟨op W'⟩).inv.toNatTrans.app y'₂ ≫
      (F.map (𝟙 W').op.toLoc).toFunctor.map
        (((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂)).fiber) ≫
      (F.mapComp g.op.toLoc (𝟙 W').op.toLoc).inv.toNatTrans.app y₂ =
      ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂)).fiber ≫
        eqToHom (by rfl) := by
    dsimp only [F, y'₂, y₂]
    exact hid_comp
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    ((Category.comp_id g).trans (Category.id_comp g).symm) ?_
  have hbase_f₁ : ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₁)).fiber =
      (u.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk b₁)) :=
    (congrArg (· ≫ (u.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk b₁)))
      (CategoryTheory.Functor.map_id (u.app ⟨op W'⟩).toFunctor _)).trans (Category.id_comp _)
  have hbase_f₂ : ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂)).fiber =
      (u.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk b₂)) :=
    (congrArg (· ≫ (u.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk b₂)))
      (CategoryTheory.Functor.map_id (u.app ⟨op W'⟩).toFunctor _)).trans (Category.id_comp _)
  change ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₁)).fiber ≫
      (F.map g.op.toLoc).toFunctor.map (θ.hom ≫ (F.mapId ⟨op W⟩).inv.toNatTrans.app y₂) ≫
      (F.mapComp (𝟙 W).op.toLoc g.op.toLoc).inv.toNatTrans.app y₂ =
    (((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u g.op
          ⟨ULift.up (Discrete.mk b₁), ULift.up (Discrete.mk b₂), θ⟩).hom ≫
      (F.mapId ⟨op W'⟩).inv.toNatTrans.app y'₂) ≫
      (F.map (𝟙 W').op.toLoc).toFunctor.map
        (((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom g b₂)).fiber) ≫
      (F.mapComp g.op.toLoc (𝟙 W').op.toLoc).inv.toNatTrans.app y₂) ≫ eqToHom (by simp)
  rw [CategoryTheory.Functor.map_comp,
    Category.assoc ((F.map g.op.toLoc).toFunctor.map θ.hom), hR_unit, hbase_f₁]
  rw [Category.assoc _ ((F.mapId ⟨op W'⟩).inv.toNatTrans.app y'₂), hL_unit, hbase_f₂]
  simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, Category.assoc, eqToHom_refl, Category.comp_id]
  have hcancel : (u.naturality g.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk b₂)) ≫
      (u.naturality g.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk b₂)) = 𝟙 _ := by
    have := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk b₂)))
      (u.naturality g.op.toLoc).inv_hom_id
    simp
  rw [hcancel]
  rfl

/-- A representable smooth and surjective morphism from a scheme to a stack provides an fppf
covering test object in the total category of the stack. -/
theorem fppf_cover_of_representable_smooth_surjective {Z : StackInGroupoids.{u}}
    {U : Scheme.{u}} (u : StackInGroupoids.Hom (schemeStack U) Z)
    (hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) u)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) u) :
    let uObj : Z.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map u).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
    ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : Z.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (_ : w ⟶ uObj),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base := by
  intro uObj y
  let t : StackInGroupoids.Hom (schemeStack y.base) Z :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} Z.toSchPseudofunctor y.base y.fiber
  obtain ⟨R₁, π₁, hq₁_smooth⟩ := hsmooth.2.2 y.base t
  obtain ⟨R₂, π₂, hq₂_surj⟩ := hsurj.2.2 y.base t
  let q₁ : π₁.U ⟶ y.base := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let r₁ : π₁.U ⟶ U := yoneda.preimage (π₁.a ≫ R₁.toSource)
  let q₂ : π₂.U ⟶ y.base := yoneda.preimage (π₂.a ≫ R₂.toBase)
  let r₂ : π₂.U ⟶ U := yoneda.preimage (π₂.a ≫ R₂.toSource)
  have : Smooth q₁ := hq₁_smooth
  have : Flat q₁ := inferInstance
  have : LocallyOfFinitePresentation q₁ := inferInstance
  have : Surjective q₂ := hq₂_surj
  -- Show `q₁` is surjective by lifting `π₂.U` to `R₁` and then to `π₁.U`.
  let x₂ : R₂.space.obj (op π₂.U) := π₂.a.app (op π₂.U) (𝟙 π₂.U)
  have hr₂_eq : ULift.up (Discrete.mk r₂) = (R₂.objOf x₂).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₂.U)).injective
    change r₂ = R₂.toSource.app (op π₂.U) x₂
    exact yoneda_preimage_eq_app_id (π₂.a ≫ R₂.toSource)
  have hq₂_eq : ULift.up (Discrete.mk q₂) = (R₂.objOf x₂).snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj y.base) (op π₂.U)).injective
    change q₂ = R₂.toBase.app (op π₂.U) x₂
    exact yoneda_preimage_eq_app_id (π₂.a ≫ R₂.toBase)
  let θ₂ : (u.app ⟨op π₂.U⟩).toFunctor.obj (ULift.up (Discrete.mk r₂)) ≅
      (t.app ⟨op π₂.U⟩).toFunctor.obj (ULift.up (Discrete.mk q₂)) :=
    (u.app ⟨op π₂.U⟩).toFunctor.mapIso (eqToIso hr₂_eq) ≪≫
      (R₂.objOf x₂).iso ≪≫
      (t.app ⟨op π₂.U⟩).toFunctor.mapIso (eqToIso hq₂_eq.symm)
  obtain ⟨s, -, hsBase⟩ := R₁.exists_map_of_iso r₂ q₂ θ₂
  obtain ⟨W, w₀, v₀, -, hw₀_surj, hv₀⟩ := π₁.exists_etale_surjective_lift s
  have hcomp_eq : v₀ ≫ q₁ = w₀ ≫ q₂ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv₀,
      Category.assoc, hsBase]
  have hq₁_surj : Surjective q₁ := by
    refine ⟨fun pt => ?_⟩
    obtain ⟨z₂, hz₂⟩ := hq₂_surj.surj pt
    obtain ⟨z, hz⟩ := hw₀_surj.surj z₂
    refine ⟨v₀ z, ?_⟩
    have h1 : q₁ (v₀ z) = q₂ (w₀ z) := congrArg (fun f : W ⟶ y.base => f z) hcomp_eq
    rw [hz, hz₂] at h1
    exact h1
  -- Build `w`, `p : w ⟶ y`, and `a : w ⟶ uObj`.
  let x₁ : R₁.space.obj (op π₁.U) := π₁.a.app (op π₁.U) (𝟙 π₁.U)
  have hr₁_eq : ULift.up (Discrete.mk r₁) = (R₁.objOf x₁).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₁.U)).injective
    change r₁ = R₁.toSource.app (op π₁.U) x₁
    exact yoneda_preimage_eq_app_id (π₁.a ≫ R₁.toSource)
  have hq₁_eq : ULift.up (Discrete.mk q₁) = (R₁.objOf x₁).snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj y.base) (op π₁.U)).injective
    change q₁ = R₁.toBase.app (op π₁.U) x₁
    exact yoneda_preimage_eq_app_id (π₁.a ≫ R₁.toBase)
  let θ₁ : (u.app ⟨op π₁.U⟩).toFunctor.obj (ULift.up (Discrete.mk r₁)) ≅
      (Z.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.obj y.fiber :=
    (u.app ⟨op π₁.U⟩).toFunctor.mapIso (eqToIso hr₁_eq) ≪≫
      (R₁.objOf x₁).iso ≪≫
      (t.app ⟨op π₁.U⟩).toFunctor.mapIso (eqToIso hq₁_eq.symm)
  let w : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨π₁.U, (Z.toSchPseudofunctor.map q₁.op.toLoc).toFunctor.obj y.fiber⟩
  let p : w ⟶ y := ⟨q₁, 𝟙 _⟩
  let a : w ⟶ uObj :=
    vertHom (Z := Z) θ₁.inv ≫
      (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop r₁)
  exact ⟨w, p, a, inferInstance, inferInstance, hq₁_surj⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a section `sU` of a big-fppf sheaf of modules `M` over a scheme test object `u : h_U ⟶ Z`
agrees along the two canonical projections from an étale presentation `π` of `h_U ×_Z h_U`, then
its pullbacks along any two parallel arrows `a₁, a₂ : w ⟶ uObj` in `Z.CoGrothendieck` agree. -/
theorem section_overlap_compat_of_spaceRep_eq {Z : StackInGroupoids.{u}}
    {U : Scheme.{u}} (u : StackInGroupoids.Hom (schemeStack U) Z)
    (R : SpaceRep u u) (π : EtalePresentation R.space)
    (M : _root_.SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)))
    (sU : M.val.obj (op ((Pseudofunctor.CoGrothendieck.map u).obj
      ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩)))
    (hov :
      let uObj := (Pseudofunctor.CoGrothendieck.map u).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
      let x₀ : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
      let pr₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
      let pr₂ : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
      let hr₁ : ULift.up (Discrete.mk pr₁) = (R.objOf x₀).fst := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π.U)).injective
        change pr₁ = R.toSource.app (op π.U) x₀
        have h : (yoneda.map (yoneda.preimage (π.a ≫ R.toSource))).app (op π.U) (𝟙 π.U) =
            yoneda.preimage (π.a ≫ R.toSource) := by
          change 𝟙 π.U ≫ _ = _
          exact Category.id_comp _
        rw [yoneda.map_preimage] at h
        exact h.symm
      let hr₂ : ULift.up (Discrete.mk pr₂) = (R.objOf x₀).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π.U)).injective
        change pr₂ = R.toBase.app (op π.U) x₀
        have h : (yoneda.map (yoneda.preimage (π.a ≫ R.toBase))).app (op π.U) (𝟙 π.U) =
            yoneda.preimage (π.a ≫ R.toBase) := by
          change 𝟙 π.U ≫ _ = _
          exact Category.id_comp _
        rw [yoneda.map_preimage] at h
        exact h.symm
      let θ₀ : (u.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₁)) ≅
          (u.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₂)) :=
        (u.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hr₁) ≪≫
          (R.objOf x₀).iso ≪≫
          (u.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hr₂.symm)
      let p₁ : (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ ⟶ uObj :=
        (Pseudofunctor.CoGrothendieck.map u).map
          (⟨pr₁, eqToHom (by
            change ULift.up (Discrete.mk pr₁) = ULift.up (Discrete.mk (pr₁ ≫ 𝟙 U))
            rw [Category.comp_id])⟩ :
            (⟨π.U, ULift.up (Discrete.mk pr₁)⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
              ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩)
      let p₂ : (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ ⟶ uObj :=
        (⟨𝟙 π.U, θ₀.hom ≫ (Z.toSchPseudofunctor.mapId ⟨op π.U⟩).inv.toNatTrans.app _⟩ :
          (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ ⟶
            (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₂)⟩) ≫
          (Pseudofunctor.CoGrothendieck.map u).map
            (⟨pr₂, eqToHom (by
              change ULift.up (Discrete.mk pr₂) = ULift.up (Discrete.mk (pr₂ ≫ 𝟙 U))
              rw [Category.comp_id])⟩ :
              (⟨π.U, ULift.up (Discrete.mk pr₂)⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
                ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩)
      M.val.presheaf.map p₁.op sU = M.val.presheaf.map p₂.op sU) :
    let uObj := (Pseudofunctor.CoGrothendieck.map u).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
    ∀ (w : Z.toSchPseudofunctor.CoGrothendieck) (a₁ a₂ : w ⟶ uObj),
      M.val.map a₁.op sU = M.val.map a₂.op sU := by
  intro uObj w a₁ a₂
  let x₀ : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  let pr₁ : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  let pr₂ : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toBase)
  have hr₁ : ULift.up (Discrete.mk pr₁) = (R.objOf x₀).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π.U)).injective
    change pr₁ = R.toSource.app (op π.U) x₀
    exact yoneda_preimage_eq_app_id (π.a ≫ R.toSource)
  have hr₂ : ULift.up (Discrete.mk pr₂) = (R.objOf x₀).snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π.U)).injective
    change pr₂ = R.toBase.app (op π.U) x₀
    exact yoneda_preimage_eq_app_id (π.a ≫ R.toBase)
  let θ₀ : (u.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₁)) ≅
      (u.app ⟨op π.U⟩).toFunctor.obj (ULift.up (Discrete.mk pr₂)) :=
    (u.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hr₁) ≪≫
      (R.objOf x₀).iso ≪≫
      (u.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hr₂.symm)
  let p₁ : (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ ⟶ uObj :=
    (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop pr₁)
  let p₂ : (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ ⟶ uObj :=
    vertHom (Z := Z) θ₀.hom ≫
      (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop pr₂)
  -- Express `a₁` and `a₂` via vertical isomorphisms from `w` to `Mu.obj ⟨w.base, bᵢ⟩`.
  let b₁ : w.base ⟶ U := a₁.base
  let b₂ : w.base ⟶ U := a₂.base
  let uArrow₁ := (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop b₁)
  let uArrow₂ := (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop b₂)
  obtain ⟨γ₁, hγ₁base, hγ₁comp⟩ :=
    StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid a₁ uArrow₁ (𝟙 w.base)
      (Category.id_comp b₁)
  obtain ⟨γ₂, hγ₂base, hγ₂comp⟩ :=
    StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid a₂ uArrow₂ (𝟙 w.base)
      (Category.id_comp b₂)
  have hgrp : IsGroupoid (Z.toSchPseudofunctor.obj ⟨op w.base⟩) := Z.isGroupoid w.base
  let α₁_hom : w.fiber ⟶ (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₁)) :=
    γ₁.fiber ≫
      eqToHom (congrArg (fun k : w.base ⟶ w.base =>
        (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj _) hγ₁base) ≫
      (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app _
  let α₂_hom : w.fiber ⟶ (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₂)) :=
    γ₂.fiber ≫
      eqToHom (congrArg (fun k : w.base ⟶ w.base =>
        (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj _) hγ₂base) ≫
      (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app _
  have : IsIso α₁_hom := hgrp.all_isIso α₁_hom
  have : IsIso α₂_hom := hgrp.all_isIso α₂_hom
  let α₁ := asIso α₁_hom
  let α₂ := asIso α₂_hom
  have hγ₁_eq : γ₁ = vertHom (Z := Z) α₁.hom := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hγ₁base ?_
    let obj₁ := (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₁))
    have hinv : (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₁ ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).inv.toNatTrans.app obj₁ = 𝟙 _ := by
      have := congrArg (fun m => m.toNatTrans.app obj₁)
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom_inv_id
      simp
    change γ₁.fiber =
      ((γ₁.fiber ≫ eqToHom (congrArg (fun k : w.base ⟶ w.base =>
          (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj obj₁) hγ₁base) ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₁) ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).inv.toNatTrans.app obj₁) ≫
      eqToHom (congrArg (fun k : w.base ⟶ w.base =>
        (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj obj₁) hγ₁base.symm)
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc
      ((Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₁), hinv, Category.id_comp,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hγ₂_eq : γ₂ = vertHom (Z := Z) α₂.hom := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hγ₂base ?_
    let obj₂ := (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₂))
    have hinv : (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₂ ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).inv.toNatTrans.app obj₂ = 𝟙 _ := by
      have := congrArg (fun m => m.toNatTrans.app obj₂)
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom_inv_id
      simp
    change γ₂.fiber =
      ((γ₂.fiber ≫ eqToHom (congrArg (fun k : w.base ⟶ w.base =>
          (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj obj₂) hγ₂base) ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₂) ≫
        (Z.toSchPseudofunctor.mapId ⟨op w.base⟩).inv.toNatTrans.app obj₂) ≫
      eqToHom (congrArg (fun k : w.base ⟶ w.base =>
        (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj obj₂) hγ₂base.symm)
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc
      ((Z.toSchPseudofunctor.mapId ⟨op w.base⟩).hom.toNatTrans.app obj₂), hinv, Category.id_comp,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  let θ : (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₁)) ≅
      (u.app ⟨op w.base⟩).toFunctor.obj (ULift.up (Discrete.mk b₂)) :=
    α₁.symm ≪≫ α₂
  -- Lift `(b₁, b₂, θ)` to `R.space` and then to `π.U` after an étale surjective base change.
  let c : CategoricalPullback (u.app ⟨op w.base⟩).toFunctor (u.app ⟨op w.base⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk b₁), ULift.up (Discrete.mk b₂), θ⟩
  let s : yoneda.obj w.base ⟶ R.space := yonedaEquiv.symm (R.pointOf c)
  obtain ⟨e_c⟩ := R.objOf_pointOf_iso c
  have hs_app : s.app (op w.base) (𝟙 w.base) = R.pointOf c := by
    change yonedaEquiv s = R.pointOf c
    exact Equiv.apply_symm_apply _ _
  have hs₁ : s ≫ R.toSource = yoneda.map b₁ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, SpaceRep.toSource_app,
      ← SpaceRep.objOf_eq]
    exact hom_eq (yoneda.obj U) e_c.hom.fst
  have hs₂ : s ≫ R.toBase = yoneda.map b₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map, SpaceRep.toBase_app]
    exact hom_eq (yoneda.obj U) e_c.hom.snd
  obtain ⟨W, q₀, v₀, hq₀_et, hq₀_surj, hv₀⟩ := π.exists_etale_surjective_lift s
  have hpr₁ : v₀ ≫ pr₁ = q₀ ≫ b₁ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv₀,
      Category.assoc, hs₁]
  have hpr₂ : v₀ ≫ pr₂ = q₀ ≫ b₂ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv₀,
      Category.assoc, hs₂]
  -- Compare `twoFiberProduct.map u u v₀.op c₀` and `twoFiberProduct.map u u q₀.op c`.
  have hx_eq : R.space.map v₀.op x₀ = R.space.map q₀.op (R.pointOf c) := by
    have h1 := congrArg (fun η : yoneda.obj W ⟶ R.space => η.app (op W) (𝟙 W)) hv₀
    have hL : (yoneda.map v₀ ≫ π.a).app (op W) (𝟙 W) = R.space.map v₀.op x₀ := by
      have hnat := ConcreteCategory.congr_hom (π.a.naturality v₀.op) (𝟙 π.U)
      simpa [x₀, Category.id_comp] using hnat
    have hR : (yoneda.map q₀ ≫ s).app (op W) (𝟙 W) = R.space.map q₀.op (R.pointOf c) := by
      have hnat := ConcreteCategory.congr_hom (s.naturality q₀.op) (𝟙 w.base)
      simpa [hs_app, Category.id_comp] using hnat
    exact hL.symm.trans (h1.trans hR)
  let c₀ : CategoricalPullback (u.app ⟨op π.U⟩).toFunctor (u.app ⟨op π.U⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk pr₁), ULift.up (Discrete.mk pr₂), θ₀⟩
  have ec₀ : c₀ ≅ R.objOf x₀ :=
    { hom :=
        { fst := eqToHom hr₁
          snd := eqToHom hr₂
          w := by
            dsimp only [c₀, θ₀, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
            rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
              eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] }
      inv :=
        { fst := eqToHom hr₁.symm
          snd := eqToHom hr₂.symm
          w := by
            dsimp only [c₀, θ₀, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.id_comp] }
      hom_inv_id := by ext <;> exact schemeStack_hom_eq _ _
      inv_hom_id := by ext <;> exact schemeStack_hom_eq _ _ }
  let e_pull :
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u u v₀.op).obj c₀ ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u u q₀.op).obj c :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u u v₀.op).mapIso ec₀ ≪≫
      ((R.naturality v₀.op).symm.app (ULift.up (Discrete.mk x₀))) ≪≫
      (R.equiv (op W)).mapIso (eqToIso (congrArg (fun t => ULift.up (Discrete.mk t)) hx_eq)) ≪≫
      ((R.naturality q₀.op).app (ULift.up (Discrete.mk (R.pointOf c)))) ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} u u q₀.op).mapIso e_c
  have hθ_pull :
      (u.app ⟨op W⟩).toFunctor.map
          (eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) hpr₁)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u q₀.op c).hom =
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u v₀.op c₀).hom ≫
        (u.app ⟨op W⟩).toFunctor.map
          (eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) hpr₂)) := by
    have hw := e_pull.hom.w
    have hfst : e_pull.hom.fst =
        eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) hpr₁) :=
      schemeStack_hom_eq _ _
    have hsnd : e_pull.hom.snd =
        eqToHom (congrArg (fun k : W ⟶ U => ULift.up (Discrete.mk k)) hpr₂) :=
      schemeStack_hom_eq _ _
    rw [hfst, hsnd] at hw
    exact hw
  -- Construct `z`, the étale surjective cover `q : z ⟶ w`, and `v : z ⟶ w_ov`.
  let z : Z.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map u).obj ⟨W, ULift.up (Discrete.mk (q₀ ≫ b₁))⟩
  let q : z ⟶ w :=
    (Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom q₀ b₁) ≫
      vertHom (Z := Z) α₁.inv
  have hq_base : q.base = q₀ := by
    change q₀ ≫ 𝟙 w.base = q₀
    exact Category.comp_id q₀
  have hq_et : Etale q.base := by rw [hq_base]; exact hq₀_et
  have hq_surj : Surjective q.base := by rw [hq_base]; exact hq₀_surj
  let eq1 : z = (Pseudofunctor.CoGrothendieck.map u).obj ⟨W, ULift.up (Discrete.mk (v₀ ≫ pr₁))⟩ :=
    congrArg (fun k : W ⟶ U =>
      (Pseudofunctor.CoGrothendieck.map u).obj ⟨W, ULift.up (Discrete.mk k)⟩) hpr₁.symm
  let v : z ⟶ (Pseudofunctor.CoGrothendieck.map u).obj ⟨π.U, ULift.up (Discrete.mk pr₁)⟩ :=
    eqToHom eq1 ≫ (Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom v₀ pr₁)
  have hvp₁ : v ≫ p₁ = q ≫ a₁ := by
    have hL : v ≫ p₁ = (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop (q₀ ≫ b₁)) := by
      dsimp only [v, p₁]
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, schemeStackLiftHom_comp_toTop]
      exact eqToHom_comp_map_schemeStackToTop u hpr₁.symm
    have hR : q ≫ a₁ = (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop (q₀ ≫ b₁)) := by
      rw [← hγ₁comp, hγ₁_eq]
      dsimp only [q, uArrow₁]
      rw [Category.assoc, ← Category.assoc (vertHom α₁.inv), ← vertHom_comp, Iso.inv_hom_id,
        vertHom_id, Category.id_comp, ← CategoryTheory.Functor.map_comp,
        schemeStackLiftHom_comp_toTop]
    exact hL.trans hR.symm
  have hvp₂ : v ≫ p₂ = q ≫ a₂ := by
    have hR : q ≫ a₂ =
        vertHom (Z := Z) (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u q₀.op c).hom ≫
          (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop (q₀ ≫ b₂)) := by
      rw [← hγ₂comp, hγ₂_eq]
      dsimp only [q, uArrow₂]
      rw [Category.assoc, ← Category.assoc (vertHom α₁.inv), ← vertHom_comp,
        ← Category.assoc ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom q₀ b₁))]
      change ((Pseudofunctor.CoGrothendieck.map u).map (schemeStackLiftHom q₀ b₁) ≫
          vertHom (Z := Z) θ.hom) ≫
          (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop b₂) = _
      rw [map_liftHom_comp_vertHom u q₀ b₁ b₂ θ, Category.assoc, ← CategoryTheory.Functor.map_comp,
        schemeStackLiftHom_comp_toTop]
    have hL : v ≫ p₂ =
        eqToHom eq1 ≫
          vertHom (Z := Z) (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} u u v₀.op c₀).hom ≫
          (Pseudofunctor.CoGrothendieck.map u).map (schemeStackToTop (v₀ ≫ pr₂)) := by
      dsimp only [v, p₂]
      rw [Category.assoc]
      refine congrArg (eqToHom eq1 ≫ ·) ?_
      rw [← Category.assoc, map_liftHom_comp_vertHom u v₀ pr₁ pr₂ θ₀, Category.assoc,
        ← CategoryTheory.Functor.map_comp, schemeStackLiftHom_comp_toTop]
    rw [hL, hR]
    exact eqToHom_comp_vertHom_comp_toTop u hpr₁.symm hpr₂.symm _ _ hθ_pull
  -- Finish by sheaf separation along the étale surjective cover `q : z ⟶ w`.
  let J := (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let F : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    M.val.presheaf ⋙ forget AddCommGrpCat
  have hFcomp : ∀ {x y t : Z.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ t)
      (s : M.val.obj (op t)),
      M.val.map f.op (M.val.map g.op s) = M.val.map (f ≫ g).op s := fun f g s =>
    (ConcreteCategory.congr_hom (F.map_comp g.op f.op) s).symm
  have hSw : Sieve.generate (Presieve.singleton q) ∈ J w :=
    sieve_generate_singleton_mem_bigFlat_etale q
  have hF : Presieve.IsSheafFor F (Sieve.generate (Presieve.singleton q)).arrows := by
    have hcomp : Presheaf.IsSheaf J F :=
      Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf (forget AddCommGrpCat) M.isSheaf
    exact (isSheaf_iff_isSheaf_of_type J F).mp hcomp _ hSw
  refine hF.isSeparatedFor (fun _ g _ => F.map g.op (M.val.map a₁.op sU)) _ _
    (fun _ _ _ => rfl) ?_
  intro x g hg
  rcases hg with ⟨_, h, b, hb, rfl⟩
  cases hb
  dsimp only
  change M.val.map (h ≫ q).op (M.val.map a₂.op sU) = M.val.map (h ≫ q).op (M.val.map a₁.op sU)
  have h1 : (h ≫ q) ≫ a₁ = (h ≫ v) ≫ p₁ := by
    rw [Category.assoc h q a₁, ← hvp₁, ← Category.assoc]
  have h2 : (h ≫ q) ≫ a₂ = (h ≫ v) ≫ p₂ := by
    rw [Category.assoc h q a₂, ← hvp₂, ← Category.assoc]
  rw [hFcomp (h ≫ q) a₂ sU, hFcomp (h ≫ q) a₁ sU, h1, h2, ← hFcomp (h ≫ v) p₁ sU,
    ← hFcomp (h ≫ v) p₂ sU]
  exact congrArg (M.val.map (h ≫ v).op) hov.symm

end HodgeAtoms.Stack
