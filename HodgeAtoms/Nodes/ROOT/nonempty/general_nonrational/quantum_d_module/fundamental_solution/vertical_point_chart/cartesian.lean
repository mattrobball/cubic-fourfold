module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cells
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# Cartesian squares at test points
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- If every arrow from the image of an object of `U` to the test point `z` factors in exactly one
way through the image of `v`, the square of test points at `v` and `z` is 2-Cartesian. -/
theorem isTwoCartesian_of_unique_arrow {X U : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U X) {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (c : (Pseudofunctor.CoGrothendieck.map π).obj v ⟶ z)
    (h : ∀ (w : U.toSchPseudofunctor.CoGrothendieck)
      (d : (Pseudofunctor.CoGrothendieck.map π).obj w ⟶ z),
      ∃! a : w ⟶ v, (Pseudofunctor.CoGrothendieck.map π).map a ≫ c = d)
    (p : v.base ⟶ z.base) (hp : c.base = p) :
    IsTwoCartesian (projectiveBundlePoint v) (schemeStackMap p) π (projectiveBundlePoint z) := by
  subst hp
  set cell : @CategoryTheory.Iso ((schemeStack v.base).toSchPseudofunctor ⟶
        X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((projectiveBundlePoint v).vcomp π)
      ((schemeStackMap c.base).vcomp (projectiveBundlePoint z)) :=
    pointMapCell π v ≪≫ projectiveBundlePointIso c with hcelldef
  have hptleft : ∀ (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ v.base),
      pt (yoneda.obj z.base)
          (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)) = u ≫ c.base :=
    fun T u => rfl
  have hleftobj : ∀ (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ v.base),
      ((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm u) =
        (Pseudofunctor.ofPresheaf.objEquiv T).symm (u ≫ c.base) :=
    fun T u => rfl
  have hbottommap : ∀ (T : Scheme.{0}ᵒᵖ)
      {k₁ k₂ : (schemeStack z.base).toSchPseudofunctor.obj ⟨T⟩} (b : k₁ ⟶ k₂) (hk : k₁ = k₂),
      ((projectiveBundlePoint z).app ⟨T⟩).toFunctor.map b =
        eqToHom (congrArg ((projectiveBundlePoint z).app ⟨T⟩).toFunctor.obj hk) :=
    fun T {k₁ k₂} b hk =>
      Pseudofunctor.yonedaPullbackApp_toFunctor_map X.toSchPseudofunctor z.base z.fiber ⟨T⟩ b
  have hcell : ∀ (T : Scheme.{0}ᵒᵖ) (u : T.unop ⟶ v.base),
      cellAt cell.hom ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv T).symm u) =
        (π.naturality
          (pt (yoneda.obj v.base) (T := T.unop)
            ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)).op.toLoc).hom.toNatTrans.app
            v.fiber ≫
          ((X.toSchPseudofunctor.map
              (pt (yoneda.obj v.base) (T := T.unop)
                ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)).op.toLoc).toFunctor.map
              c.fiber ≫
            (X.toSchPseudofunctor.mapComp c.base.op.toLoc
              (pt (yoneda.obj v.base) (T := T.unop)
                ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)).op.toLoc).inv.toNatTrans.app
              z.fiber) := by
    intro T u
    have h1 := pointMapCell_app π v T ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)
    have h2 : ((projectiveBundlePointIso c).hom.as.app ⟨T⟩).toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm u) =
        (X.toSchPseudofunctor.map
            (pt (yoneda.obj v.base) (T := T.unop)
              ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)).op.toLoc).toFunctor.map
            c.fiber ≫
          (X.toSchPseudofunctor.mapComp c.base.op.toLoc
            (pt (yoneda.obj v.base) (T := T.unop)
              ((Pseudofunctor.ofPresheaf.objEquiv T).symm u)).op.toLoc).inv.toNatTrans.app
            z.fiber :=
      eq_of_heq (projectiveBundlePointIso_component c T _)
    rw [hcelldef]
    show (((pointMapCell π v ≪≫ projectiveBundlePointIso c).hom).as.app ⟨T⟩).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv T).symm u) = _
    rw [Iso.trans_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    erw [h1, h2]
  refine isTwoCartesian_of_withCell (cell := cell) ?_
  rw [isTwoCartesianWithCell_iff_points]
  refine ⟨?_, ?_, ?_⟩
  · -- faithful: the apex fibre is discrete
    intro V x y f g _ _
    obtain ⟨T⟩ := V
    obtain ⟨s, rfl⟩ : ∃ s : T.unop ⟶ v.base,
        (Pseudofunctor.ofPresheaf.objEquiv T).symm s = x :=
      ⟨pt (yoneda.obj v.base) x, Equiv.symm_apply_apply _ _⟩
    obtain ⟨s', rfl⟩ : ∃ s' : T.unop ⟶ v.base,
        (Pseudofunctor.ofPresheaf.objEquiv T).symm s' = y :=
      ⟨pt (yoneda.obj v.base) y, Equiv.symm_apply_apply _ _⟩
    have hs : s = s' := hom_eq (yoneda.obj v.base) f
    subst hs
    exact Subsingleton.elim
      (α := ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj v.base) T).symm s ⟶
        (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj v.base) T).symm s)) f g
  · -- full
    intro V x y a b hcompat
    obtain ⟨T⟩ := V
    obtain ⟨s, rfl⟩ : ∃ s : T.unop ⟶ v.base,
        (Pseudofunctor.ofPresheaf.objEquiv T).symm s = x :=
      ⟨pt (yoneda.obj v.base) x, Equiv.symm_apply_apply _ _⟩
    obtain ⟨s', rfl⟩ : ∃ s' : T.unop ⟶ v.base,
        (Pseudofunctor.ofPresheaf.objEquiv T).symm s' = y :=
      ⟨pt (yoneda.obj v.base) y, Equiv.symm_apply_apply _ _⟩
    have hb : s ≫ c.base = s' ≫ c.base := by
      have h1 : pt (yoneda.obj z.base)
            (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv T).symm s)) =
          pt (yoneda.obj z.base)
            (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv T).symm s')) :=
        hom_eq (yoneda.obj z.base) b
      rwa [hptleft T s, hptleft T s'] at h1
    have hkleft : ((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm s) =
        ((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm s') := by
      rw [hleftobj T s, hleftobj T s']
      exact congrArg _ hb
    rw [hcell T s, hcell T s', hbottommap T b hkleft] at hcompat
    set ws : U.toSchPseudofunctor.CoGrothendieck :=
      ⟨T.unop, ((projectiveBundlePoint v).app ⟨T⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv T).symm s)⟩ with hws
    have hα₂c : (Pseudofunctor.CoGrothendieck.map π).map (⟨s', a⟩ : ws ⟶ v) ≫ c =
        (Pseudofunctor.CoGrothendieck.map π).map (⟨s, 𝟙 _⟩ : ws ⟶ v) ≫ c := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb.symm ?_
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.CoGrothendieck.map_map_fiber, CategoryTheory.Functor.map_id,
          Category.id_comp]
      simp only [Category.assoc]
      simp only [Category.assoc] at hcompat
      exact hcompat
    have hα : (⟨s', a⟩ : ws ⟶ v) = ⟨s, 𝟙 _⟩ :=
      (h ws ((Pseudofunctor.CoGrothendieck.map π).map (⟨s, 𝟙 _⟩ : ws ⟶ v) ≫ c)).unique
        hα₂c rfl
    obtain ⟨hbase, hfiber⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hα
    have hs' : s = s' := hbase.symm
    subst hs'
    dsimp only at hfiber
    simp only [Category.id_comp] at hfiber
    have ha : a = 𝟙 _ := hfiber
    have hb1 : b = 𝟙 _ :=
      Subsingleton.elim
        (α := ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj z.base) T).symm (s ≫ c.base) ⟶
          (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj z.base) T).symm (s ≫ c.base))) b (𝟙 _)
    refine ⟨𝟙 _, ?_, ?_⟩
    · rw [CategoryTheory.Functor.map_id]
      exact ha.symm
    · rw [CategoryTheory.Functor.map_id]
      exact hb1.symm
  · -- surjective on points
    intro V ξ bObj θ
    obtain ⟨T⟩ := V
    obtain ⟨t, rfl⟩ : ∃ t : T.unop ⟶ z.base,
        (Pseudofunctor.ofPresheaf.objEquiv T).symm t = bObj :=
      ⟨pt (yoneda.obj z.base) bObj, Equiv.symm_apply_apply _ _⟩
    obtain ⟨α, hα⟩ :=
      (h ⟨T.unop, ξ⟩ (⟨t, θ⟩ :
        (Pseudofunctor.CoGrothendieck.map π).obj
          (⟨T.unop, ξ⟩ : U.toSchPseudofunctor.CoGrothendieck) ⟶ z)).exists
    obtain ⟨hbase, hfiber⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hα
    change α.base ≫ c.base = t at hbase
    subst hbase
    have hfiber' : (π.app ⟨T⟩).toFunctor.map α.fiber ≫
        cellAt cell.hom ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base) = θ := by
      have h2 := hfiber
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.CoGrothendieck.map_map_fiber,
        eqToHom_refl, Category.comp_id, Category.assoc] at h2
      rw [hcell T α.base]
      exact h2
    refine ⟨(Pseudofunctor.ofPresheaf.objEquiv T).symm α.base, inv α.fiber, 𝟙 _, ?_⟩
    have hmain : (π.app ⟨T⟩).toFunctor.map (inv α.fiber) ≫ θ =
        cellAt cell.hom ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base) := by
      rw [← hfiber', ← Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hbid : ((projectiveBundlePoint z).app ⟨T⟩).toFunctor.map
          (𝟙 (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base))) =
        𝟙 (((projectiveBundlePoint z).app ⟨T⟩).toFunctor.obj
          (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base))) :=
      CategoryTheory.Functor.map_id _ _
    calc (π.app ⟨T⟩).toFunctor.map (inv α.fiber) ≫ θ
        = cellAt cell.hom ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base) := hmain
      _ = cellAt cell.hom ⟨T⟩ ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base) ≫
            ((projectiveBundlePoint z).app ⟨T⟩).toFunctor.map
              (𝟙 (((schemeStackMap c.base).app ⟨T⟩).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv T).symm α.base))) := by
          rw [hbid]
          exact (Category.comp_id _).symm

end HodgeAtoms.Stack
