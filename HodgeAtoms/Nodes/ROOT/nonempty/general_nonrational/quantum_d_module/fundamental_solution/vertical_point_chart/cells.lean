module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Discrete.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

section
universe v w
variable {C : Type w} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, max v u}}

/-- The naturality comparisons of a strong transformation are compatible with composition. -/
theorem strongTrans_naturality_mapComp' (σ : F ⟶ G)
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg)
    (x : F.obj a) :
    (σ.naturality fg).hom.toNatTrans.app x ≫
        (G.mapComp' f g fg h).hom.toNatTrans.app ((σ.app a).toFunctor.obj x) =
      (σ.app c).toFunctor.map ((F.mapComp' f g fg h).hom.toNatTrans.app x) ≫
        (σ.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        (G.map g).toFunctor.map ((σ.naturality f).hom.toNatTrans.app x) := by
  subst h
  have hc : (G.mapComp f g).inv.toNatTrans.app ((σ.app a).toFunctor.obj x) ≫
      (G.mapComp f g).hom.toNatTrans.app ((σ.app a).toFunctor.obj x) = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]; rfl
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app]
  simp only [Category.assoc]
  erw [hc, Category.comp_id]

/-- A strong transformation carries the map classified by an object to the map classified by
its image. -/
def yonedaPullbackObjMap (σ : F ⟶ G) (T : C) (x : F.obj (.mk (op T))) :
    (show Pseudofunctor.ofPresheaf.{u} (yoneda.obj T) ⟶ G from
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.yonedaPullbackObj F T x) σ) ≅
      Pseudofunctor.yonedaPullbackObj G T ((σ.app (.mk (op T))).toFunctor.obj x) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun Y => Cat.Hom.isoMk (@IsDiscrete.natIso
      ((Pseudofunctor.ofPresheaf.{u} (yoneda.obj T)).obj Y) _ _ _ inferInstance _ _
      fun a : (Pseudofunctor.ofPresheaf.{u} (yoneda.obj T)).obj Y =>
        (Cat.Hom.toNatIso (σ.naturality
          (Pseudofunctor.ofPresheaf.objEquiv Y.as a).op.toLoc)).app x))
    (by
      intro Y Y' g
      ext a
      have h1 := vcomp_naturality_app_public (Pseudofunctor.yonedaPullbackObj F T x) σ g a
      have h2 := strongTrans_naturality_mapComp' σ
        (Pseudofunctor.ofPresheaf.objEquiv Y.as a).op.toLoc g _
        (Pseudofunctor.toLoc_op_ofPresheaf_objEquiv_comp T a g) x
      refine h2.trans ?_
      exact ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _)).symm)

/-- The value of the comparison at a point. -/
theorem yonedaPullbackObjMap_app (σ : F ⟶ G) (T : C) (x : F.obj (.mk (op T)))
    (Y : LocallyDiscrete Cᵒᵖ) (a : (Pseudofunctor.ofPresheaf.{u} (yoneda.obj T)).obj Y) :
    ((yonedaPullbackObjMap σ T x).hom.as.app Y).toNatTrans.app a =
      (σ.naturality (Pseudofunctor.ofPresheaf.objEquiv Y.as a).op.toLoc).hom.toNatTrans.app x := by
  rfl

end

variable {X U : StackInGroupoids.{u}}

/-- A map of stacks sends the map classified by a test point to the map classified by
the image of that point. -/
def pointMapCell (σ : StackInGroupoids.Hom X U) (z : X.toSchPseudofunctor.CoGrothendieck) :
    Cell(schemeStack z.base, U; (projectiveBundlePoint z).vcomp σ,
      projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map σ).obj z)) :=
  yonedaPullbackObjMap.{u + 1, u, u + 1} σ z.base z.fiber

/-- The value of the comparison at a point is the naturality comparison of the map of stacks. -/
theorem pointMapCell_app (σ : StackInGroupoids.Hom X U) (z : X.toSchPseudofunctor.CoGrothendieck)
    (T : Scheme.{u}ᵒᵖ) (k : (schemeStack z.base).toSchPseudofunctor.obj ⟨T⟩) :
    ((pointMapCell σ z).hom.as.app ⟨T⟩).toNatTrans.app k =
      (σ.naturality (pt (yoneda.obj z.base) (T := T.unop) k).op.toLoc).hom.toNatTrans.app
        z.fiber := by
  rfl

/-- The comparison for a map of stacks is natural for arrows of test points. -/
theorem pointMapCell_natural (σ : StackInGroupoids.Hom X U)
    {z w : X.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (projectiveBundlePointIso t) σ ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap t.base) (projectiveBundlePoint w) σ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap t.base)
          (pointMapCell σ w) =
      pointMapCell σ z ≪≫
        projectiveBundlePointIso ((Pseudofunctor.CoGrothendieck.map σ).map t) := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨T⟩
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext k
  have ha := eq_of_heq (projectiveBundlePointIso_component t T k)
  have hb := eq_of_heq (projectiveBundlePointIso_component
    ((Pseudofunctor.CoGrothendieck.map σ).map t) T k)
  let b := (pt (yoneda.obj z.base) (T := T.unop) k).op.toLoc
  have hn := (σ.naturality b).hom.toNatTrans.naturality t.fiber
  have hc := Pseudofunctor.StrongTrans.naturality_comp_hom_app σ t.base.op.toLoc b w.fiber
  have hi : (X.toSchPseudofunctor.mapComp t.base.op.toLoc b).inv.toNatTrans.app w.fiber ≫
      (X.toSchPseudofunctor.mapComp t.base.op.toLoc b).hom.toNatTrans.app w.fiber = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]; rfl
  have hl : (σ.app ⟨T⟩).toFunctor.map
        ((X.toSchPseudofunctor.map b).toFunctor.map t.fiber ≫
          (X.toSchPseudofunctor.mapComp t.base.op.toLoc b).inv.toNatTrans.app w.fiber) ≫
        (σ.naturality (t.base.op.toLoc ≫ b)).hom.toNatTrans.app w.fiber =
      (σ.naturality b).hom.toNatTrans.app z.fiber ≫
        (U.toSchPseudofunctor.map b).toFunctor.map
          ((σ.app ⟨op z.base⟩).toFunctor.map t.fiber ≫
            (σ.naturality t.base.op.toLoc).hom.toNatTrans.app w.fiber) ≫
        (U.toSchPseudofunctor.mapComp t.base.op.toLoc b).inv.toNatTrans.app
          ((σ.app ⟨op w.base⟩).toFunctor.obj w.fiber) := by
    have hn' : (σ.app ⟨T⟩).toFunctor.map ((X.toSchPseudofunctor.map b).toFunctor.map t.fiber) ≫
          (σ.naturality b).hom.toNatTrans.app
            ((X.toSchPseudofunctor.map t.base.op.toLoc).toFunctor.obj w.fiber) =
        (σ.naturality b).hom.toNatTrans.app z.fiber ≫
          (U.toSchPseudofunctor.map b).toFunctor.map
            ((σ.app ⟨op z.base⟩).toFunctor.map t.fiber) := hn
    rw [hc, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((σ.app ⟨T⟩).toFunctor.map
      ((X.toSchPseudofunctor.mapComp t.base.op.toLoc b).inv.toNatTrans.app w.fiber)),
      ← Functor.map_comp, hi, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc, hn', Category.assoc]
  refine Eq.trans ?_ (hl.trans ?_)
  · change (σ.app ⟨T⟩).toFunctor.map
        (((projectiveBundlePointIso t).hom.as.app ⟨T⟩).toNatTrans.app k) ≫ 𝟙 _ ≫
        (σ.naturality (t.base.op.toLoc ≫ b)).hom.toNatTrans.app w.fiber = _
    rw [ha, Category.id_comp]
  · exact congrArg ((σ.naturality b).hom.toNatTrans.app z.fiber ≫ ·) hb.symm

end HodgeAtoms.Stack
