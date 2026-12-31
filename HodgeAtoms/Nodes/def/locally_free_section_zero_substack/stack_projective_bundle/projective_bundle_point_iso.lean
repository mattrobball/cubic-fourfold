module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The modification supplied by an arrow of test objects: the invertible modification from the
map classified by the source test point to the composite of the scheme-stack map of the
underlying scheme arrow with the map classified by the target test point. It is the modification
whose existence `projectiveBundlePointIso_exists` supplies, kept here so that its components are
read through `projectiveBundlePointIso_component`. -/
def projectiveBundlePointIso {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (show (schemeStack x'.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
                from projectiveBundlePoint x') ≅
              (schemeStackMap a.base).vcomp (projectiveBundlePoint x) :=
  (projectiveBundlePointIso_exists a).choose

/-- The component of the chosen modification at a scheme and a point of the source test object:
the composite induced by the fibre map of the test arrow and the composition isomorphism of the
pseudofunctor. -/
theorem projectiveBundlePointIso_component {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (T : Scheme.{u}ᵒᵖ) (k : (schemeStack x'.base).toSchPseudofunctor.obj ⟨T⟩) :
    let b := (pt (yoneda.obj x'.base) (T := T.unop) k).op.toLoc
    HEq (((projectiveBundlePointIso a).hom.as.app ⟨T⟩).toNatTrans.app k)
      ((Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
        (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber) :=
  (projectiveBundlePointIso_exists a).choose_spec T k

/-- Two isomorphisms of this type whose components at every scheme and point agree with the
formula of `projectiveBundlePointIso_component` are equal: the chosen modification is the
unique one with those components. -/
theorem projectiveBundlePointIso_unique {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (e₁ e₂ : (show (schemeStack x'.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
                from projectiveBundlePoint x') ≅
              (schemeStackMap a.base).vcomp (projectiveBundlePoint x))
    (h₁ : ∀ (T : Scheme.{u}ᵒᵖ)
        (k : (schemeStack x'.base).toSchPseudofunctor.obj ⟨T⟩),
        let b := (pt (yoneda.obj x'.base) (T := T.unop) k).op.toLoc
        HEq ((e₁.hom.as.app ⟨T⟩).toNatTrans.app k)
          ((Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
            (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber))
    (h₂ : ∀ (T : Scheme.{u}ᵒᵖ)
        (k : (schemeStack x'.base).toSchPseudofunctor.obj ⟨T⟩),
        let b := (pt (yoneda.obj x'.base) (T := T.unop) k).op.toLoc
        HEq ((e₂.hom.as.app ⟨T⟩).toNatTrans.app k)
          ((Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
            (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber)) :
    e₁ = e₂ := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro S
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext k
  exact eq_of_heq ((h₁ S.as k).trans (h₂ S.as k).symm)

/-- Any isomorphism of this type whose components at every scheme and point satisfy the
component formula equals the chosen modification `projectiveBundlePointIso a`. -/
theorem projectiveBundlePointIso_eq_of_component {Y : StackInGroupoids.{u}}
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (e : (show (schemeStack x'.base).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
                from projectiveBundlePoint x') ≅
              (schemeStackMap a.base).vcomp (projectiveBundlePoint x))
    (h : ∀ (T : Scheme.{u}ᵒᵖ)
        (k : (schemeStack x'.base).toSchPseudofunctor.obj ⟨T⟩),
        let b := (pt (yoneda.obj x'.base) (T := T.unop) k).op.toLoc
        HEq ((e.hom.as.app ⟨T⟩).toNatTrans.app k)
          ((Y.toSchPseudofunctor.map b).toFunctor.map a.fiber ≫
            (Y.toSchPseudofunctor.mapComp a.base.op.toLoc b).inv.toNatTrans.app x.fiber)) :
    e = projectiveBundlePointIso a :=
  projectiveBundlePointIso_unique a e (projectiveBundlePointIso a) h
    (fun T k => projectiveBundlePointIso_component a T k)

end HodgeAtoms.Stack
