module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_system

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_effect
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_functions.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_laws.api
import all HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.DeRhamTrace.GradedTargetChase

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))

set_option backward.isDefEq.respectTransparency false in
/-- A change between tests of composite maps given on points by the image of the inverse comparison of a section pair under the subsequent maps. -/
def FrameCompositeLift
    {Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i : StackInGroupoids.Hom Y X)
    (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf s V.obj hY hZ).obj (op W.obj))
    (f : F.W along(W,s.vcomp i) ⟶ F.W along(V,i)) : Prop :=
  FrameTestArrow F along(W,s.vcomp i) along(V,i) t.1.hom (fun T p =>
    (z.app ⟨op T⟩).toFunctor.map ((i.app ⟨op T⟩).toFunctor.map
      ((t.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩))) f

set_option backward.isDefEq.respectTransparency false in
/-- Equivariant changes over the identity associated to classifying cells, functorial on cells and compatible with chart restrictions and further changes of test stack. -/
structure FrameCellChange where
  map : ∀ {Y : StackInGroupoids.{0}} (i j : StackInGroupoids.Hom Y X)
    (_α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y), F.W along(V,i) ⟶ F.W along(V,j)
  over : ∀ {Y : StackInGroupoids.{0}} (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y), (map i j α V).left ≫ (F.π along(V,j)).left = (F.π along(V,i)).left
  equivariant : ∀ {Y : StackInGroupoids.{0}} (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y), IsModHom H.X (map i j α V)
  id : ∀ {Y : StackInGroupoids.{0}} (i : StackInGroupoids.Hom Y X) (V : FrameSchemeChart Y),
    map i i (𝟙 _) V = 𝟙 _
  comp : ∀ {Y : StackInGroupoids.{0}} (i j k : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (β : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (j.vcomp z) (k.vcomp z))
    (V : FrameSchemeChart Y), map i k (α ≫ β) V = map i j α V ≫ map j k β V
  restrict : ∀ {Y : StackInGroupoids.{0}} (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V W : FrameSchemeChart Y) (d : W.obj ⟶ V.obj)
    (f : F.W along(W,i) ⟶ F.W along(V,i)) (g : F.W along(W,j) ⟶ F.W along(V,j)),
    FrameChartLift F i W V d f → FrameChartLift F j W V d g →
      map i j α W ≫ g = f ≫ map i j α V
  pull : ∀ {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf s V.obj hY hZ).obj (op W.obj))
    (f : F.W along(W,s.vcomp i) ⟶ F.W along(V,i))
    (g : F.W along(W,s.vcomp j) ⟶ F.W along(V,j)),
    FrameCompositeLift F hY hZ s i V W t f → FrameCompositeLift F hY hZ s j V W t g →
    map (s.vcomp i) (s.vcomp j) (eqToHom (strongTrans_vcomp_assoc s i z) ≫ frameWhisker s α ≫
      eqToHom (strongTrans_vcomp_assoc s j z).symm) W ≫ g = f ≫ map i j α V

set_option backward.isDefEq.respectTransparency false in
/-- After composition with another stack morphism a section pair still gives a cartesian equivariant change of comparison schemes. -/
theorem frameCompositeLiftExists
    {Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i : StackInGroupoids.Hom Y X)
    (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf s V.obj hY hZ).obj (op W.obj)) :
    ∃ f : F.W along(W,s.vcomp i) ⟶ F.W along(V,i),
      IsPullback f.left (F.π along(W,s.vcomp i)).left (F.π along(V,i)).left
        (framePairMap hY hZ s V W t) ∧ IsModHom H.X f ∧ FrameCompositeLift F hY hZ s i V W t f := by
  obtain ⟨b,hb⟩ := frameTestWhisker (u := W.v.vcomp s) (w := V.v) t.1.hom t.2.symm i
  let c := (α_ (show (schemeStack W.U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from W.v)
    (show Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from s)
    (show Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor from i)).symm ≪≫ b
  obtain ⟨f,hp,hm,hf⟩ := frameTestArrowMap F along(W,s.vcomp i) along(V,i) t.1.hom c
  refine ⟨f,hp,hm,frameTestArrowCongr hf rfl ?_⟩
  intro T p
  simp only [c,Iso.trans_hom,Iso.symm_hom,Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,Cat.Hom₂.comp_app,Cat.associator_inv_app,
    eqToHom_refl]
  erw [Category.id_comp,hb T p]
  rfl

end HodgeAtoms
