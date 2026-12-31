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

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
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

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : StackInGroupoids.{0}}
    {z : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {e : (schemeStack S).toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {H : Grp (Over S)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))

set_option backward.isDefEq.respectTransparency false in
/-- The identity map of a comparison scheme acts by the identity on every comparison isomorphism. -/
theorem frameTestArrowIdentity (u : FrameAffineTest X) :
    FrameTestArrow F u u (𝟙 _) (fun _ _ => 𝟙 _) (𝟙 _) := by
  let b (T : Scheme.{0}) (p : T ⟶ u.U) :=
    eqToHom (congrArg (fun q : T ⟶ u.U =>
      ((u.v.vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨q⟩⟩) (Category.comp_id p).symm)
  refine ⟨𝟙 _,b,yoneda.map_id _,⟨?_,?_⟩,fun T p => eqToHom_heq_id_dom _ _ _⟩
  · simp
  · intro T p x q y h
    rw [Category.comp_id] at h
    have he : p = q := by rw [← x.property,← y.property,h]
    subst q
    obtain rfl : x = y := Subtype.ext h
    exact (comp_eqToHom_heq _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a classifying cell to a scheme test gives an equivariant map above the identity, acting on comparison isomorphisms by postcomposition with that cell. -/
theorem frameCellArrowExists (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) :
    ∃ f : F.W along(V,i) ⟶ F.W along(V,j),
      f.left ≫ (F.π along(V,j)).left = (F.π along(V,i)).left ∧ IsModHom H.X f ∧
      FrameTestArrow F along(V,i) along(V,j) (𝟙 _) (fun T p =>
        (α.as.app ⟨op T⟩).toNatTrans.app ((V.v.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)) f := by
  let v : (schemeStack V.U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor := V.v
  have hi : IsIso α := IsGroupoid.all_isIso α
  have h : 𝟙 (schemeStack V.U).toSchPseudofunctor =
      ofPresheafHom (yoneda.map (𝟙 V.U)) := by
    rw [yoneda.map_id]
    apply strongTrans_eq_of_pt
    intro T p
    rfl
  let w := (v ≫ j) ≫ z
  let c := (α_ v i z) ≪≫ Bicategory.whiskerLeftIso v (asIso α) ≪≫
    (α_ v j z).symm ≪≫ (Bicategory.leftUnitor w).symm ≪≫ eqToIso (congrArg (fun u => u ≫ w) h)
  obtain ⟨f,hp,hm,hf⟩ := frameTestEffectExists F along(V,i) along(V,j) (𝟙 V.U) c
  refine ⟨f,hp.w.trans (Category.comp_id _),hm,⟨𝟙 _,_,yoneda.map_id _,hf,?_⟩⟩
  intro T p
  simp only [frameTestCell,Iso.app_hom,Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom,c,Iso.trans_hom,Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom,asIso_hom,eqToIso.hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_inv_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,Pseudofunctor.StrongTrans.eqToHom_as_app,
    Cat.Hom₂.comp_app,Cat.associator_hom_app,Cat.associator_inv_app,Cat.leftUnitor_inv_app,
    Cat.whiskerLeft_app,Cat.eqToHom_app,eqToHom_refl]
  erw [Category.id_comp,Category.id_comp,Category.id_comp]
  exact (Category.comp_id _).heq

set_option backward.isDefEq.respectTransparency false in
/-- The comparison schemes of a system of tests of a groupoid-valued classifying map admit functorial equivariant transport along cells, natural under chart changes and section pairs. -/
theorem frameCellChangeExists : Nonempty (FrameCellChange F) := by
  classical
  choose m ho hm ha using fun {Y : StackInGroupoids.{0}} (i j : StackInGroupoids.Hom Y X)
    α V => frameCellArrowExists F i j α V
  refine ⟨⟨m,ho,hm,?_,?_,?_,?_⟩⟩
  · intro Y i V
    exact frameTestArrowUnique (ha i i (𝟙 _) V) (frameTestArrowIdentity F along(V,i))
  · intro Y i j k α β V
    refine frameTestArrowUnique (ha i k (α ≫ β) V) (frameTestArrowCongr
      (frameTestArrowComp (ha i j α V) (ha j k β V)) (Category.comp_id _) ?_)
    intro T p
    rfl
  · intro Y i j α V W d f g hf hg
    unfold FrameChartLift at hf hg
    refine frameTestArrowUnique (frameTestArrowComp (ha i j α W) hg)
      (frameTestArrowCongr (frameTestArrowComp hf (ha i j α V))
        ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    intro T p
    exact ((α.as.app ⟨op T⟩).toNatTrans.naturality (d.α (op T) p).hom).heq
  · intro Y Z hY hZ s i j α V W t f g hf hg
    unfold FrameCompositeLift at hf hg
    refine frameTestArrowUnique (frameTestArrowComp (ha (s.vcomp i) (s.vcomp j) _ W) hg)
      (frameTestArrowCongr (frameTestArrowComp hf (ha i j α V))
        ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    intro T p
    let cellPull : Quiver.Hom (V := Z.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        ((s.vcomp i).vcomp z) ((s.vcomp j).vcomp z) :=
      eqToHom (strongTrans_vcomp_assoc s i z) ≫ frameWhisker s α ≫
        eqToHom (strongTrans_vcomp_assoc s j z).symm
    have key : ((cellPull.as.app ⟨op T⟩).toNatTrans.app
          ((W.v.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)) =
        (α.as.app ⟨op T⟩).toNatTrans.app
          ((s.app ⟨op T⟩).toFunctor.obj ((W.v.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩)) := by
      simp only [cellPull,frameWhisker,Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.eqToHom_as_app,
        Cat.Hom₂.comp_app,Cat.whiskerLeft_app,eqToHom_refl,Cat.Hom₂.id_app]
      exact (Category.id_comp _).trans (Category.comp_id _)
    erw [key]
    exact ((α.as.app ⟨op T⟩).toNatTrans.naturality
      ((t.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩)).heq

end HodgeAtoms
