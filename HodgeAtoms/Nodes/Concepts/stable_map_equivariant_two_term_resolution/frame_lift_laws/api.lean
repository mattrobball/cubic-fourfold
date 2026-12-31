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
/-- A map of comparison schemes inducing the classifying image of the inverse section-pair isomorphism on each point. -/
def FramePairLift
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj))
    (f : F.W along(W,g) ⟶ F.W base(V)) : Prop :=
  FrameTestArrow F along(W,g) base(V) s.1.hom (fun T p =>
    (z.app ⟨op T⟩).toFunctor.map ((s.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨p⟩⟩)) f

set_option backward.isDefEq.respectTransparency false in
/-- A change of comparison schemes inducing the classifying image of a small site morphism on every point. -/
def FrameSiteLift
    (U V : FrameSchemeChart X) (d : U.obj ⟶ V.obj) (f : F.W base(U) ⟶ F.W base(V)) : Prop :=
  FrameTestArrow F base(U) base(V) d.φ.hom (fun T p =>
    (z.app ⟨op T⟩).toFunctor.map (d.α (op T) p).hom) f

set_option backward.isDefEq.respectTransparency false in
/-- A change of comparison schemes induced by a chart morphism followed by a stack map. -/
def FrameChartLift
    (g : StackInGroupoids.Hom Y X) (U W : FrameSchemeChart Y) (d : U.obj ⟶ W.obj)
    (f : F.W along(U,g) ⟶ F.W along(W,g)) : Prop :=
  FrameTestArrow F along(U,g) along(W,g) d.φ.hom (fun T p =>
    (z.app ⟨op T⟩).toFunctor.map ((g.app ⟨op T⟩).toFunctor.map (d.α (op T) p).hom)) f

set_option backward.isDefEq.respectTransparency false in
/-- Section pairs lift to equivariant cartesian maps of comparison schemes. -/
theorem framePairLiftExists
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj)) :
    ∃ f : F.W along(W,g) ⟶ F.W base(V),
      IsPullback f.left (F.π along(W,g)).left (F.π base(V)).left (framePairMap hX hY g V W s) ∧
      IsModHom H.X f ∧ FramePairLift F hX hY g V W s f := by
  exact frameTestArrowMap F along(W,g) base(V) s.1.hom s.2.symm

set_option backward.isDefEq.respectTransparency false in
/-- A change of charts followed by a stack morphism lifts to an equivariant cartesian change of comparison schemes. -/
theorem frameChartLiftExists
    (g : StackInGroupoids.Hom Y X) (U W : FrameSchemeChart Y) (d : U.obj ⟶ W.obj) :
    ∃ f : F.W along(U,g) ⟶ F.W along(W,g),
      IsPullback f.left (F.π along(U,g)).left (F.π along(W,g)).left (frameChartArrow d) ∧
      IsModHom H.X f ∧ FrameChartLift F g U W d f := by
  obtain ⟨b,hb⟩ := frameTestWhisker (u := U.v) (w := W.v) d.φ.hom d.iso g
  obtain ⟨f,hp,hm,hf⟩ := frameTestArrowMap F along(U,g) along(W,g) d.φ.hom b
  refine ⟨f,hp,hm,frameTestArrowCongr hf rfl ?_⟩
  intro T p
  rw [hb T p]
  simp only [EtaleSiteHom.α,Iso.app_hom,Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a section pair along a chart change lifts to the composite of the two comparison scheme maps. -/
theorem framePairLiftRestrict
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj))
    (U : FrameSchemeChart Y) (d : U.obj ⟶ W.obj)
    {f : F.W along(W,g) ⟶ F.W base(V)} {u : F.W along(U,g) ⟶ F.W along(W,g)}
    (hf : FramePairLift F hX hY g V W s f) (hu : FrameChartLift F g U W d u) :
    FramePairLift F hX hY g V U ((sectionPairPresheaf g V.obj hX hY).map d.op s) (u ≫ f) := by
  unfold FramePairLift at hf ⊢
  unfold FrameChartLift at hu
  have h := sectionPairPresheaf_map_fst g hX hY V.obj d s
  refine frameTestArrowCongr (frameTestArrowComp hu hf)
    (congrArg (fun a => a.hom) h.symm) ?_
  intro T p
  rw [← Functor.map_comp]
  exact Stacks.CategoryTheory.Functor.heq_map rfl rfl
    (congrArg (fun a : U.obj.V ⟶ V.obj.V =>
      (V.v.app ⟨op T⟩).toFunctor.obj ⟨⟨a.hom.app (op T) p⟩⟩) h.symm)
    (sectionPairPresheaf_map_snd_inv_app g hX hY V.obj d s ⟨op T⟩ ⟨⟨p⟩⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of a section pair by a target chart morphism lifts to the composite of the comparison maps. -/
theorem framePairLiftRefine
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf g V.obj hX hY).obj (op W.obj))
    (U : FrameSchemeChart X) (d : V.obj ⟶ U.obj)
    {f : F.W along(W,g) ⟶ F.W base(V)} {u : F.W base(V) ⟶ F.W base(U)}
    (hf : FramePairLift F hX hY g V W s f) (hu : FrameSiteLift F V U d u) :
    FramePairLift F hX hY g U W (((sectionPairFunctor g hX hY).map d).hom.app (op W.obj) s)
      (f ≫ u) := by
  unfold FramePairLift at hf ⊢
  unfold FrameSiteLift at hu
  have h := sectionPairFunctor_map_fst g hX hY d W.obj s
  refine frameTestArrowCongr (frameTestArrowComp hf hu)
    (congrArg (fun a => a.hom) h.symm) ?_
  intro T p
  rw [← Functor.map_comp]
  let r := ((sectionPairFunctor g hX hY).map d).hom.app (op W.obj) s
  let R := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.2 ⟨op T⟩)).app ⟨⟨p⟩⟩
  let S₀ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨op T⟩)).app ⟨⟨p⟩⟩
  have hr : R = (d.α (op T) (s.1.hom.app (op T) p)).symm ≪≫ S₀ := by
    apply Iso.ext
    simp only [R,S₀,r,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
    exact sectionPairFunctor_map_snd_hom_app g hX hY d W.obj s ⟨op T⟩ ⟨⟨p⟩⟩
  have he := congrArg Iso.inv hr
  simp only [R,S₀,r,Iso.trans_inv,Iso.symm_inv,Iso.app_inv,Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_inv] at he
  exact (congrArg (z.app ⟨op T⟩).toFunctor.map he.symm).heq

end HodgeAtoms
