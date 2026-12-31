module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)

set_option backward.isDefEq.respectTransparency false in
/-- The étale section pullback along a section pair expressed in the module pullback of a Deligne–Mumford stack. -/
def framePullSection
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (U : FrameSchemeChart X) (V : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i U.obj hX hY).obj (op V.obj))
    (x : F.val.obj (op U.obj)) : ((dmModulePullback i hX hY).obj F).val.obj (op V.obj) :=
  etaleSectionPullbackPub i hX hY F U.obj V.obj s x

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections on affine tests commutes with module maps. -/
theorem framePullSectionNaturality
    (i : StackInGroupoids.Hom Y X) {F G : DifferentialStackModules X} (f : F ⟶ G)
    (U : FrameSchemeChart X) (V : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i U.obj hX hY).obj (op V.obj)) (x : F.val.obj (op U.obj)) :
    framePullSection hX hY i G U V s (f.val.app (op U.obj) x) =
      ((dmModulePullback i hX hY).map f).val.app (op V.obj) (framePullSection hX hY i F U V s x) :=
  etaleSectionPullbackPub_naturality_pub i hX hY f U.obj V.obj s x

set_option backward.isDefEq.respectTransparency false in
/-- Two maps out of a quasi-coherent pullback agree on an affine chart if they agree on sections pulled back from one affine target chart along a section pair. -/
theorem framePullbackAffineExt
    (i : StackInGroupoids.Hom Y X) {F : DifferentialStackModules X}
    (hF : F.IsQuasicoherent) {G : DifferentialStackModules Y}
    (f g : (dmModulePullback i hX hY).obj F ⟶ G)
    (U : FrameSchemeChart X) (V : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i U.obj hX hY).obj (op V.obj))
    (h : ∀ x, f.val.app (op V.obj) (framePullSection hX hY i F U V s x) =
      g.val.app (op V.obj) (framePullSection hX hY i F U V s x)) :
    ∀ y, f.val.app (op V.obj) y = g.val.app (op V.obj) y := by
  let r : globalFunctions V.obj.V.obj →+*
      (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V.obj) :=
    { toFun := fun g => chartRingSection Y V.obj g
      map_one' := by
        rw [chartRingSection_eq]
        exact map_one (f := _)
      map_mul' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_mul (f := _) a b
      map_zero' := by
        rw [chartRingSection_eq]
        exact map_zero (f := _)
      map_add' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_add (f := _) a b }
  let Q := G.val.obj (op V.obj)
  let : Module (globalFunctions V.obj.V.obj) Q := Module.compHom Q r
  let m := fun x => f.val.app (op V.obj) (framePullSection hX hY i F U V s x)
  have hu := etaleSectionPullback_existsUnique i hX hY F hF U.obj
    ⟨U.U,U.aff,⟨Iso.refl _⟩⟩ V.obj ⟨V.U,V.aff,⟨Iso.refl _⟩⟩ s Q m
    (by intro x y; dsimp [m,framePullSection]; rw [etaleSectionPullbackPub_add,map_add])
    (by intro a x; dsimp [m,framePullSection]; rw [etaleSectionPullbackPub_smul,map_smul]; rfl)
  intro y
  exact congrFun (hu.unique (y₁ := fun x => f.val.app (op V.obj) x)
    (y₂ := fun x => g.val.app (op V.obj) x)
    ⟨fun x y => map_add _ x y,fun a x => map_smul _ (chartRingSection Y V.obj a) x,
      fun _ => rfl⟩
    ⟨fun x y => map_add _ x y,fun a x => map_smul _ (chartRingSection Y V.obj a) x,
      fun x => (h x).symm⟩) y

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a section along a second section pair followed by the module composition comparison. -/
def frameSectionIterated
    (i : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y)
    (F : DifferentialStackModules X) (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    (x : ((dmModulePullback i hX hY).obj F).val.obj (op V.obj)) :
    ((dmModulePullback (k.vcomp i) hX hZ).obj F).val.obj (op W.obj) :=
  ((dmModulePullbackComp k i hZ hY hX).hom.app F).val.app (op W.obj)
    (etaleSectionPullbackPub k hY hZ _ V.obj W.obj t x)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a composite section pair is iterated pullback under the composition comparison. -/
theorem frameSectionPullbackComp
    (i : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y)
    (F : DifferentialStackModules X)
    (U : FrameSchemeChart X) (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (s : (sectionPairPresheaf i U.obj hX hY).obj (op V.obj))
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj)) (x : F.val.obj (op U.obj)) :
    frameSectionIterated hX hY hZ i k F V W t (framePullSection hX hY i F U V s x) =
      framePullSection hX hZ (k.vcomp i) F U W
        (etaleCompositeSectionPair i k hX hY hZ U.obj V.obj W.obj s t) x := by
  unfold frameSectionIterated framePullSection
  rw [dmModulePullbackComp_eq_etaleModuleCompIso]
  let e := etaleModuleCompIso i k hX hY hZ
  let y := framePullSection hX hZ (k.vcomp i) F U W
    (etaleCompositeSectionPair i k hX hY hZ U.obj V.obj W.obj s t) x
  have hy : (e.hom.app F).val.app (op W.obj) y =
      etaleSectionPullbackPub k hY hZ ((dmModulePullback i hX hY).obj F) V.obj W.obj t
        (framePullSection hX hY i F U V s x) := by
    dsimp only [e]
    rw [etaleModuleCompIso_hom_app]
    exact etaleSectionPullbackPub_comp_pub i k hX hY hZ F U.obj V.obj W.obj s t x
  unfold framePullSection at hy
  rw [← hy]
  exact ConcreteCategory.congr_hom (congrArg (fun f => (SheafOfModules.Hom.val f).app
    (op W.obj)) (e.hom_inv_id_app F)) y

set_option backward.isDefEq.respectTransparency false in
/-- The induced map on pullbacks over a composite takes iterated sections to iterated sections of the original map. -/
theorem frameSectionPullbackHom
    (i j : StackInGroupoids.Hom Y X) (k : StackInGroupoids.Hom Z Y)
    {F : DifferentialStackModules X}
    (f : (dmModulePullback j hX hY).obj F ⟶ (dmModulePullback i hX hY).obj F)
    (V : FrameSchemeChart Y) (W : FrameSchemeChart Z)
    (t : (sectionPairPresheaf k V.obj hY hZ).obj (op W.obj))
    (x : ((dmModulePullback j hX hY).obj F).val.obj (op V.obj)) :
    (dmModulePullbackHom k hZ hY hX f).val.app (op W.obj)
      (frameSectionIterated hX hY hZ j k F V W t x) =
    frameSectionIterated hX hY hZ i k F V W t (f.val.app (op V.obj) x) := by
  let e := dmModulePullbackComp k j hZ hY hX
  have he : e.hom.app F ≫ dmModulePullbackHom k hZ hY hX f =
      (dmModulePullback k hY hZ).map f ≫ (dmModulePullbackComp k i hZ hY hX).hom.app F := by
    rw [dmModulePullbackHom_def,← Category.assoc]
    simp [e]
  unfold frameSectionIterated
  rw [etaleSectionPullbackPub_naturality_pub]
  exact ConcreteCategory.congr_hom (congrArg (fun g => (SheafOfModules.Hom.val g).app
    (op W.obj)) he) (etaleSectionPullbackPub k hY hZ _ V.obj W.obj t x)

end HodgeAtoms
