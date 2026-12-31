module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A square over a change of test is the equality of its two transports
to the common source. -/
theorem bigJFixed_glueCell {C : Type*} [Category C] {A B D F G H K N O R : C}
    (a : A ≅ B) (b : D ≅ F) (c : G ≅ H) (d : K ≅ N)
    (x : B ≅ F) (y : H ≅ N) (l : A ≅ G) (m : D ≅ K) (p : G ≅ O) (q : K ≅ R)
    (h : (a ≪≫ x ≪≫ b.symm) ≪≫ m = l ≪≫ c ≪≫ y ≪≫ d.symm) :
    ((l ≪≫ p).inv ≫ a.hom) ≫ x.hom ≫ b.inv ≫ (m ≪≫ q).hom =
      (p.inv ≫ c.hom) ≫ y.hom ≫ d.inv ≫ q.hom := by
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc] at hh
  simp only [Iso.trans_inv,Iso.trans_hom,Category.assoc]
  rw [reassoc_of% hh, Iso.inv_hom_id_assoc]

/-- Transport the overlap square through the two triangles identifying
the composites with the projection of the test scheme. -/
theorem bigJFixed_overlapTransport {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (L M : Mod[Y]) {A B U : Scheme.{0}}
    (a : StackInGroupoids.Hom (schemeStack A) Y) (b : StackInGroupoids.Hom (schemeStack B) Y)
    (x : (P(E[a,hY,DM[A]])).obj L ≅ (P(E[a,hY,DM[A]])).obj M)
    (y : (P(E[b,hY,DM[B]])).obj L ≅ (P(E[b,hY,DM[B]])).obj M)
    (v : StackInGroupoids.Hom (schemeStack U) Y)
    (f : StackInGroupoids.Hom (schemeStack U) (schemeStack A))
    (g : StackInGroupoids.Hom (schemeStack U) (schemeStack B))
    (i : Cell(schemeStack U,Y;v,f.vcomp a)) (j : Cell(schemeStack U,Y;v,g.vcomp b)) :
    let c := etaleModuleCompIso a f hY DM[A] DM[U]
    let d := etaleModuleCompIso b g hY DM[B] DM[U]
    let r := (P(E[f,DM[A],DM[U]])).mapIso x
    let s := (P(E[g,DM[B],DM[U]])).mapIso y
    let t := etaleModuleTwoIso (i.symm ≪≫ j) hY DM[U]
    ((c.app L ≪≫ r ≪≫ (c.app M).symm) ≪≫ t.app M =
      t.app L ≪≫ d.app L ≪≫ s ≪≫ (d.app M).symm) →
    let u := c.symm ≪≫ etaleModuleTwoIso i.symm hY DM[U]
    let w := d.symm ≪≫ etaleModuleTwoIso j.symm hY DM[U]
    u.inv.app L ≫ r.hom ≫ u.hom.app M = w.inv.app L ≫ s.hom ≫ w.hom.app M := by
  intro c d r s t h
  have eq : etaleModuleTwoIso i.symm hY DM[U] = t ≪≫ etaleModuleTwoIso j.symm hY DM[U] := by
    have aux : etaleModuleTwoIso ((i.symm ≪≫ j) ≪≫ j.symm) hY DM[U] =
        t ≪≫ etaleModuleTwoIso j.symm hY DM[U] := by
      unfold t
      rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq,
        etaleRingedToposTwoCellIso_trans]
      exact Sheaf.modulePullback_coherence.2.1
        (etaleRingedToposTwoCellIso hY DM[U] (i.symm ≪≫ j))
        (etaleRingedToposTwoCellIso hY DM[U] j.symm)
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at aux
    exact aux
  rw [eq]
  exact bigJFixed_glueCell (c.app L) (c.app M) (d.app L) (d.app M) r s
    (t.app L) (t.app M) ((etaleModuleTwoIso j.symm hY DM[U]).app L)
    ((etaleModuleTwoIso j.symm hY DM[U]).app M) h

end HodgeAtoms
