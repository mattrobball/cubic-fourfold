module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonPasting.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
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
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m

unseal dmModulePullback in
/-- Pullback of the overlap cell commutes with both changes of test. -/
theorem bigJFixed_cell_change {X Y Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g)
    (r : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {a b : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (β : a ≅ b)
    (i : a ≅ r ≫ f) (j : b ≅ r ≫ g)
    (h : β ≪≫ j = i ≪≫ Bicategory.whiskerLeftIso r α) (M : Mod[X]) :
    let u := etaleModuleTwoIso i hX hZ ≪≫ etaleModuleCompIso f r hX hY hZ
    let v := etaleModuleTwoIso j hX hZ ≪≫ etaleModuleCompIso g r hX hY hZ
    (etaleModuleTwoIso β hX hZ).hom.app M ≫ v.hom.app M =
      u.hom.app M ≫ (P(E[r,hY,hZ])).map ((etaleModuleTwoIso α hX hY).hom.app M) := by
  intro u v
  have he := congrArg (etalePullbackTwoIso hX hZ) h
  rw [etalePullbackTwoIso_trans,etalePullbackTwoIso_trans] at he
  have hw := etalePullbackCompIso_whiskerLeft hX hY hZ α r
  have hu := congrArg (fun e => e ≪≫ etaleModuleCompIso g r hX hY hZ) he
  rw [Iso.trans_assoc, Iso.trans_assoc,hw] at hu
  simp only [etalePullbackTwoIso_eq, ← etaleModuleTwoIso_eq] at hu
  have H := congrArg (fun e => e.hom.app M) hu
  simp only [Iso.trans_hom, NatTrans.comp_app, CategoryTheory.Functor.isoWhiskerRight_hom,
    CategoryTheory.Functor.whiskerRight_app] at H
  unfold u v
  simp only [Iso.trans_hom,NatTrans.comp_app,Category.assoc] at H ⊢
  exact H
end HodgeAtoms
