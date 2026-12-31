module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonPasting.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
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
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m

/-- Transport of a chart comparison through two stack maps agrees
with transport along the composite, via the associator. -/
theorem bigJFixed_chart_change {X Y Z W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (r : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (L M : Mod[X]) (e : (P(E[k,hX,hY])).obj L ≅ (P(E[k,hX,hY])).obj M) :
    let c := etaleModuleCompIso k l hX hY hZ
    let d := etaleModuleCompIso k (r ≫ l) hX hY hW
    let u := etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW ≪≫
      etaleModuleCompIso (l ≫ k) r hX hZ hW
    (d.app L ≪≫ (P(E[r ≫ l,hY,hW])).mapIso e ≪≫ (d.app M).symm).hom ≫ u.hom.app M =
      u.hom.app L ≫ (P(E[r,hZ,hW])).map (c.app L ≪≫ (P(E[l,hY,hZ])).mapIso e ≪≫ (c.app M).symm).hom := by
  intro c d u
  have ha := etaleModuleCompIso_assoc (k := k) (l := l) (r := r) hX hY hZ hW
  have h (N : Mod[X]) := congrArg (fun i => i.hom.app N) ha
  simp only [Iso.trans_hom, NatTrans.comp_app, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.isoWhiskerRight_hom,
    CategoryTheory.Functor.whiskerRight_app, Iso.symm_hom, CategoryTheory.Functor.associator_inv_app,
    Category.comp_id, ← Category.assoc] at h
  exact bigJFixed_double_pull _ _ _ (etaleModuleCompIso l r hY hZ hW)
    (c.app L) (c.app M) (d.app L) (d.app M) (u.app L) (u.app M) (h L) (h M) e
end HodgeAtoms
