module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_section_pair_fibre_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor

variable {X Y Z : StackInGroupoids.{u}}

/-- Every section pair for the composite is, locally on its chart, a pasting of section pairs. -/
@[blueprint "etale_composite_section_pair_locally_surjective"]
theorem etaleCompositeSectionPair_locallySurjective
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (W : Site(Z))
    (τ : (sectionPairPresheaf (g.vcomp f) V hX hZ).obj (op W)) :
    ∃ S ∈ J(Z) W, ∀ ⦃W' : Site(Z)⦄ (b : W' ⟶ W), S b →
      ∃ (U : Site(Y)) (s : (sectionPairPresheaf f V hX hY).obj (op U))
        (t : (sectionPairPresheaf g U hY hZ).obj (op W')),
        etaleCompositeSectionPair f g hX hY hZ V U W' s t =
          (sectionPairPresheaf (g.vcomp f) V hX hZ).map b.op τ := by
  obtain ⟨A, p, hp, S, hS, hlift⟩ := sectionPair_localAtlasCover g hY hZ W
  obtain ⟨U, s, hU⟩ := etaleSectionPair_fibreChart f g hX hY hZ V A p hp
  refine ⟨S, hS, fun W' b hb => ?_⟩
  obtain ⟨t, ht⟩ := hU W' ((sectionPairPresheaf (g.vcomp f) V hX hZ).map b.op τ) (hlift b hb)
  exact ⟨U, s, t, ht⟩

end HodgeAtoms.Stack
