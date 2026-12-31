module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.bf_full_cone_of_delta_epi.epi_surjective_on_affine
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.etale_to_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- A surjection of cartesian bundles on the big flat site is still
surjective after small étale realization. -/
theorem stackFiniteLocallyFree_toEtaleMap_epi {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) {N M : StackFiniteLocallyFreeModule X}
    (q : N.carrier ⟶ M.carrier) [Epi q] : Epi (stackFiniteLocallyFree_toEtaleMap q) := by
  let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
  have : R.IsEquivalence :=
    Stacks.SheafOfModules.RestrictScalars.isEquivalence (structureSheafComparison X).hom
  apply R.epi_of_epi_map
  apply epi_of_forall_affineEtaleChart hX
  intro U
  let c := U.toSchemeChartEtaleObjectData
  let x := etaleElemToCoGroth c.object (schemeChartElement c)
  have : IsAffine x.base := by
    dsimp only [x]
    rw [schemeChartElement_eq]
    exact IsAffine.of_isIso U.specIso.hom
  change Function.Surjective ((stackFiniteLocallyFree_toEtaleMap q).val.app (op c.object))
  intro y
  obtain ⟨s, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op c.object)).2 y
  obtain ⟨a, ha⟩ := stackFiniteLocallyFree_epi_surjective_on_affine q x (s.1 (schemeChartElement c))
  let t := (evalAtSchemeChartAddEquiv N.carrier c).symm a
  refine ⟨stackFiniteLocallyFree_toEtaleSection N (op c.object) t,
    stackFiniteLocallyFree_toEtaleMap_section q _ t s ?_⟩
  intro j
  let f := (etaleElemHomToCoGroth c.object (schemeChartInitialHom c j)).op
  have hn : q.val.app (op (etaleElemToCoGroth c.object j)) (N.carrier.val.map f a) =
      M.carrier.val.map f (q.val.app (op x) a) :=
    congrArg (fun k => k.hom a) (q.val.naturality f)
  rw [ha] at hn
  refine Eq.trans (congrArg (fun z => q.val.app (op (etaleElemToCoGroth c.object j)) z)
    (evalAtSchemeChartAddEquiv_symm_apply N.carrier c a j)) ?_
  exact hn.trans (s.2 (schemeChartInitialHom c j))

end HodgeAtoms.Stack
