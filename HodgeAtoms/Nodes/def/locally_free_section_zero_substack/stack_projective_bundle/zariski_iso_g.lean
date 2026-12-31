module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an open subset `W` of a scheme `T`, the étale object `schemeEtaleObj T W.ι` is
isomorphic to the value at `W` of the Zariski restriction site functor associated to the
identity chart of `T`. -/
@[blueprint "scheme_etale_open_iso_zariski"]
def zariskiIsoG (T : Scheme.{u}) (W : T.Opens) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    schemeEtaleObj T W.ι ≅
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj W :=
  let hSubY : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack T).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  { hom := EtaleSiteHom.ofComponents (𝟙 (AlgSpace.ofScheme.obj W.toScheme))
      (fun _ a => eqToIso (congrArg (fun y => ULift.up (Discrete.mk y))
        (Category.comp_id (a ≫ W.ι)).symm))
      (fun _ _ => (hSubY _ _ _).elim _ _)
    inv := EtaleSiteHom.ofComponents (𝟙 (AlgSpace.ofScheme.obj W.toScheme))
      (fun _ a => eqToIso (congrArg (fun y => ULift.up (Discrete.mk y))
        (Category.comp_id (a ≫ W.ι))))
      (fun _ _ => (hSubY _ _ _).elim _ _)
    hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _)
      (fun C _ => heq_of_eq ((hSubY C _ _).elim _ _))
    inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _)
      (fun C _ => heq_of_eq ((hSubY C _ _).elim _ _)) }

end HodgeAtoms.Stack
