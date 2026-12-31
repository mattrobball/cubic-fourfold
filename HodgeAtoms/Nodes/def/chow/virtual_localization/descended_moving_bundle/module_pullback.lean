module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

variable {Q V : StackInGroupoids.{u}}

/-- The two inverse stack maps induce inverse equivalences of small étale module categories. -/
theorem dmModulePullback_isEquivalence_of_bicategoryEquivalence
    (e : Bicategory.Equivalence Q.toSchPseudofunctor V.toSchPseudofunctor)
    (hV : IsDeligneMumford V) (hQ : IsDeligneMumford Q) :
    (dmModulePullback e.hom hV hQ).IsEquivalence := by
  have c : dmModulePullback (e.inv ≫ e.hom) hV hV ≅
      dmModulePullback (𝟙 V.toSchPseudofunctor) hV hV := by
    rw [dmModulePullback_def, dmModulePullback_def]
    exact etaleModuleTwoIso e.counit hV hV
  have a : dmModulePullback (e.hom ≫ e.inv) hQ hQ ≅
      dmModulePullback (𝟙 Q.toSchPseudofunctor) hQ hQ := by
    rw [dmModulePullback_def, dmModulePullback_def]
    exact etaleModuleTwoIso e.unit.symm hQ hQ
  exact CategoryTheory.Equivalence.isEquivalence_functor
    (CategoryTheory.Equivalence.mk (dmModulePullback e.hom hV hQ)
      (dmModulePullback e.inv hQ hV)
      (dmModulePullbackComp e.inv e.hom hV hQ hV ≪≫ c ≪≫ dmModulePullbackId hV).symm
      (dmModulePullbackComp e.hom e.inv hQ hV hQ ≪≫ a ≪≫ dmModulePullbackId hQ))

/-- In particular the terms of a vector bundle resolution remain finite locally free
after transport to a fixed stage. -/
theorem dmModulePullback_preserves_isFiniteLocallyFree (g : StackInGroupoids.Hom Q V)
    (hV : IsDeligneMumford V) (hQ : IsDeligneMumford Q)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing V.toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing V.toSchPseudofunctor)) M) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))
      ((dmModulePullback g hV hQ).obj M) := by
  rw [dmModulePullback_def]
  let := etaleSite_hasPullbacks V.toSchPseudofunctor
  exact Stack.modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism g hV hQ) hM

end HodgeAtoms
