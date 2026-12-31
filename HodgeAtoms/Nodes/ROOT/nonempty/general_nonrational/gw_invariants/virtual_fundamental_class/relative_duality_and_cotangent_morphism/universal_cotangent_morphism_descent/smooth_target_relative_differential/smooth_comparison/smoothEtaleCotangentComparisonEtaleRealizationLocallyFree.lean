module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationChartPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationRestrictionOfCover

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Étale realization preserves local freeness of a finite locally free scheme module. -/
@[blueprint "smooth_etale_cotangent_comparison.differentials_locally_free.etale_realization"]
theorem etaleModuleRealization_isLocallyFree
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (hNfinite : Scheme.Modules.isFiniteLocallyFree Z N) :
    SheafOfModules.IsLocallyFree.{u + 1} (etaleModuleRealization X Z g N hN) := by
  have hOver : ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)),
      ((etaleModuleRealization X Z g N hN).over V).IsLocallyFree := by
    intro V
    have hV : Scheme.Modules.isFiniteLocallyFree V.U
        ((Scheme.Modules.pullback
          (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) :=
      etaleRealizationChartPullback_isFiniteLocallyFree X Z g N hNfinite V
    obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover _).mp hV
    exact etaleRealizationRestrictionOfCover_isLocallyFree X Z g N hN V 𝒰 h𝒰
  haveI : ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)),
      ((etaleModuleRealization X Z g N hN).over V).IsLocallyFree := hOver
  exact SheafOfModules.IsLocallyFree.of_coversTop (M := etaleModuleRealization X Z g N hN)
    (fun V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) => V)
    (fun Y => GrothendieckTopology.covering_of_eq_top _ (Sieve.ofObjects_id Y))

end HodgeAtoms.Stack
