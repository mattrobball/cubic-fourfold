module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_site_pullback_qcoh

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

/-- On an affine object `U` of the small étale site, there is an equivalence of sites, continuous
in both directions, between the slice over `U` and the small étale site of the algebraic space
underlying `U`, identifying the structure sheaves, and the descended cotangent cohomology pulled
back along it is quasi-coherent. The comparison is computed on affine étale charts of
the base changes to affine target opens. Independent model quasi-coherence on each chart
and smooth descent yield the result on the algebraic space of `U`. -/
@[blueprint "relative_dm_cotangent_affine_site_qcoh"]
theorem relativeDmCotangent_affineEtaleSite_cohomology_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (i : ℤ) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U) :
    ∃ (e : (Over U) ≌ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
      (hE : Functor.IsContinuous e.functor ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor))
      (hEInv : Functor.IsContinuous e.inverse
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
        ((etaleTopology X.toSchPseudofunctor).over U))
      (φ : ((TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)).over U) ⟶
        (e.functor.sheafPushforwardContinuous RingCat.{u + 1}
          ((etaleTopology X.toSchPseudofunctor).over U)
          (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
          (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor)))
      (_ : IsIso φ) (hadj : (SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint),
      SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor))
        ((SheafOfModules.pullback.{u + 1} φ).obj
          (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
            (RelativeDmCotangentPresentation.cotangentObject hX hS P)).over U)) := by
  -- Cycle break: do not import qcoh_space (it pulls identification_chart_complex).
  obtain ⟨C⟩ := relativeDmCotangent_affineChartComparison_exists P hX U hU
  letI := C.continuous
  letI := C.adjoint
  exact ⟨C.e, C.continuous, C.continuousInv, C.φ, C.iso, C.adjoint,
    relativeDmCotangent_affineSite_pullback_isQuasicoherent P hX hS U C i⟩

end HodgeAtoms.Stack
