module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.trivialDualPullbackIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundle_section_eq_of_quotient
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeSection_eq
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeTautologicalIncl_pullback_dual
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.schemeDegreeOneQuotient_universalQuotient
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.helpers_2
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_rank_one_isIso
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_eHom
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotOf_transport_helper

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

theorem projectiveCompletionGraphQuotOf_eq
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x) :
    projectiveCompletionGraphQuotOf X hX E hE x eHom =
      (Scheme.Modules.pullbackId x.base).hom.app _ ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
            (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE)
            x).inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (biprod.lift eHom
            (𝟙 ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base))) :
            (InvertibleSheaf.toFiniteLocallyFree x.base).obj
                (InvertibleSheaf.trivial x.base) ⟶
              E.pullback x ⊞ (InvertibleSheaf.toFiniteLocallyFree x.base).obj
                (InvertibleSheaf.trivial x.base)).op).hom := by rfl
theorem projectiveCompletionSectionOfQuot_eq
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (hq : Epi (projectiveCompletionGraphQuotOf X hX E hE x eHom)) :
    projectiveCompletionSectionOfQuot X hX E hE x eHom hq =
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ x.base
          (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
            (InvertibleSheaf.trivial x.base))).obj
          (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
            (InvertibleSheaf.trivial x.base))).property)
        (projectiveBundleπ_trivialDual_isIso x.base) ≫
      @Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base)
        (dualQuasicoherent (projectiveBundleTestModule hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).obj
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
          (InvertibleSheaf.trivial x.base))).obj
        (dualQuasicoherent (projectiveBundleTestModule hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
          (InvertibleSheaf.trivial x.base))).property
        (projectiveCompletionGraphQuotOf X hX E hE x eHom) hq := by rfl

end ProjectiveCompletionData

end HodgeAtoms.Stack
