module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.SourceTopology
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

theorem affineObstruction_extension_dense {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base)
    (A B : Sheaf (Jet S) CommRingCat.{u+1}) :
    let G := S'.affineEtaleSource.ι ⋙ Scheme.Hom.smallEtaleBaseChange i ⋙
      schemeEtaleComparisonFunctor S ⋙ inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor => Q.object)
    Function.Bijective (fun f : A ⟶ B => G.op.whiskerLeft f.hom) := by
  intro G
  have hUH := Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective i hi
  have : (Scheme.Hom.smallEtaleBaseChange i).IsDenseSubsite S'.smallEtaleTopology
      S.smallEtaleTopology :=
    Stacks.EtaleCohomology.isDenseSubsite_of_universalHomeomorphism i
  let F : (T : Scheme.{u}) → T.Etale ⥤
      AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor := fun T =>
    schemeEtaleComparisonFunctor T ⋙ inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)
  have hdense : ∀ T : Scheme.{u}, (F T).IsDenseSubsite T.smallEtaleTopology (Jet T) := by
    intro T
    have : (schemeEtaleComparisonFunctor T).IsDenseSubsite T.smallEtaleTopology
        (schemeObjectSite (schemeStack T).toSchPseudofunctor) :=
      schemeEtaleComparison_denseSubsite T
    have : (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
          Q.object)).IsDenseSubsite (schemeObjectSite (schemeStack T).toSchPseudofunctor)
        (Jet T) :=
      schemeChartsDense (AlgSpace.ofScheme.obj T)
    exact Stacks.CategoryTheory.Functor.isDenseSubsite_comp T.smallEtaleTopology
      (schemeObjectSite (schemeStack T).toSchPseudofunctor) (Jet T)
      (schemeEtaleComparisonFunctor T)
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
        Q.object))
  have : (F S).IsDenseSubsite S.smallEtaleTopology (Jet S) := hdense S
  have : (Scheme.Hom.smallEtaleBaseChange i ⋙ F S).IsDenseSubsite
      S'.smallEtaleTopology (Jet S) :=
    Stacks.CategoryTheory.Functor.isDenseSubsite_comp S'.smallEtaleTopology
      S.smallEtaleTopology (Jet S) (Scheme.Hom.smallEtaleBaseChange i) (F S)
  have : G.IsDenseSubsite S'.affineEtaleSourceTopology (Jet S) :=
    Stacks.CategoryTheory.Functor.isDenseSubsite_comp S'.affineEtaleSourceTopology
      S'.smallEtaleTopology (Jet S) S'.affineEtaleSource.ι (Scheme.Hom.smallEtaleBaseChange i ⋙ F S)
  let H := G.sheafPushforwardContinuous CommRingCat.{u+1} S'.affineEtaleSourceTopology (Jet S)
  have : H.IsEquivalence := by unfold H; infer_instance
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (sheafToPresheaf S'.affineEtaleSourceTopology CommRingCat.{u+1})).map_bijective
      (H.obj A) (H.obj B)).comp ((Functor.FullyFaithful.ofFullyFaithful H).map_bijective A B)

end HodgeAtoms.Stack
