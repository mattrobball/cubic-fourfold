module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_h1_vanishing
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "𝒪(" A ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf 𝒪(A))

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of module maps can be tested after pullback to an étale cover by schemes. -/
theorem forgettingCartier_etale_ext
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X)} (f g : M ⟶ N) {I : Type*}
    (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (h : ∀ i, (dmModulePullback (t i) hX dm(T i)).map f =
      (dmModulePullback (t i) hX dm(T i)).map g) : f = g := by
  refine Stacks.SheafOfModules.hom_ext_of_coversTop hcov (fun i => ?_)
  let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩
  obtain ⟨e⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hX (t i) (ht i)
  let F := normalChartSliceModules hX V
  have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX V
  have he (k : M ⟶ N) : e.inv.app M ≫ (dmModulePullback (t i) hX dm(T i)).map k ≫
      e.hom.app N = F.map (k.over V) := by
    refine (congrArg (e.inv.app M ≫ ·) (e.hom.naturality k)).trans ?_
    simp
    rfl
  apply F.map_injective
  change F.map (f.over V) = F.map (g.over V)
  rw [← he, ← he, h i]

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity descends along a covering family of étale charts. -/
theorem forgettingCartier_etale_mono
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X)} (g : M ⟶ N) {I : Type*}
    (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (h : ∀ i, Mono ((dmModulePullback (t i) hX dm(T i)).map g)) : Mono g := by
  constructor
  intro P a b hab
  apply forgettingCartier_etale_ext hX a b T t ht hcov
  intro i
  rw [← cancel_mono ((dmModulePullback (t i) hX dm(T i)).map g),
    ← Functor.map_comp, ← Functor.map_comp, hab]

end HodgeAtoms.Stack
