module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_slice_inverse
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import StacksFrontier.CategoryTheory.Sites.CoversTopRefinement

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "𝒪(" A ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)

set_option backward.isDefEq.respectTransparency false in
/-- Finite local freeness can be tested after module pullback to a covering family
of representable étale scheme charts. -/
theorem isFiniteLocallyFree_of_etaleSchemeCover_modulePullback
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{1} (ringCatSheaf 𝒪(X))) {I : Type}
    (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (hM : ∀ i, SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack (T i)))
      ((Sheaf.modulePullback 𝒪(X) 𝒪(schemeStack (T i))
        (inducedEtaleRingedToposMorphism (t i) hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T i))))).obj M)) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(X)) M := by
  let V : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩
  have hslice (i : I) : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (𝒪(X).over (V i))) (M.over (V i)) := by
    let F := normalChartSliceModules hX (V i)
    have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX (V i)
    obtain ⟨e⟩ := etaleSchemeChartPullbackSliceIsoGeneral hX (t i) (ht i)
    have hF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack (T i)))
        (F.obj (M.over (V i))) :=
      ObjectProperty.prop_of_iso
        (P := SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack (T i))))
        (e.app M) (hM i)
    exact ObjectProperty.prop_of_iso
      (P := SheafOfModules.isFiniteLocallyFree (ringCatSheaf (𝒪(X).over (V i))))
      (F.asEquivalence.unitIso.app (M.over (V i))).symm
      (normalChartSliceModules_inverse_isFiniteLocallyFree_early hX (V i) _ hF)
  let W : ULift.{1} I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun j => V j.down
  have hw : (etaleTopology X.toSchPseudofunctor).CoversTop W :=
    Stacks.CategoryTheory.GrothendieckTopology.CoversTop.of_exists_hom
      (Y := V) hcov (fun i => ⟨ULift.up i, ⟨𝟙 (V i)⟩⟩)
  have : ∀ j, (M.over (W j)).IsLocallyFree := fun j => (hslice j.down).1
  have : ∀ j, (M.over (W j)).IsFinitePresentation := fun j => (hslice j.down).2
  exact ⟨SheafOfModules.IsLocallyFree.of_coversTop (M := M) W hw,
    SheafOfModules.IsFinitePresentation.of_coversTop M W hw⟩

end HodgeAtoms.Stack
