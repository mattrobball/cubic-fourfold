module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_twist_generation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_total_left_pullback_qc_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
local notation "𝒪(" A ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Detect an epimorphism on any fixed homology sheaf after derived restriction
to a covering family of étale scheme charts. -/
theorem epi_homology_of_etaleSchemeCover
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {A B : DerivedCategory (SheafOfModules.{1} (ringCatSheaf 𝒪(X)))}
    (g : A ⟶ B) (n : ℤ) {I : Type*}
    (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (hg : ∀ i, Epi ((DerivedCategory.homologyFunctor _ n).map
      ((dmStackDerivedPullback (t i) hX dm(T i)).map g))) :
    Epi ((DerivedCategory.homologyFunctor _ n).map g) := by
  apply epi_of_etaleSchemeCover_modulePullback hX _ T t ht hcov
  intro i
  have hf : IsRepresentableWith (HoldsViaSome @Flat) (t i) := by
    refine ⟨(ht i).1, (ht i).2.1, ?_⟩
    intro U u
    obtain ⟨P, π, hp⟩ := (ht i).2.2 U u
    let _ := hp
    exact ⟨P, π, inferInstance⟩
  let φ := inducedEtaleRingedToposMorphism (t i) hX dm(T i)
  let F := modulePullback 𝒪(X) 𝒪(schemeStack (T i)) φ
  have hex := (modulePullback_preserves_flat _ _ φ).2
    (representableFlat_induces_ringedToposFlat _ hX dm(T i) hf)
  have : PreservesFiniteLimits F := hex.1
  have : PreservesFiniteColimits F := hex.2
  have : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  obtain ⟨e⟩ := stacks08F4TotalLeftPullbackIsoMapDerivedCategory _ _ φ F (Iso.refl _)
  obtain ⟨j, -⟩ := homology_mapDerivedCategory F n
  let k := Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ n) ≪≫ j
  have he : Epi ((ringedToposTotalLeftPullback _ _ φ ⋙ DerivedCategory.homologyFunctor _ n).map g) :=
    hg i
  have he' : Epi (k.hom.app A ≫ (DerivedCategory.homologyFunctor _ n ⋙ F).map g) := by
    rw [← k.hom.naturality]
    infer_instance
  exact epi_of_epi (k.hom.app A) ((DerivedCategory.homologyFunctor _ n ⋙ F).map g)

end HodgeAtoms.Stack
