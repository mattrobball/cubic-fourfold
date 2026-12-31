module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "Oₑ" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "Modₑ" X:arg => SheafOfModules.{1} (ringCatSheaf (Oₑ X))

/-- The derived pullback of a representable étale stack map is induced
by the exact pullback of module sheaves. -/
theorem dmDerivedPullback_of_etale {X Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Y X) (hx : IsDeligneMumford X) (hy : IsDeligneMumford Y)
    [HasDerivedCategory.{1} (Modₑ X)] [HasDerivedCategory.{1} (Modₑ Y)]
    (he : IsRepresentableWith (HoldsViaSome @Etale) f) :
    let F := Sheaf.modulePullback.{1} (Oₑ X) (Oₑ Y) (inducedEtaleRingedToposMorphism f hx hy)
    letI := modulePullback_additive (Oₑ X) (Oₑ Y) (inducedEtaleRingedToposMorphism f hx hy)
    letI := (etaleModulePullback_exact_and_kInjective f hx hy he).1
    letI := (etaleModulePullback_exact_and_kInjective f hx hy he).2.1
    Nonempty (F.mapDerivedCategory ≅ dmStackDerivedPullback f hx hy) := by
  have := modulePullback_additive (Oₑ X) (Oₑ Y) (inducedEtaleRingedToposMorphism f hx hy)
  have := (etaleModulePullback_exact_and_kInjective f hx hy he).1
  have := (etaleModulePullback_exact_and_kInjective f hx hy he).2.1
  dsimp only
  rw [dmStackDerivedPullback_eq]
  have hs := Sheaf.ringedToposTotalLeftPullback_structures (Oₑ X) (Oₑ Y)
    (inducedEtaleRingedToposMorphism f hx hy)
  obtain ⟨hiso, _⟩ := hs.2.2
  exact ⟨@asIso _ _ _ _ _ hiso⟩

/-- A complex represents a given derived object if it does so on every
member of a disjoint Zariski open cover of the scheme. -/
theorem dmDerivedIso_of_disjointOpenCover {Y : Scheme.{0}}
    (hY : IsDeligneMumford (schemeStack Y)) {I : Type} (V : I → Y.Opens)
    (hc : ∀ y : Y, ∃ i, y ∈ V i) (hd : ∀ i j, i ≠ j → ∀ y : Y, y ∈ V i → y ∈ V j → False)
    (hv : ∀ i, IsDeligneMumford (schemeStack (V i).toScheme))
    [HasDerivedCategory.{1} (Modₑ (schemeStack Y))]
    [∀ i, HasDerivedCategory.{1} (Modₑ (schemeStack (V i).toScheme))]
    (P : CochainComplex (Modₑ (schemeStack Y)) ℤ) (Z : DerivedCategory (Modₑ (schemeStack Y)))
    (h : ∀ i, let L := dmStackDerivedPullback (HodgeAtoms.schemeStackMap (V i).ι) hY (hv i)
      Nonempty (L.obj Z ≅ L.obj (DerivedCategory.Q.obj P))) :
    Nonempty (Z ≅ DerivedCategory.Q.obj P) := by
  let f : ∀ i, StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y) :=
    fun i => HodgeAtoms.schemeStackMap (V i).ι
  have he : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i) :=
    fun i => schemeStackMap_representableEtale (V i).ι
  let F := fun i => Sheaf.modulePullback.{1} (Oₑ (schemeStack Y))
    (Oₑ (schemeStack (V i).toScheme)) (inducedEtaleRingedToposMorphism (f i) hY (hv i))
  have : ∀ i, (F i).Additive := fun i =>
    modulePullback_additive _ _ (inducedEtaleRingedToposMorphism (f i) hY (hv i))
  have : ∀ i, PreservesFiniteLimits (F i) := fun i =>
    (etaleModulePullback_exact_and_kInjective (f i) hY (hv i) (he i)).1
  have : ∀ i, PreservesFiniteColimits (F i) := fun i =>
    (etaleModulePullback_exact_and_kInjective (f i) hY (hv i) (he i)).2.1
  have : TauCeti.HasKInjectiveResolutions (Modₑ (schemeStack Y)) :=
    ⟨fun K => unbounded_k_injective_replacement _ _ _ K⟩
  refine exists_iso_of_jointlyFullyFaithful F
    (modulePullback_bijective_disjointOpenCover hY V hc hd hv)
    (fun i K _ => (etaleModulePullback_exact_and_kInjective (f i) hY (hv i) (he i)).2.2 K)
    P Z ?_
  intro i
  obtain ⟨e⟩ := dmDerivedPullback_of_etale (f i) hY (hv i) (he i)
  obtain ⟨t⟩ := h i
  exact ⟨e.app _ ≪≫ t.symm ≪≫ (e.app _).symm⟩

end HodgeAtoms.Stack
