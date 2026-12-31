module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_pullback_chart_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.ringedToposChartSliceFactorizationSection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.FiniteDisjointSections
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource
import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.Coverings
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalCharacterization
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.AlgebraicGeometry.Sites.Proetale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesToposPullback
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits


public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Bicategory MonoidalCategory Matrix
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Restriction of scalars commutes with restriction to a slice site: the restriction of
the scalar-restricted module is the scalar-restricted slice. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.projectiveBundleTestEtalePullback_restrictScalars_overIso"]
private theorem projectiveBundleTestEtalePullback_restrictScalars_overIso
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}}
    (eR : R₁ ≅ R₂) (A : SheafOfModules.{u + 1} R₂) (X : C) :
    Nonempty ((SheafOfModules.restrictScalars.{u + 1}
        ((J.overPullback RingCat.{u + 1} X).map eR.hom)).obj (A.over X) ≅
      ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).over X) := by
  refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso ?_⟩
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · exact CategoryTheory.eqToIso rfl
  · intro V W g
    rfl

/-- A free module over one side of a ring-sheaf isomorphism is isomorphic to the
scalar-restricted free module over the other side, with the same generator index. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.projectiveBundleTestEtalePullback_restrictScalars_freeIso"]
private theorem projectiveBundleTestEtalePullback_restrictScalars_freeIso
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}}
    (eR : R₁ ≅ R₂) (X : C) (I : Type (u + 1)) :
    Nonempty (SheafOfModules.free (R := (J.overPullback RingCat.{u + 1} X).obj R₁) I ≅
      (SheafOfModules.restrictScalars.{u + 1}
        ((J.overPullback RingCat.{u + 1} X).map eR.hom)).obj
        (SheafOfModules.free (R := (J.overPullback RingCat.{u + 1} X).obj R₂) I)) := by
  let e := (J.overPullback RingCat.{u + 1} X).mapIso eR
  have : (SheafOfModules.restrictScalars.{u + 1}
      ((J.overPullback RingCat.{u + 1} X).map eR.hom)).IsEquivalence :=
    (sheafRestrictEquiv e).isEquivalence_functor
  refine ⟨SheafOfModules.mapFreeIso (SheafOfModules.restrictScalars.{u + 1}
    ((J.overPullback RingCat.{u + 1} X).map eR.hom)) I ?_⟩
  let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over X))
    (S := (J.overPullback RingCat.{u + 1} X).obj R₁)
    (R := (J.overPullback RingCat.{u + 1} X).obj R₂)
    ((J.overPullback RingCat.{u + 1} X).map eR.hom)
  exact (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (ModuleCat.restrictScalarsIsoOfEquiv
        (ringEquivAt ((sheafToPresheaf (J.over X) RingCat).mapIso e) V)).symm)
      (by intro V W g; exact f.val.naturality g))

/-- Restriction of scalars along an isomorphism of ring sheaves transports locally free
generator data, with the same index types up to equivalence. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.projectiveBundleTestEtalePullback_restrictScalarsTransport"]
private theorem projectiveBundleTestEtalePullback_restrictScalarsTransport
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u + 1}}
    (eR : R₁ ≅ R₂) (A : SheafOfModules.{u + 1} R₂)
    (q : A.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData) :
    ∃ q' : ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∃ eI : q'.I ≃ q.I,
        (∀ i, q'.X i = q.X (eI i)) ∧
        ∀ i, Nonempty ((q'.generators i).I ≃ (q.generators (eI i)).I) := by
  let q' : ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj A).LocalGeneratorsData.{u + 1} := {
    I := q.I
    X := q.X
    coversTop := q.coversTop
    generators := fun i =>
      (SheafOfModules.free.generatingSections
        (R := (J.overPullback RingCat.{u + 1} (q.X i)).obj R₁) ((q.generators i).I)).equivOfIso
        ((Classical.choice
          (projectiveBundleTestEtalePullback_restrictScalars_freeIso eR (q.X i)
            ((q.generators i).I))) ≪≫
         (SheafOfModules.restrictScalars.{u + 1}
           ((J.overPullback RingCat.{u + 1} (q.X i)).map eR.hom)).mapIso
           (asIso (q.generators i).π) ≪≫
         (Classical.choice
          (projectiveBundleTestEtalePullback_restrictScalars_overIso eR A (q.X i)))) }
  have hq' : q'.IsLocallyFreeData := by
    constructor
    intro _i
    infer_instance
  exact ⟨q', hq', Equiv.refl q.I, fun _ => rfl, fun i => ⟨Equiv.refl _⟩⟩

/-- An isomorphism of sheaves of modules transports locally free generator data, with the same
index types. -/
private theorem projectiveBundleTestEtalePullback_moduleIsoTransport
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R} (e : A ≅ B)
    (q : A.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData) :
    ∃ q' : B.LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∃ eI : q'.I ≃ q.I,
        (∀ i, q'.X i = q.X (eI i)) ∧
        ∀ i, Nonempty ((q'.generators i).I ≃ (q.generators (eI i)).I) := by
  have := hq
  let q' : B.LocalGeneratorsData.{u + 1} :=
    q.ofIsIso (J := J) (R := R) e.hom
  let eI : q'.I ≃ q.I := Equiv.cast (q.ofIsIso_I e.hom)
  have hX : ∀ i, q'.X i = q.X (eI i) :=
    fun i => congrFun (q.ofIsIso_X e.hom) i
  refine ⟨q', inferInstance, eI, hX, fun i => ⟨Equiv.cast ?_⟩⟩
  change ((q.ofIsIso e.hom).generators i).I =
    (q.generators ((q.ofIsIso_I e.hom).mp i)).I
  rw [q.ofIsIso_generators e.hom i]
  have cast_I (U V : C) (h : U = V) (G : (B.over U).GeneratingSections) :
      (cast (congrArg (fun X => (B.over X).GeneratingSections) h) G).I = G.I := by
    cases h
    rfl
  rw [cast_I _ _ (congrFun (q.ofIsIso_X e.hom) i).symm,
    SheafOfModules.GeneratingSections.ofEpi_I]

/-- Per-chart transport: for one index `i`, over any chart of the source stack carrying a
single section of the inverse image of the sheafified representable of `q.X i`, the module
pullback slice admits generating sections with isomorphism map and the same generator
index type. -/
private theorem projectiveBundleTestEtalePullback_pullbackTransport_slice
    {Y' : StackInGroupoids.{u}} (hY' : IsDeligneMumford Y')
    (x : StackInGroupoids.Hom Y' Y)
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (q : A.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData)
    (i : q.I)
    {W : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor}
    (p : ((inducedEtaleGeometricMorphism x hY hY').L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj (q.X i)))).obj.obj (op W)) :
    ∃ G : (((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hY
        hY')).obj A).over W).GeneratingSections,
      IsIso G.π ∧ Nonempty (G.I ≃ (q.generators i).I) := by
  obtain ⟨ψ, eψ⟩ :=
    ringedToposChartSliceFactorizationFromSection
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY hY') (q.X i) W p
  obtain ⟨e⟩ := eψ A
  let F₀ := CategoryTheory.Sheaf.modulePullback.{u + 1}
    ((structureSheafCommRing Y.toSchPseudofunctor).over (q.X i))
    ((structureSheafCommRing Y'.toSchPseudofunctor).over W) ψ
  let _ : F₀.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal.{u + 1} _ _ ψ
  let η : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y'.toSchPseudofunctor)).over W) ≅
    F₀.obj (SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)).over (q.X i))) :=
    CategoryTheory.Functor.Monoidal.εIso F₀
  let F : SheafOfModules.{u + 1} ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)).over (q.X i)) ⥤
    SheafOfModules.{u + 1} ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y'.toSchPseudofunctor)).over W) := F₀
  have : PreservesColimitsOfSize.{u + 1, u + 1} F :=
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ ψ).leftAdjoint_preservesColimits
  have := hq.isIso i
  let G := (q.generators i).mapIso F η e
  refine ⟨G, ?_, ?_⟩
  · exact SheafOfModules.GeneratingSections.isIso_mapIso_π (q.generators i) F η e
  · exact ⟨Equiv.cast (SheafOfModules.GeneratingSections.mapIso_I (q.generators i) F η e)⟩

/-- The module pullback along the induced étale ringed-topos morphism transports finite
locally free generator data over a refinement, with the same generator index types along
the refinement. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.projectiveBundleTestEtalePullback_pullbackTransport"]
private theorem projectiveBundleTestEtalePullback_pullbackTransport
    {Y' : StackInGroupoids.{u}} (hY' : IsDeligneMumford Y')
    (x : StackInGroupoids.Hom Y' Y)
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (q : A.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData)
    (hqfin : ∀ i, Finite (q.generators i).I) :
    ∃ q' : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hY
        hY')).obj A).LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∃ eI : q'.I → q.I,
        ∃ p : ∀ i, ((inducedEtaleGeometricMorphism x hY hY').L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj (q.X (eI i))))).obj.obj (op (q'.X i)),
        ∀ i, Nonempty ((q'.generators i).I ≃ (q.generators (eI i)).I) := by
  obtain ⟨f, -, -, hA, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_locallyFreeData_of_isLocallyFreeOnSite
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing Y'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY hY') A q hq hqfin
  exact hTrans (Stacks.AlgebraicGeometry.RingedToposHom.isLocallyFreeOnSite_pullbackModules f A hA)

/-- Pullback along a test-scheme morphism preserves rank-r local frames on the small étale site. -/
@[blueprint "stack_projective_bundle_test_module_native_pullback_rank_local_frames"]
private theorem projectiveBundleTestEtalePullback_localFrames
    (q : F.LocalGeneratorsData.{u + 1}) (hq : q.IsLocallyFreeData)
    (hqfin : ∀ i, Finite (q.generators i).I)
    {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    ∃ q' : ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj
        (projectiveBundleTestEtalePullback hY F x)).LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∃ eI : q'.I → q.I,
        ∃ p : ∀ j, ((inducedEtaleGeometricMorphism x hY
            (schemeStack_isDeligneMumford T)).L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj (q.X (eI j))))).obj.obj (op (q'.X j)),
        ∀ i, Nonempty ((q'.generators i).I ≃ (q.generators (eI i)).I) := by
  obtain ⟨q₁, hq₁, e₀₁, hX₁, g₁⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport
      (structureSheafComparison Y) F q hq
  have hq₁fin : ∀ i, Finite (q₁.generators i).I := fun i => by
    haveI : Finite (q.generators (e₀₁ i)).I := hqfin (e₀₁ i)
    exact Finite.of_equiv _ (Classical.choice (g₁ i)).symm
  obtain ⟨q₂, hq₂, e₁₂, p₂, g₂⟩ :=
    projectiveBundleTestEtalePullback_pullbackTransport hY
      (schemeStack_isDeligneMumford T) x _ q₁ hq₁ hq₁fin
  obtain ⟨q₃, hq₃, e₂₃, hX₃, g₃⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport
      (structureSheafComparison (schemeStack T)).symm _ q₂ hq₂
  obtain ⟨q₄, hq₄, e₃₄, hX₄, g₄⟩ :=
    projectiveBundleTestEtalePullback_moduleIsoTransport
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).mapIso
        (projectiveBundleTestEtalePullbackIso hY F x).symm) q₃ hq₃
  refine ⟨q₄, hq₄, e₀₁.toFun ∘ e₁₂ ∘ e₂₃.toFun ∘ e₃₄.toFun, ?_, fun j => ?_⟩
  · intro j
    have hchart : q₄.X j = q₂.X (e₂₃ (e₃₄ j)) := (hX₄ j).trans (hX₃ (e₃₄ j))
    have hindex : q₁.X (e₁₂ (e₂₃.toFun (e₃₄.toFun j))) =
        q.X (e₀₁.toFun (e₁₂ (e₂₃.toFun (e₃₄.toFun j)))) :=
      hX₁ (e₁₂ (e₂₃ (e₃₄ j)))
    simp only [Function.comp_apply]
    rw [hchart, ← hindex]
    exact p₂ (e₂₃ (e₃₄ j))
  · obtain ⟨a⟩ := g₄ j
    obtain ⟨b⟩ := g₃ (e₃₄ j)
    obtain ⟨c⟩ := g₂ (e₂₃ (e₃₄ j))
    obtain ⟨d⟩ := g₁ (e₁₂ (e₂₃ (e₃₄ j)))
    exact ⟨a.trans (b.trans (c.trans d))⟩

/-- Composition of index-set equivalences: if each type in family `A` is equivalent to
`Fin r` and each type in family `B` is equivalent to the corresponding `A` type along
`eI`, then each `B` type is equivalent to `Fin r` by `Equiv.trans`. -/
@[blueprint "stack_projective_bundle_test_module_native_pullback_rank_index_transfer"]
private theorem projectiveBundleTestEtalePullback_frameIndexTransfer
    {I J : Type*} (eI : J ≃ I) {A : I → Type*} {B : J → Type*} (r : ℕ)
    (hRank : ∀ i, Nonempty (A i ≃ Fin r))
    (hIndex : ∀ j, Nonempty (B j ≃ A (eI j))) :
    ∀ j, Nonempty (B j ≃ Fin r) := by
  intro j
  obtain ⟨e₁⟩ := hIndex j
  obtain ⟨e₂⟩ := hRank (eI j)
  exact ⟨e₁.trans e₂⟩

@[blueprint "stack_projective_bundle_test_module_native_pullback_rank"]
private theorem projectiveBundleTestEtalePullback_hasRank (r : ℕ)
    (hF : EtaleModuleHasRank F r) {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj
        (projectiveBundleTestEtalePullback hY F x)) r := by
  obtain ⟨q, hq, hRank⟩ := hF.exists_frames
  obtain ⟨q₁, hq₁, e₀₁, -, g₁⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport
      (structureSheafComparison Y) F q hq
  have hRank₁ := projectiveBundleTestEtalePullback_frameIndexTransfer e₀₁ r hRank g₁
  obtain ⟨f, -, -, hAfin, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)) _ q₁ hq₁ r hRank₁
  obtain ⟨q₂, hq₂, hRank₂⟩ := hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f _ hAfin)
  obtain ⟨q₃, hq₃, e₂₃, -, g₃⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport
      (structureSheafComparison (schemeStack T)).symm _ q₂ hq₂
  have hRank₃ := projectiveBundleTestEtalePullback_frameIndexTransfer e₂₃ r hRank₂ g₃
  obtain ⟨q₄, hq₄, e₃₄, -, g₄⟩ :=
    projectiveBundleTestEtalePullback_moduleIsoTransport
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).mapIso
        (projectiveBundleTestEtalePullbackIso hY F x).symm) q₃ hq₃
  exact EtaleModuleHasRank.intro q₄ hq₄
    (projectiveBundleTestEtalePullback_frameIndexTransfer e₃₄ r hRank₃ g₄)

/-- Under the rank hypothesis, the ordinary small étale test pullback is finite locally free:
the rank-r frames of `F` pull back along `x` to rank-r frames of the test pullback. -/
@[blueprint "projective_bundle_test_etale_pullback_isFiniteLocallyFree"]
theorem projectiveBundleTestEtalePullback_isFiniteLocallyFree {r : ℕ}
    (hF : EtaleModuleHasRank F r) {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (projectiveBundleTestEtalePullback hY F x) := by
  obtain ⟨q, hq, hRank⟩ := hF.exists_frames
  obtain ⟨q₁, hq₁, e₀₁, -, g₁⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport
      (structureSheafComparison Y) F q hq
  have hRank₁ := projectiveBundleTestEtalePullback_frameIndexTransfer e₀₁ r hRank g₁
  obtain ⟨f, -, -, hAfin, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)) _ q₁ hq₁ r hRank₁
  obtain ⟨q₂, hq₂, hRank₂⟩ := hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f _ hAfin)
  obtain ⟨q₄, hq₄, e₃₄, -, g₄⟩ :=
    projectiveBundleTestEtalePullback_moduleIsoTransport
      (projectiveBundleTestEtalePullbackIso hY F x).symm q₂ hq₂
  haveI := hq₄
  haveI : ∀ Y : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack T).toSchPseudofunctor).over Y)
        AddCommGrpCat.{u + 1} :=
    fun Y => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : q₄.IsFiniteType :=
    ⟨fun i => ⟨Finite.of_equiv _
      (Classical.choice
        (projectiveBundleTestEtalePullback_frameIndexTransfer e₃₄ r hRank₂ g₄ i)).symm⟩⟩
  exact ⟨q₄.isLocallyFree, q₄.isFinitePresentation⟩

private theorem isFiniteLocallyFree_spec_of_mem_fpqcTopology {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] (S : Sieve (Spec R))
    (hS : S ∈ Scheme.fpqcTopology (Spec R))
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ Spec R), S f →
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree (Spec R) M := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨Q, hQ, hle⟩ := hS
  obtain ⟨𝒰, hqc, rfl⟩ := (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.mp hQ)
  have : IsZariskiLocalAtSource @AlgebraicGeometry.Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsLeft @AlgebraicGeometry.Flat.{u} @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, a, hfin, _⟩ := QuasiCompactCover.exists_hom 𝒰
  have hV (i : 𝒱.cover.I₀) : Scheme.Modules.isFiniteLocallyFree (𝒱.cover.X i)
      ((Scheme.Modules.pullback (𝒱.cover.f i)).obj M) := by
    have hpull : Scheme.Modules.isFiniteLocallyFree (𝒰.X (a.s₀ i))
        ((Scheme.Modules.pullback (𝒰.f (a.s₀ i))).obj M) :=
      h _ (hle _ _ (Presieve.ofArrows.mk (a.s₀ i)))
    have hcomp : Scheme.Modules.isFiniteLocallyFree (𝒱.cover.X i)
        ((Scheme.Modules.pullback (a.h₀ i)).obj
          ((Scheme.Modules.pullback (𝒰.f (a.s₀ i))).obj M)) := by
      have : ((Scheme.Modules.pullback (𝒰.f (a.s₀ i))).obj M).IsLocallyFree := hpull.1
      have : ((Scheme.Modules.pullback (𝒰.f (a.s₀ i))).obj M).IsFinitePresentation := hpull.2
      exact ⟨Scheme.Modules.isLocallyFree_pullback _ _,
        Scheme.Modules.isFinitePresentation_pullback _ _⟩
    exact (Scheme.Modules.isFiniteLocallyFree (𝒱.cover.X i)).prop_of_iso
      ((Scheme.Modules.pullbackComp (a.h₀ i) (𝒰.f (a.s₀ i))).app M ≪≫
        (Scheme.Modules.pullbackCongr (a.w₀ i)).app M) hcomp
  have : Finite 𝒱.cover.I₀ := hfin
  let _ : Fintype 𝒱.cover.I₀ := Fintype.ofFinite _
  let k := (Fintype.equivFin 𝒱.cover.I₀).symm
  let 𝒲 := 𝒱.cover.reindex k
  have hWfinite : Finite 𝒲.I₀ := inferInstanceAs (Finite (Fin (Fintype.card 𝒱.cover.I₀)))
  obtain ⟨A, φ, e, hflat, hsurj, hφ⟩ :=
    Scheme.Cover.exists_specMap_sigma 𝒲
      (fun _ ↦ inferInstanceAs (IsAffine (Spec _))) hWfinite
  have hσ : Scheme.Modules.isFiniteLocallyFree (∐ 𝒲.X)
      ((Scheme.Modules.pullback (Limits.Sigma.desc 𝒲.f)).obj M) := by
    apply (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback (sigmaOpenCover 𝒲.X) _).2
    intro i
    exact (Scheme.Modules.isFiniteLocallyFree (𝒲.X i)).prop_of_iso
      (((Scheme.Modules.pullbackComp (Sigma.ι 𝒲.X i) (Limits.Sigma.desc 𝒲.f)).app M ≪≫
        (Scheme.Modules.pullbackCongr (Sigma.ι_comp_desc 𝒲.f i)).app M).symm) (hV (k i))
  refine isFiniteLocallyFree_of_pullback_specMap φ
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨hflat, hsurj⟩) M ?_
  have hpullE : Scheme.Modules.isFiniteLocallyFree (Spec A)
      ((Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback (Limits.Sigma.desc 𝒲.f)).obj M)) := by
    have : ((Scheme.Modules.pullback (Limits.Sigma.desc 𝒲.f)).obj M).IsLocallyFree := hσ.1
    have : ((Scheme.Modules.pullback (Limits.Sigma.desc 𝒲.f)).obj M).IsFinitePresentation := hσ.2
    exact ⟨Scheme.Modules.isLocallyFree_pullback _ _,
      Scheme.Modules.isFinitePresentation_pullback _ _⟩
  exact (Scheme.Modules.isFiniteLocallyFree (Spec A)).prop_of_iso
    ((Scheme.Modules.pullbackComp e.hom (Limits.Sigma.desc 𝒲.f)).app M ≪≫
      (Scheme.Modules.pullbackCongr hφ.symm).app M) hpullE

private theorem isFiniteLocallyFree_of_mem_fpqcTopology {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  have hAffine {Y : Scheme.{u}} (f : Y ⟶ X) (hY : ∃ R : CommRingCat.{u}, Y = Spec R) :
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M) := by
    obtain ⟨R, rfl⟩ := hY
    refine isFiniteLocallyFree_spec_of_mem_fpqcTopology _ _ (Scheme.fpqcTopology.pullback_stable f hS)
      (fun {_} g hg ↦ ?_)
    exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
      ((Scheme.Modules.pullbackComp g f).app M).symm (h _ hg)
  exact (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover M).2 fun i ↦
    hAffine (X.affineCover.f i) (X.exists_spec_affineCover_X i)

private theorem isFiniteLocallyFree_of_forall_pullback_of_mem_fpqcTopology {ι : Type u}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (M : X.Modules)
    [M.IsQuasicoherent]
    (h : ∀ i, Scheme.Modules.isFiniteLocallyFree (Y i) ((Scheme.Modules.pullback (f i)).obj M)) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  refine isFiniteLocallyFree_of_mem_fpqcTopology M hf fun Z g hg ↦ ?_
  have hi := h (Sieve.ofArrows.i hg)
  have hcomp : Scheme.Modules.isFiniteLocallyFree Z
      ((Scheme.Modules.pullback (Sieve.ofArrows.h hg)).obj
        ((Scheme.Modules.pullback (f (Sieve.ofArrows.i hg))).obj M)) := by
    have : ((Scheme.Modules.pullback (f (Sieve.ofArrows.i hg))).obj M).IsLocallyFree := hi.1
    have : ((Scheme.Modules.pullback (f (Sieve.ofArrows.i hg))).obj M).IsFinitePresentation := hi.2
    exact ⟨Scheme.Modules.isLocallyFree_pullback _ _,
      Scheme.Modules.isFinitePresentation_pullback _ _⟩
  exact (Scheme.Modules.isFiniteLocallyFree Z).prop_of_iso
    ((Scheme.Modules.pullbackComp (Sieve.ofArrows.h hg) (f (Sieve.ofArrows.i hg))).app M ≪≫
      (Scheme.Modules.pullbackCongr (Sieve.ofArrows.fac hg)).app M) hcomp

private theorem etaleTopology_has_pointwise_scheme_lift
    (X : SchPseudofunctor.{u}) {U : AlgebraicSpaceEtaleObject X} {S : Sieve U}
    (hS : S ∈ etaleTopology X U) :
    ∀ x : Points U.V.obj,
      ∃ (Q : AlgebraicSpaceEtaleObject X) (g : Q ⟶ U),
        Q.V.obj.IsRepresentable ∧ IsEtaleSpaceHom (EtaleSiteHom.φ g) ∧ S g ∧
        ∃ y : Points Q.V.obj, Points.map (EtaleSiteHom.φ g).hom y = x := by
  induction hS with
  | of V R hR =>
    intro x
    obtain ⟨Q, g, hrep, het, hmem, hsurj⟩ := etaleSite_pullback_refineBySchemes X (𝟙 V) R hR
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨Q i, g i, hrep i, het i, ?_, y, hy⟩
    have hm := hmem i
    rwa [Sieve.pullback_id] at hm
  | top V =>
    intro x
    obtain ⟨S_sch, a, ha⟩ := V.V.property.exists_etaleAtlas
    let a' : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_sch ⟶ V.V := ⟨a⟩
    have haet : IsEtaleSpaceHom a' := isEtaleSpaceHom_of_etaleAtlas a' ha
    let Q : AlgebraicSpaceEtaleObject X :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_sch
        v := (HodgeAtoms.Stack.ofPresheafHom a).vcomp V.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 haet) V.isEtale }
    let g : Q ⟶ V := (⟨a', Iso.refl _⟩ : EtaleSiteHom Q V)
    obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback (IsPullback.id_horiz (𝟙 V.V.obj)) ha x x rfl
    refine ⟨Q, g, ?_, haet, trivial, q, ?_⟩
    · change (yoneda.obj S_sch).IsRepresentable
      infer_instance
    · exact (congrArg (fun m => Points.map m q) (Category.comp_id a)).symm.trans hq
  | pullback V S _ W f ih =>
    intro x
    obtain ⟨Q, g, _, hget, hSg, y, hy⟩ := ih (Points.map (EtaleSiteHom.φ f).hom x)
    obtain ⟨S_sch, a, b, hab, haet, hsurj⟩ :=
      exists_scheme_refinement_of_etale (EtaleSiteHom.φ f) (EtaleSiteHom.φ g) hget
    let P : AlgebraicSpaceEtaleObject X :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_sch
        v := (HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp W.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 haet) W.isEtale }
    let a' : P ⟶ W := (⟨a, Iso.refl _⟩ : EtaleSiteHom P W)
    obtain ⟨h, hh⟩ := etaleSiteHom_exists_lift (a' ≫ f) g b hab.symm
    obtain ⟨q, hq⟩ := hsurj x y hy.symm
    refine ⟨P, a', ?_, haet, ?_, q, hq⟩
    · change (yoneda.obj S_sch).IsRepresentable
      infer_instance
    · change S (a' ≫ f)
      rw [← hh]
      exact S.downward_closed hSg h
  | transitive V S R _ _ ihS ihR =>
    intro x
    obtain ⟨Q, g, _, hget, hSg, y, hy⟩ := ihS x
    obtain ⟨P, k, hrep, hket, hRk, z, hz⟩ := ihR hSg y
    refine ⟨P, k ≫ g, hrep, isEtaleSpaceHom_comp _ _ hket hget, hRk, z, ?_⟩
    change Points.map ((EtaleSiteHom.φ k).hom ≫ (EtaleSiteHom.φ g).hom) z = x
    rw [pointsMap_comp, hz, hy]

private theorem isSpecOfField_subsingleton {X : Scheme.{u}} (hX : IsSpecOfField X) :
    Subsingleton X := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hX
  let _ : Field K := hK.toField
  let e' : X ≅ Spec (CommRingCat.of K) := e
  constructor
  intro x₁ x₂
  have h1 : e'.inv (e'.hom x₁) = x₁ := by
    have h := congrArg (fun (φ : X ⟶ X) => φ x₁) e'.hom_inv_id
    rw [Scheme.Hom.comp_apply] at h
    exact h
  have h2 : e'.inv (e'.hom x₂) = x₂ := by
    have h := congrArg (fun (φ : X ⟶ X) => φ x₂) e'.hom_inv_id
    rw [Scheme.Hom.comp_apply] at h
    exact h
  have heq : e'.hom x₁ = e'.hom x₂ := by
    apply PrimeSpectrum.ext
    have p1 : (e'.hom x₁).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (e'.hom x₁).isPrime.ne_top
    have p2 : (e'.hom x₂).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (e'.hom x₂).isPrime.ne_top
    exact p1.trans p2.symm
  rw [← h1, ← h2, heq]

private theorem isSpecOfField_nonempty {X : Scheme.{u}} (hX : IsSpecOfField X) :
    Nonempty X := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hX
  let _ : Field K := hK.toField
  let e' : X ≅ Spec (CommRingCat.of K) := e
  exact ⟨e'.inv ⟨⊥, ⟨by simp, fun {x y} h => by simpa [mul_eq_zero] using h⟩⟩⟩

def pointOfYoneda {T : Scheme.{u}} : Points (yoneda.obj T) → T :=
  Points.lift
    (fun a =>
      let K := a.isSpecOfField.choose
      let _ : Field K := a.isSpecOfField.choose_spec.1.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := a.isSpecOfField.choose_spec.2.some
      let ax : a.S ⟶ T := a.x
      ax (e.inv ⟨⊥, ⟨by simp, fun {x y} h => by simpa [mul_eq_zero] using h⟩⟩))
    (by
      intro a b ⟨L, hL, i, j, h⟩
      obtain ⟨l⟩ := isSpecOfField_nonempty hL
      let ax : a.S ⟶ T := a.x
      let bx : b.S ⟶ T := b.x
      have hEq : i ≫ ax = j ≫ bx := h
      have h1 : ax (i l) = bx (j l) := by
        have h' := congrArg (fun (φ : L ⟶ T) => φ l) hEq
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h'
        exact h'
      dsimp only
      refine (congrArg ax ((isSpecOfField_subsingleton a.isSpecOfField).elim _ (i l))).trans ?_
      exact h1.trans (congrArg bx ((isSpecOfField_subsingleton b.isSpecOfField).elim (j l) _)))

private theorem pointOfYoneda_map {S T : Scheme.{u}} (f : S ⟶ T) (y : Points (yoneda.obj S)) :
    pointOfYoneda (Points.map (yoneda.map f) y) = f (pointOfYoneda y) := by
  induction y using Points.ind with
  | mk a =>
    rw [Points.map_mk]
    dsimp only [pointOfYoneda]
    rw [Points.lift_mk, Points.lift_mk]
    let ax : a.S ⟶ S := a.x
    exact Scheme.Hom.comp_apply ax f _

private theorem pointOfYoneda_fromSpecResidueField {T : Scheme.{u}} (x : T) :
    pointOfYoneda (Points.mk ⟨Spec (T.residueField x),
      ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩, T.fromSpecResidueField x⟩) = x := by
  dsimp only [pointOfYoneda]
  rw [Points.lift_mk]
  exact Scheme.fromSpecResidueField_apply (X := T) x _

theorem pointOfYoneda_mk {T : Scheme.{u}} (a : FieldPoint (yoneda.obj T)) (s : a.S) :
    pointOfYoneda (Points.mk a) = a.x.base s := by
  dsimp only [pointOfYoneda]
  rw [Points.lift_mk]
  exact congrArg a.x.base ((isSpecOfField_subsingleton a.isSpecOfField).elim _ _)

private def pullbackFreeIso {X Y : Scheme.{u}} (f : Y ⟶ X) (I : Type u) [Fintype I] :
    (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free X I).obj ≅
      (FiniteLocallyFreeSheaf.free Y I).obj :=
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

private theorem pullbackComp_pullbackObjFreeIso {X Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (f : Y ⟶ X) (gf : Y' ⟶ X) (hgf : g ≫ f = gf)
    (I : Type u) [Fintype I] :
    (Scheme.Modules.pullbackCongr hgf).inv.app (FiniteLocallyFreeSheaf.free X I).obj ≫
        (Scheme.Modules.pullbackComp g f).inv.app (FiniteLocallyFreeSheaf.free X I).obj ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫
        (pullbackFreeIso g I).hom =
      (pullbackFreeIso gf I).hom := by
  subst hgf
  have h0 : (Scheme.Modules.pullbackCongr (rfl : g ≫ f = g ≫ f)).inv.app
      (FiniteLocallyFreeSheaf.free X I).obj = 𝟙 _ := rfl
  rw [h0, Category.id_comp]
  refine ((Iso.inv_comp_eq (pullbackFreeIso (g ≫ f) I)).1
    (FiniteLocallyFreeSheaf.free_obj_hom_ext fun i ↦ ?_)).trans (Category.comp_id _)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Scheme.Modules.ιFree_pullbackObjFreeIso_inv (g ≫ f) i))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have hnat : (Scheme.Modules.pullback (g ≫ f)).map (SheafOfModules.ιFree i) ≫
      (Scheme.Modules.pullbackComp g f).inv.app (FiniteLocallyFreeSheaf.free X I).obj =
      (Scheme.Modules.pullbackComp g f).inv.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree i)) :=
    (Scheme.Modules.pullbackComp g f).inv.naturality (SheafOfModules.ιFree i)
  have hunit : (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
      (Scheme.Modules.pullbackComp g f).inv.app (𝟙_ X.Modules) =
      (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso f).inv := by
    rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp g f, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _)
  have hstep1 : (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      (Scheme.Modules.pullback f).map (SheafOfModules.ιFree i) ≫
        (pullbackFreeIso f I).hom =
      SheafOfModules.ιFree i := by
    have h1 : (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map (SheafOfModules.ιFree i) =
        SheafOfModules.ιFree i ≫ (pullbackFreeIso f I).inv :=
      (Scheme.Modules.ιFree_pullbackObjFreeIso_inv f i).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pullbackFreeIso f I).hom) h1).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (SheafOfModules.ιFree i ≫ ·) (pullbackFreeIso f I).inv_hom_id).trans
            (Category.comp_id _))))
  have hstep2 : (Scheme.Modules.pullbackObjUnitIso g).inv ≫
      (Scheme.Modules.pullback g).map (SheafOfModules.ιFree i) ≫
        (pullbackFreeIso g I).hom =
      SheafOfModules.ιFree i := by
    have h2 : (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (SheafOfModules.ιFree i) =
        SheafOfModules.ιFree i ≫ (pullbackFreeIso g I).inv :=
      (Scheme.Modules.ιFree_pullbackObjFreeIso_inv g i).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pullbackFreeIso g I).hom) h2).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (SheafOfModules.ιFree i ≫ ·) (pullbackFreeIso g I).inv_hom_id).trans
            (Category.comp_id _))))
  refine Eq.trans ?_ (Category.comp_id (SheafOfModules.ιFree i)).symm
  refine Eq.trans ?_ ((congrArg (fun t => (Scheme.Modules.pullbackObjUnitIso g).inv ≫
    (Scheme.Modules.pullback g).map t ≫ (pullbackFreeIso g I).hom) hstep1).trans hstep2)
  calc (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
        (Scheme.Modules.pullback (g ≫ f)).map (SheafOfModules.ιFree i) ≫
        (Scheme.Modules.pullbackComp g f).inv.app (FiniteLocallyFreeSheaf.free X I).obj ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom
      = (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
        (((Scheme.Modules.pullback (g ≫ f)).map (SheafOfModules.ιFree i) ≫
          (Scheme.Modules.pullbackComp g f).inv.app (FiniteLocallyFreeSheaf.free X I).obj) ≫
          (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom) :=
      congrArg _ (Category.assoc _ _ _).symm
    _ = (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
        (((Scheme.Modules.pullbackComp g f).inv.app (𝟙_ X.Modules) ≫
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
            (SheafOfModules.ιFree i))) ≫
          (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom) :=
      congrArg _ (congrArg (fun t => t ≫ (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫
        (pullbackFreeIso g I).hom) hnat)
    _ = (Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
        (Scheme.Modules.pullbackComp g f).inv.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree i)) ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom :=
      congrArg _ (Category.assoc _ _ _)
    _ = ((Scheme.Modules.pullbackObjUnitIso (g ≫ f)).inv ≫
        (Scheme.Modules.pullbackComp g f).inv.app (𝟙_ X.Modules)) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree i)) ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom :=
      (Category.assoc _ _ _).symm
    _ = ((Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso f).inv) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree i)) ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom :=
      congrArg (fun t => t ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree i)) ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom) hunit
    _ = (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree i)) ≫
        (Scheme.Modules.pullback g).map (pullbackFreeIso f I).hom ≫ (pullbackFreeIso g I).hom :=
      Category.assoc _ _ _
    _ = (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackObjUnitIso f).inv ≫
          (Scheme.Modules.pullback f).map (SheafOfModules.ιFree i) ≫
          (pullbackFreeIso f I).hom) ≫ (pullbackFreeIso g I).hom :=
      congrArg ((Scheme.Modules.pullbackObjUnitIso g).inv ≫ ·)
        (((congrArg ((Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso f).inv ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (pullbackFreeIso g I).hom)
              (Functor.map_comp (Scheme.Modules.pullback g)
                ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree i))
                (pullbackFreeIso f I).hom).symm))).trans
          (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ (pullbackFreeIso g I).hom)
            (Functor.map_comp (Scheme.Modules.pullback g)
              (Scheme.Modules.pullbackObjUnitIso f).inv
              ((Scheme.Modules.pullback f).map (SheafOfModules.ιFree i) ≫
                (pullbackFreeIso f I).hom)).symm))

private theorem unitHomFreeEquiv_pullback {X Y : Scheme.{u}} (g : Y ⟶ X)
    (I : Type u) [Fintype I] (t : 𝟙_ X.Modules ⟶ (FiniteLocallyFreeSheaf.free X I).obj) :
    FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I
        ((Scheme.Modules.pullbackObjUnitIso g).inv ≫
          (Scheme.Modules.pullback g).map t ≫
          (pullbackFreeIso g I).hom) =
      fun i => g.appTop (FiniteLocallyFreeSheaf.unitHomFreeEquiv X I t i) := by
  obtain ⟨v, rfl⟩ := (FiniteLocallyFreeSheaf.unitHomFreeEquiv X I).symm.surjective t
  rw [AddEquiv.apply_symm_apply]
  refine (FiniteLocallyFreeSheaf.unitHomFreeEquiv Y I).eq_symm_apply.1 ?_
  rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply,
    FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, Functor.map_sum]
  refine (congrArg ((Scheme.Modules.pullbackObjUnitIso g).inv ≫ ·)
    (Preadditive.sum_comp (C := Y.Modules)
      (R := (FiniteLocallyFreeSheaf.free Y I).obj) _ _ _)).trans ?_
  refine (Preadditive.comp_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (congrArg ((Scheme.Modules.pullbackObjUnitIso g).inv ≫ ·)
    (Scheme.Modules.pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom
      g (v i) i)).trans (Iso.inv_hom_id_assoc (Scheme.Modules.pullbackObjUnitIso g) _)

private def unitHomEquivTop' {X : Scheme.{u}} (M : X.Modules) :
    (𝟙_ X.Modules ⟶ M) ≃ Γ(M, ⊤) :=
  Scheme.Modules.unitHomEquivTop M

private theorem unitHomEquivTop'_apply {X : Scheme.{u}} (M : X.Modules)
    (f : 𝟙_ X.Modules ⟶ M) :
    unitHomEquivTop' M f = f.app ⊤ (1 : Γ(X, ⊤)) :=
  Scheme.Modules.unitHomEquivTop_apply M f

private theorem unitHomEquivTop'_symm_add {X : Scheme.{u}} (M : X.Modules) (s₁ s₂ : Γ(M, ⊤)) :
    (unitHomEquivTop' M).symm (s₁ + s₂) =
      (unitHomEquivTop' M).symm s₁ + (unitHomEquivTop' M).symm s₂ := by
  apply (unitHomEquivTop' M).injective
  rw [Equiv.apply_symm_apply, unitHomEquivTop'_apply]
  change s₁ + s₂ = ((unitHomEquivTop' M).symm s₁).app ⊤ (1 : Γ(X, ⊤)) +
    ((unitHomEquivTop' M).symm s₂).app ⊤ (1 : Γ(X, ⊤))
  rw [← unitHomEquivTop'_apply, ← unitHomEquivTop'_apply]
  exact (congrArg₂ (· + ·) ((unitHomEquivTop' M).apply_symm_apply s₁)
    ((unitHomEquivTop' M).apply_symm_apply s₂)).symm

private theorem unitHomEquivTop'_symm_smul {X : Scheme.{u}} (M : X.Modules) (c : Γ(X, ⊤))
    (s : Γ(M, ⊤)) :
    (unitHomEquivTop' M).symm (c • s) =
      (𝟙_ X.Modules).globalSectionsSmul c ≫ (unitHomEquivTop' M).symm s := by
  apply (unitHomEquivTop' M).injective
  rw [Equiv.apply_symm_apply]
  let one : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
  have hcomp : unitHomEquivTop' M
      ((𝟙_ X.Modules).globalSectionsSmul c ≫ (unitHomEquivTop' M).symm s) =
      ((unitHomEquivTop' M).symm s).app ⊤
        (unitHomEquivTop' (𝟙_ X.Modules) ((𝟙_ X.Modules).globalSectionsSmul c)) :=
    Scheme.Modules.unitHomEquivTop_comp (𝟙_ X.Modules)
      ((𝟙_ X.Modules).globalSectionsSmul c) ((unitHomEquivTop' M).symm s)
  have hunit : unitHomEquivTop' (𝟙_ X.Modules) ((𝟙_ X.Modules).globalSectionsSmul c) = c • one :=
    (unitHomEquivTop'_apply (𝟙_ X.Modules) _).trans
      (Scheme.Modules.globalSectionsSmul_app_top_apply (𝟙_ X.Modules) c one)
  have h2 := Scheme.Modules.Hom.app_smul ((unitHomEquivTop' M).symm s) c one
  have h3 : ((unitHomEquivTop' M).symm s).app ⊤ one = s :=
    (unitHomEquivTop'_apply M _).symm.trans ((unitHomEquivTop' M).apply_symm_apply s)
  rw [hcomp, hunit, h2, h3]

private theorem unitHomEquivTop'_symm_comp {X : Scheme.{u}} {M N : X.Modules} (p : M ⟶ N)
    (s : Γ(M, ⊤)) :
    (unitHomEquivTop' N).symm (p.app ⊤ s) = (unitHomEquivTop' M).symm s ≫ p := by
  apply (unitHomEquivTop' N).injective
  rw [Equiv.apply_symm_apply]
  exact ((Scheme.Modules.unitHomEquivTop_comp M ((unitHomEquivTop' M).symm s) p).trans
    (congrArg (p.app ⊤) ((unitHomEquivTop' M).apply_symm_apply s))).symm

private theorem uliftModulePresheaf_reflectIso {T : Scheme.{u}} {A B : T.Modules}
    (e : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj A.val ≅
      uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj B.val) :
    Nonempty (A ≅ B) := by
  refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_))⟩
  · refine
      { hom := ModuleCat.ofHom
          (X := A.val.obj U) (Y := B.val.obj U)
          { toFun := fun x => ((e.hom.app U) (ULift.up x)).down
            map_add' := fun x y => congrArg ULift.down (map_add (e.hom.app U).hom _ _)
            map_smul' := fun r x => congrArg ULift.down ((e.hom.app U).hom.map_smul r _) }
        inv := ModuleCat.ofHom
          (X := B.val.obj U) (Y := A.val.obj U)
          { toFun := fun y => ((e.inv.app U) (ULift.up y)).down
            map_add' := fun x y => congrArg ULift.down (map_add (e.inv.app U).hom _ _)
            map_smul' := fun r x => congrArg ULift.down ((e.inv.app U).hom.map_smul r _) }
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun f => (f.app U (ULift.up x)).down) e.hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro y
          exact congrArg (fun f => (f.app U (ULift.up y)).down) e.inv_hom_id }
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.down (ConcreteCategory.congr_hom (e.hom.naturality i) (ULift.up x))

private def schemeEtaleHom (T : Scheme.{u}) {U' U : Scheme.{u}} {u' : U' ⟶ T} {u : U ⟶ T}
    [Etale u'] [Etale u] (h : U' ⟶ U) (hw : h ≫ u = u') :
    schemeEtaleObj T u' ⟶ schemeEtaleObj T u :=
  ((schemeEtaleComparisonFunctor T).map (MorphismProperty.Over.homMk h hw trivial)).hom

private theorem schemeEtaleHom_id (T : Scheme.{u}) {U : Scheme.{u}} (u : U ⟶ T) [Etale u] :
    schemeEtaleHom T (𝟙 U) (Category.id_comp u) = 𝟙 (schemeEtaleObj T u) :=
  schemeEtaleHom_ext T _ _ (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_id U)

private theorem schemeEtaleHom_comp (T : Scheme.{u}) {U'' U' U : Scheme.{u}}
    {u'' : U'' ⟶ T} {u' : U' ⟶ T} {u : U ⟶ T} [Etale u''] [Etale u'] [Etale u]
    (h₁ : U'' ⟶ U') (h₂ : U' ⟶ U) (w₁ : h₁ ≫ u' = u'') (w₂ : h₂ ≫ u = u') :
    schemeEtaleHom T (h₁ ≫ h₂) (by rw [Category.assoc, w₂, w₁]) =
      schemeEtaleHom T h₁ w₁ ≫ schemeEtaleHom T h₂ w₂ :=
  schemeEtaleHom_ext T _ _ (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_comp h₁ h₂)

private theorem schemeEtaleRingEquiv_naturality (T : Scheme.{u}) {U' U : Scheme.{u}}
    {u' : U' ⟶ T} {u : U ⟶ T} [Etale u'] [Etale u] (h : U' ⟶ U) (hw : h ≫ u = u')
    (r : Γ(U, ⊤)) :
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map (schemeEtaleHom T h hw).op
        (schemeEtaleRingEquiv T u r) =
      schemeEtaleRingEquiv T u' (h.appTop r) := by
  let Y := (schemeStack T).toSchPseudofunctor
  let η := toSheafify (etaleTopology Y) (structurePresheaf Y)
  rw [schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply]
  have hnat := ConcreteCategory.congr_hom (η.naturality (schemeEtaleHom T h hw).op)
    ((representedGlobalSectionsEvaluation U).symm r)
  refine hnat.symm.trans (congrArg (η.app (op (schemeEtaleObj T u'))) ?_)
  apply Subtype.ext
  funext j
  have hφ : (EtaleSiteHom.φ (schemeEtaleHom T h hw)).hom = yoneda.map h :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom h
  show (globalFunctionsMap (EtaleSiteHom.φ (schemeEtaleHom T h hw)).hom
      ((representedGlobalSectionsEvaluation U).symm r)).1 j =
    ((representedGlobalSectionsEvaluation U').symm (h.appTop r)).1 j
  erw [globalFunctionsMap_apply_val, hφ]
  show Scheme.Γ.map (j.val ≫ h).op r = Scheme.Γ.map j.val.op (Scheme.Γ.map h.op r)
  exact congrArg (fun φ => φ r) ((Scheme.Γ.map_comp h.op j.val.op).symm)

private def etaleMap {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    {V' V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (φ : V' ⟶ V) (t : E.val.obj (op V)) : E.val.obj (op V') :=
  E.val.map φ.op t

private theorem etaleMap_comp {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    {V'' V' V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (φ : V'' ⟶ V') (ψ : V' ⟶ V) (t : E.val.obj (op V)) :
    etaleMap E φ (etaleMap E ψ t) = etaleMap E (φ ≫ ψ) t := by
  dsimp only [etaleMap]
  rw [← PresheafOfModules.map_comp_apply, ← op_comp]

private theorem sum_smul_sum_smul {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {I : Type*} [Fintype I]
    (a : I → R) (B : I → I → R) (v : I → M) :
    ∑ l : I, a l • (∑ m : I, B m l • v m) =
      ∑ m : I, (∑ l : I, B m l * a l) • v m := by
  have h1 : ∑ l : I, a l • (∑ m : I, B m l • v m) =
      ∑ l : I, ∑ m : I, (B m l * a l) • v m :=
    Finset.sum_congr rfl fun l _ =>
      Finset.smul_sum.trans (Finset.sum_congr rfl fun m _ => by rw [smul_smul, mul_comm])
  refine h1.trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => ?_))
  exact (Finset.sum_smul).symm

private structure EtaleFramePreCover (T : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ) where
  S : T → Scheme.{u}
  f : ∀ x : T, S x ⟶ T
  hf_et : ∀ x : T, Etale (f x)
  y_pt : ∀ x : T, S x
  hy_pt : ∀ x : T, f x (y_pt x) = x
  b : ∀ x : T, ULift.{u} (Fin r) →
    E.val.obj (op (@schemeEtaleObj T (S x) (f x) (hf_et x)))
  linComb_bijective : ∀ (x : T) {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (h : V ⟶ @schemeEtaleObj T (S x) (f x) (hf_et x)),
    Function.Bijective
      (fun c : ULift.{u} (Fin r) →
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V) =>
        ∑ k : ULift.{u} (Fin r), c k • E.val.map h.op (b x k))

private def EtaleFramePreCover.linComb {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x : T)
    {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x)) :
    (ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) ≃ₗ[
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)]
      E.val.obj (op V) :=
  LinearEquiv.ofBijective
    { toFun := fun c => ∑ k : ULift.{u} (Fin r), c k • E.val.map h.op (C.b x k)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (Finset.smul_sum (s := Finset.univ)
          (f := fun k : ULift.{u} (Fin r) => c k • E.val.map h.op (C.b x k)) (r := s)).symm }
    (C.linComb_bijective x h)

private theorem EtaleFramePreCover.linComb_apply {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x : T)
    {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x))
    (c : ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) :
    EtaleFramePreCover.linComb C x h c =
      ∑ k : ULift.{u} (Fin r), c k • E.val.map h.op (C.b x k) := rfl

private theorem EtaleFramePreCover.linComb_map {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x : T)
    {V' V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (k : V' ⟶ V) (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x))
    (c : ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) :
    E.val.map k.op (EtaleFramePreCover.linComb C x h c) =
      EtaleFramePreCover.linComb C x (k ≫ h)
        (fun i => (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map k.op (c i)) := by
  rw [EtaleFramePreCover.linComb_apply, EtaleFramePreCover.linComb_apply]
  refine (map_sum (E.val.map k.op).hom _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (PresheafOfModules.map_smul E.val k.op (c i) (E.val.map h.op (C.b x i))).trans
    (congrArg ((structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map k.op (c i) • ·)
      (by rw [op_comp, PresheafOfModules.map_comp_apply]))

private def EtaleFramePreCover.transMat {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x₁ x₂ : T) :
    Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(Limits.pullback (C.f x₁) (C.f x₂), ⊤) :=
  have := C.hf_et x₁
  have := C.hf_et x₂
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) := Etale.etale_comp _ _
  let π₁ : schemeEtaleObj T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) ⟶
      schemeEtaleObj T (C.f x₁) :=
    schemeEtaleHom T (Limits.pullback.fst (C.f x₁) (C.f x₂)) rfl
  let π₂ : schemeEtaleObj T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) ⟶
      schemeEtaleObj T (C.f x₂) :=
    schemeEtaleHom T (Limits.pullback.snd (C.f x₁) (C.f x₂)) Limits.pullback.condition.symm
  fun l k =>
    (schemeEtaleRingEquiv T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁)).symm
      ((EtaleFramePreCover.linComb C x₂ π₂).symm (E.val.map π₁.op (C.b x₁ k)) l)

private theorem EtaleFramePreCover.transMat_def {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x₁ x₂ : T) (k : ULift.{u} (Fin r)) :
    have := C.hf_et x₁
    have := C.hf_et x₂
    have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
    have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) := Etale.etale_comp _ _
    E.val.map (schemeEtaleHom T (Limits.pullback.fst (C.f x₁) (C.f x₂)) rfl).op (C.b x₁ k) =
      ∑ l : ULift.{u} (Fin r),
        schemeEtaleRingEquiv T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁)
            (EtaleFramePreCover.transMat C x₁ x₂ l k) •
          E.val.map (schemeEtaleHom T (Limits.pullback.snd (C.f x₁) (C.f x₂))
            Limits.pullback.condition.symm).op (C.b x₂ l) := by
  have := C.hf_et x₁
  have := C.hf_et x₂
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) := Etale.etale_comp _ _
  let π₁ : schemeEtaleObj T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) ⟶
      schemeEtaleObj T (C.f x₁) :=
    schemeEtaleHom T (Limits.pullback.fst (C.f x₁) (C.f x₂)) rfl
  let π₂ : schemeEtaleObj T (Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁) ⟶
      schemeEtaleObj T (C.f x₂) :=
    schemeEtaleHom T (Limits.pullback.snd (C.f x₁) (C.f x₂)) Limits.pullback.condition.symm
  have h := (EtaleFramePreCover.linComb C x₂ π₂).apply_symm_apply (E.val.map π₁.op (C.b x₁ k))
  rw [EtaleFramePreCover.linComb_apply] at h
  refine h.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact (congrArg (· • E.val.map π₂.op (C.b x₂ l)) (RingEquiv.apply_symm_apply _ _)).symm

private theorem EtaleFramePreCover.transMat_self {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x : T) :
    (EtaleFramePreCover.transMat C x x).map
      (Limits.pullback.lift (𝟙 (C.S x)) (𝟙 (C.S x)) rfl :
        C.S x ⟶ Limits.pullback (C.f x) (C.f x)).appTop = 1 := by
  have := C.hf_et x
  let I : Type u := ULift.{u} (Fin r)
  let P := Limits.pullback (C.f x) (C.f x)
  let fp : P ⟶ T := Limits.pullback.fst (C.f x) (C.f x) ≫ C.f x
  have : Etale (Limits.pullback.fst (C.f x) (C.f x)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (C.f x) (C.f x)).flip (C.hf_et x)
  have : Etale fp := Etale.etale_comp _ _
  let π₁ : schemeEtaleObj T fp ⟶ schemeEtaleObj T (C.f x) :=
    schemeEtaleHom T (Limits.pullback.fst (C.f x) (C.f x)) rfl
  let π₂ : schemeEtaleObj T fp ⟶ schemeEtaleObj T (C.f x) :=
    schemeEtaleHom T (Limits.pullback.snd (C.f x) (C.f x)) Limits.pullback.condition.symm
  let Δ : C.S x ⟶ P := Limits.pullback.lift (𝟙 (C.S x)) (𝟙 (C.S x)) rfl
  have hΔw : Δ ≫ fp = C.f x := by simp [Δ, fp]
  let eΔ : schemeEtaleObj T (C.f x) ⟶ schemeEtaleObj T fp := schemeEtaleHom T Δ hΔw
  have h1 : eΔ ≫ π₁ = 𝟙 (schemeEtaleObj T (C.f x)) := by
    rw [← schemeEtaleHom_comp]
    refine (schemeEtaleHom_ext T _ (schemeEtaleHom T (𝟙 (C.S x)) (Category.id_comp (C.f x))) ?_).trans
      (schemeEtaleHom_id T (C.f x))
    change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Δ ≫ pullback.fst _ _) =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 (C.S x))
    exact congrArg _ (Limits.pullback.lift_fst _ _ _)
  have h2 : eΔ ≫ π₂ = 𝟙 (schemeEtaleObj T (C.f x)) := by
    rw [← schemeEtaleHom_comp]
    refine (schemeEtaleHom_ext T _ (schemeEtaleHom T (𝟙 (C.S x)) (Category.id_comp (C.f x))) ?_).trans
      (schemeEtaleHom_id T (C.f x))
    change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Δ ≫ pullback.snd _ _) =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 (C.S x))
    exact congrArg _ (Limits.pullback.lift_snd _ _ _)
  ext l k
  apply (schemeEtaleRingEquiv T (C.f x)).injective
  have hL : etaleMap E eΔ (etaleMap E π₁ (C.b x k)) = C.b x k :=
    (etaleMap_comp E eΔ π₁ (C.b x k)).trans
      ((congrArg (fun g => etaleMap E g (C.b x k)) h1).trans
        (by change E.val.map (𝟙 (schemeEtaleObj T (C.f x))).op (C.b x k) = C.b x k
            rw [op_id]; exact ConcreteCategory.congr_hom (E.val.map_id _) (C.b x k)))
  have hR : etaleMap E eΔ
        (EtaleFramePreCover.linComb C x π₂
          (fun m => schemeEtaleRingEquiv T fp (EtaleFramePreCover.transMat C x x m k))) =
      EtaleFramePreCover.linComb C x (𝟙 (schemeEtaleObj T (C.f x)))
        (fun m => schemeEtaleRingEquiv T (C.f x) (Δ.appTop (EtaleFramePreCover.transMat C x x m k))) := by
    change E.val.map eΔ.op _ = _
    rw [EtaleFramePreCover.linComb_map, h2]
    exact congrArg (EtaleFramePreCover.linComb C x (𝟙 (schemeEtaleObj T (C.f x))))
      (funext fun m =>
        schemeEtaleRingEquiv_naturality T Δ hΔw (EtaleFramePreCover.transMat C x x m k))
  have hdef : ∀ (y₁ y₂ : T) (j : I),
      have := C.hf_et y₁
      have := C.hf_et y₂
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
      etaleMap E (schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl) (C.b y₁ j) =
        ∑ l : I,
          schemeEtaleRingEquiv T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁)
              (EtaleFramePreCover.transMat C y₁ y₂ l j) •
            etaleMap E (schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂))
              Limits.pullback.condition.symm) (C.b y₂ l) := by
    intro y₁ y₂ j
    have := C.hf_et y₁
    have := C.hf_et y₂
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
    let π₁' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₁) :=
      schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl
    let π₂' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₂) :=
      schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂)) Limits.pullback.condition.symm
    have h := (EtaleFramePreCover.linComb C y₂ π₂').apply_symm_apply (etaleMap E π₁' (C.b y₁ j))
    rw [EtaleFramePreCover.linComb_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (congrArg (· • etaleMap E π₂' (C.b y₂ l)) (RingEquiv.apply_symm_apply _ _)).symm
  have hA' : EtaleFramePreCover.linComb C x π₂
        (fun m => schemeEtaleRingEquiv T fp (EtaleFramePreCover.transMat C x x m k)) =
      etaleMap E π₁ (C.b x k) :=
    (EtaleFramePreCover.linComb_apply C x π₂ _).trans (hdef x x k).symm
  have hId_b : etaleMap E (𝟙 (schemeEtaleObj T (C.f x))) (C.b x k) = C.b x k := by
    change E.val.map (𝟙 (schemeEtaleObj T (C.f x))).op (C.b x k) = C.b x k
    rw [op_id]
    exact ConcreteCategory.congr_hom (E.val.map_id _) (C.b x k)
  have ha : EtaleFramePreCover.linComb C x (𝟙 (schemeEtaleObj T (C.f x)))
      (fun m => (schemeEtaleRingEquiv T (C.f x)).toRingHom
        (Δ.appTop (EtaleFramePreCover.transMat C x x m k))) =
      etaleMap E (𝟙 (schemeEtaleObj T (C.f x))) (C.b x k) :=
    hR.symm.trans ((congrArg (etaleMap E eΔ) hA').trans (hL.trans hId_b.symm))
  have hAlg : ∀ {R₀ : Type u} {R : Type (u + 1)} [CommRing R₀] [CommRing R] (φ : R₀ →+* R)
      {M : Type (u + 1)} [AddCommGroup M] [Module R M]
      (v : I → M) (e : (I → R) ≃ₗ[R] M)
      (he : ∀ c, e c = ∑ m : I, c m • v m)
      (a : I → R₀)
      (ha : e (fun m => φ (a m)) = v k),
      φ (a l) = φ ((1 : Matrix I I R₀) l k) := by
    intro R₀ R _ _ φ M _ _ v e he a ha
    have hId : e (fun m => φ ((1 : Matrix I I R₀) m k)) = v k := by
      rw [he, Finset.sum_eq_single k]
      · rw [Matrix.one_apply_eq, map_one, one_smul]
      · intro m _ hm
        rw [Matrix.one_apply_ne hm, map_zero, zero_smul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    exact congrFun (e.injective (ha.trans hId.symm)) l
  exact hAlg (M := E.val.obj (op (schemeEtaleObj T (C.f x))))
    (schemeEtaleRingEquiv T (C.f x)).toRingHom
    (fun m => etaleMap E (𝟙 (schemeEtaleObj T (C.f x))) (C.b x m))
    (EtaleFramePreCover.linComb C x (𝟙 (schemeEtaleObj T (C.f x))))
    (EtaleFramePreCover.linComb_apply C x (𝟙 (schemeEtaleObj T (C.f x))))
    (fun m => Δ.appTop (EtaleFramePreCover.transMat C x x m k)) ha

private theorem EtaleFramePreCover.transMat_pull {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) {Q : Scheme.{u}} {x₁ x₂ : T}
    (q₁ : Q ⟶ C.S x₁) (q₂ : Q ⟶ C.S x₂) (fq : Q ⟶ T) [Etale fq]
    (hq₁ : q₁ ≫ C.f x₁ = fq) (hq₂ : q₂ ≫ C.f x₂ = fq) (k : ULift.{u} (Fin r)) :
    have := C.hf_et x₁
    have := C.hf_et x₂
    E.val.map (schemeEtaleHom T q₁ hq₁).op (C.b x₁ k) =
      ∑ l : ULift.{u} (Fin r),
        schemeEtaleRingEquiv T fq
          ((Limits.pullback.lift q₁ q₂ (hq₁.trans hq₂.symm)).appTop
            (EtaleFramePreCover.transMat C x₁ x₂ l k)) •
          E.val.map (schemeEtaleHom T q₂ hq₂).op (C.b x₂ l) := by
  have := C.hf_et x₁
  have := C.hf_et x₂
  let P := Limits.pullback (C.f x₁) (C.f x₂)
  let fp : P ⟶ T := Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
  have : Etale fp := Etale.etale_comp _ _
  let π₁ : schemeEtaleObj T fp ⟶ schemeEtaleObj T (C.f x₁) :=
    schemeEtaleHom T (Limits.pullback.fst (C.f x₁) (C.f x₂)) rfl
  let π₂ : schemeEtaleObj T fp ⟶ schemeEtaleObj T (C.f x₂) :=
    schemeEtaleHom T (Limits.pullback.snd (C.f x₁) (C.f x₂)) Limits.pullback.condition.symm
  let ℓ : Q ⟶ P := Limits.pullback.lift q₁ q₂ (hq₁.trans hq₂.symm)
  have hℓ : ℓ ≫ fp = fq := by simp [ℓ, fp, hq₁]
  let eℓ : schemeEtaleObj T fq ⟶ schemeEtaleObj T fp := schemeEtaleHom T ℓ hℓ
  have h1 : eℓ ≫ π₁ = schemeEtaleHom T q₁ hq₁ :=
    (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
      change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.fst _ _) =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q₁
      simp [ℓ]))
  have h2 : eℓ ≫ π₂ = schemeEtaleHom T q₂ hq₂ :=
    (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
      change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.snd _ _) =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q₂
      simp [ℓ]))
  have h := congrArg (E.val.map eℓ.op) (EtaleFramePreCover.transMat_def C x₁ x₂ k)
  rw [← PresheafOfModules.map_comp_apply, ← op_comp, h1] at h
  refine h.trans ((map_sum (E.val.map eℓ.op).hom _ Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => ?_))
  refine (PresheafOfModules.map_smul E.val eℓ.op _ _).trans ?_
  rw [← PresheafOfModules.map_comp_apply, ← op_comp, h2]
  exact congrArg (· • E.val.map (schemeEtaleHom T q₂ hq₂).op (C.b x₂ l))
    (schemeEtaleRingEquiv_naturality T ℓ hℓ (EtaleFramePreCover.transMat C x₁ x₂ l k))

private theorem EtaleFramePreCover.transMat_cocycle {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFramePreCover T E r) (x₁ x₂ x₃ : T) :
    let P12 := Limits.pullback (C.f x₁) (C.f x₂)
    let fp12 : P12 ⟶ T := Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁
    let Q := Limits.pullback fp12 (C.f x₃)
    let q₁₂ : Q ⟶ P12 := Limits.pullback.fst fp12 (C.f x₃)
    let q₁ : Q ⟶ C.S x₁ := q₁₂ ≫ Limits.pullback.fst (C.f x₁) (C.f x₂)
    let q₂ : Q ⟶ C.S x₂ := q₁₂ ≫ Limits.pullback.snd (C.f x₁) (C.f x₂)
    let q₃ : Q ⟶ C.S x₃ := Limits.pullback.snd fp12 (C.f x₃)
    let q₂₃ : Q ⟶ Limits.pullback (C.f x₂) (C.f x₃) := Limits.pullback.lift q₂ q₃ (by
      simp [q₂, q₃, q₁₂, ← Limits.pullback.condition, fp12])
    let q₁₃ : Q ⟶ Limits.pullback (C.f x₁) (C.f x₃) := Limits.pullback.lift q₁ q₃ (by
      simpa [q₁, q₃, q₁₂, fp12] using Limits.pullback.condition)
    (EtaleFramePreCover.transMat C x₂ x₃).map q₂₃.appTop *
      (EtaleFramePreCover.transMat C x₁ x₂).map q₁₂.appTop =
      (EtaleFramePreCover.transMat C x₁ x₃).map q₁₃.appTop := by
  intro P12 fp12 Q q₁₂ q₁ q₂ q₃ q₂₃ q₁₃
  have (x : T) : Etale (C.f x) := C.hf_et x
  let I : Type u := ULift.{u} (Fin r)
  have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
  have : Etale fp12 := Etale.etale_comp _ _
  let fq : Q ⟶ T := q₁₂ ≫ fp12
  have : Etale q₁₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback fp12 (C.f x₃)).flip (C.hf_et x₃)
  have : Etale fq := Etale.etale_comp _ _
  have hq₁ : q₁ ≫ C.f x₁ = fq := by simp [q₁, fq, fp12]
  have hq₂ : q₂ ≫ C.f x₂ = fq := by simp [q₂, fq, fp12, ← Limits.pullback.condition]
  have hq₃ : q₃ ≫ C.f x₃ = fq := Limits.pullback.condition.symm
  have hq₁₂_eq : Limits.pullback.lift q₁ q₂ (hq₁.trans hq₂.symm) = q₁₂ := by
    apply Limits.pullback.hom_ext <;> simp [q₁, q₂]
  have hdef : ∀ (y₁ y₂ : T) (j : I),
      have := C.hf_et y₁
      have := C.hf_et y₂
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
      etaleMap E (schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl) (C.b y₁ j) =
        ∑ l : I,
          schemeEtaleRingEquiv T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁)
              (EtaleFramePreCover.transMat C y₁ y₂ l j) •
            etaleMap E (schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂))
              Limits.pullback.condition.symm) (C.b y₂ l) := by
    intro y₁ y₂ j
    have := C.hf_et y₁
    have := C.hf_et y₂
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
    let π₁' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₁) :=
      schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl
    let π₂' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₂) :=
      schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂)) Limits.pullback.condition.symm
    have h := (EtaleFramePreCover.linComb C y₂ π₂').apply_symm_apply (etaleMap E π₁' (C.b y₁ j))
    rw [EtaleFramePreCover.linComb_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (congrArg (· • etaleMap E π₂' (C.b y₂ l)) (RingEquiv.apply_symm_apply _ _)).symm
  have hpull : ∀ {y₁ y₂ : T} (p₁ : Q ⟶ C.S y₁) (p₂ : Q ⟶ C.S y₂)
      (hp₁ : p₁ ≫ C.f y₁ = fq) (hp₂ : p₂ ≫ C.f y₂ = fq) (j : I),
      etaleMap E (schemeEtaleHom T p₁ hp₁) (C.b y₁ j) =
        ∑ l : I,
          schemeEtaleRingEquiv T fq
            ((Limits.pullback.lift p₁ p₂ (hp₁.trans hp₂.symm)).appTop
              (EtaleFramePreCover.transMat C y₁ y₂ l j)) •
            etaleMap E (schemeEtaleHom T p₂ hp₂) (C.b y₂ l) := by
    intro y₁ y₂ p₁ p₂ hp₁ hp₂ j
    let P' := Limits.pullback (C.f y₁) (C.f y₂)
    let fp' : P' ⟶ T := Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
    have : Etale fp' := Etale.etale_comp _ _
    let π₁ : schemeEtaleObj T fp' ⟶ schemeEtaleObj T (C.f y₁) :=
      schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl
    let π₂ : schemeEtaleObj T fp' ⟶ schemeEtaleObj T (C.f y₂) :=
      schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂)) Limits.pullback.condition.symm
    let ℓ : Q ⟶ P' := Limits.pullback.lift p₁ p₂ (hp₁.trans hp₂.symm)
    have hℓ : ℓ ≫ fp' = fq := by simp [ℓ, fp', hp₁]
    let eℓ : schemeEtaleObj T fq ⟶ schemeEtaleObj T fp' := schemeEtaleHom T ℓ hℓ
    have h1 : eℓ ≫ π₁ = schemeEtaleHom T p₁ hp₁ :=
      (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
        change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.fst _ _) =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map p₁
        simp [ℓ]))
    have h2 : eℓ ≫ π₂ = schemeEtaleHom T p₂ hp₂ :=
      (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
        change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.snd _ _) =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map p₂
        simp [ℓ]))
    have hA' : EtaleFramePreCover.linComb C y₂ π₂
          (fun l => schemeEtaleRingEquiv T fp' (EtaleFramePreCover.transMat C y₁ y₂ l j)) =
        etaleMap E π₁ (C.b y₁ j) :=
      (EtaleFramePreCover.linComb_apply C y₂ π₂ _).trans (hdef y₁ y₂ j).symm
    have hmap1 : etaleMap E eℓ (etaleMap E π₁ (C.b y₁ j)) =
        etaleMap E (schemeEtaleHom T p₁ hp₁) (C.b y₁ j) :=
      (etaleMap_comp E eℓ π₁ (C.b y₁ j)).trans (congrArg (fun g => etaleMap E g (C.b y₁ j)) h1)
    have hmap2 : etaleMap E eℓ
          (EtaleFramePreCover.linComb C y₂ π₂
            (fun l => schemeEtaleRingEquiv T fp' (EtaleFramePreCover.transMat C y₁ y₂ l j))) =
        EtaleFramePreCover.linComb C y₂ (schemeEtaleHom T p₂ hp₂)
          (fun l => schemeEtaleRingEquiv T fq (ℓ.appTop (EtaleFramePreCover.transMat C y₁ y₂ l j))) := by
      change E.val.map eℓ.op _ = _
      rw [EtaleFramePreCover.linComb_map, h2]
      exact congrArg (EtaleFramePreCover.linComb C y₂ (schemeEtaleHom T p₂ hp₂))
        (funext fun l => schemeEtaleRingEquiv_naturality T ℓ hℓ (EtaleFramePreCover.transMat C y₁ y₂ l j))
    exact hmap1.symm.trans ((congrArg (etaleMap E eℓ) hA'.symm).trans
      (hmap2.trans (EtaleFramePreCover.linComb_apply C y₂ (schemeEtaleHom T p₂ hp₂) _)))
  ext m k
  apply (schemeEtaleRingEquiv T fq).injective
  have hL1 : etaleMap E (schemeEtaleHom T q₁ hq₁) (C.b x₁ k) =
      ∑ l : I, schemeEtaleRingEquiv T fq (q₁₂.appTop (EtaleFramePreCover.transMat C x₁ x₂ l k)) •
        etaleMap E (schemeEtaleHom T q₂ hq₂) (C.b x₂ l) := by
    simpa only [hq₁₂_eq] using hpull q₁ q₂ hq₁ hq₂ k
  have hL2 : ∀ l : I, etaleMap E (schemeEtaleHom T q₂ hq₂) (C.b x₂ l) =
      ∑ m : I, schemeEtaleRingEquiv T fq (q₂₃.appTop (EtaleFramePreCover.transMat C x₂ x₃ m l)) •
        etaleMap E (schemeEtaleHom T q₃ hq₃) (C.b x₃ m) := fun l =>
    hpull q₂ q₃ hq₂ hq₃ l
  have hR : etaleMap E (schemeEtaleHom T q₁ hq₁) (C.b x₁ k) =
      ∑ m : I, schemeEtaleRingEquiv T fq (q₁₃.appTop (EtaleFramePreCover.transMat C x₁ x₃ m k)) •
        etaleMap E (schemeEtaleHom T q₃ hq₃) (C.b x₃ m) :=
    hpull q₁ q₃ hq₁ hq₃ k
  have hAlg : ∀ {R₀ : Type u} {R : Type (u + 1)} [CommRing R₀] [CommRing R] (φ : R₀ →+* R)
      {M : Type (u + 1)} [AddCommGroup M] [Module R M]
      (v₁ : M) (v₂ v₃ : I → M) (e : (I → R) ≃ₗ[R] M)
      (he : ∀ c, e c = ∑ i : I, c i • v₃ i)
      (A B D : Matrix I I R₀)
      (h1 : v₁ = ∑ l : I, φ (A l k) • v₂ l)
      (h2 : ∀ l : I, v₂ l = ∑ m : I, φ (B m l) • v₃ m)
      (h3 : v₁ = ∑ m : I, φ (D m k) • v₃ m),
      φ ((B * A) m k) = φ (D m k) := by
    intro R₀ R _ _ φ M _ _ v₁ v₂ v₃ e he A B D h1 h2 h3
    have hv : e (fun m => φ ((B * A) m k)) = e (fun m => φ (D m k)) := by
      rw [he, he, ← h3, h1]
      symm
      refine (Finset.sum_congr rfl fun l _ => congrArg (_ • ·) (h2 l)).trans ?_
      refine (sum_smul_sum_smul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
      refine congrArg (· • v₃ m) ?_
      rw [Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => (map_mul φ (B m l) (A l k)).symm
    exact congrFun (e.injective hv) m
  exact hAlg (M := E.val.obj (op (schemeEtaleObj T fq)))
    (schemeEtaleRingEquiv T fq).toRingHom
    (etaleMap E (schemeEtaleHom T q₁ hq₁) (C.b x₁ k))
    (fun l => etaleMap E (schemeEtaleHom T q₂ hq₂) (C.b x₂ l))
    (fun m => etaleMap E (schemeEtaleHom T q₃ hq₃) (C.b x₃ m))
    (EtaleFramePreCover.linComb C x₃ (schemeEtaleHom T q₃ hq₃))
    (EtaleFramePreCover.linComb_apply C x₃ (schemeEtaleHom T q₃ hq₃))
    ((EtaleFramePreCover.transMat C x₁ x₂).map q₁₂.appTop)
    ((EtaleFramePreCover.transMat C x₂ x₃).map q₂₃.appTop)
    ((EtaleFramePreCover.transMat C x₁ x₃).map q₁₃.appTop)
    hL1 hL2 hR

private structure EtaleFrameCover (T : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ) extends EtaleFramePreCover T E r

private def EtaleFrameCover.linComb {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T)
    {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x)) :
    (ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) ≃ₗ[
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)]
      E.val.obj (op V) :=
  EtaleFramePreCover.linComb C.toEtaleFramePreCover x h

private theorem EtaleFrameCover.linComb_apply {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T)
    {V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x))
    (c : ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) :
    EtaleFrameCover.linComb C x h c =
      ∑ k : ULift.{u} (Fin r), c k • E.val.map h.op (C.b x k) := rfl

private theorem EtaleFrameCover.linComb_map {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T)
    {V' V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (k : V' ⟶ V) (h : V ⟶ @schemeEtaleObj T (C.S x) (C.f x) (C.hf_et x))
    (c : ULift.{u} (Fin r) →
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V)) :
    E.val.map k.op (EtaleFrameCover.linComb C x h c) =
      EtaleFrameCover.linComb C x (k ≫ h)
        (fun i => (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map k.op (c i)) :=
  EtaleFramePreCover.linComb_map C.toEtaleFramePreCover x k h c

private def EtaleFrameCover.mat {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r)
    {U : Scheme.{u}} {x₁ x₂ : T} (f₁ : U ⟶ C.S x₁) (f₂ : U ⟶ C.S x₂)
    (h : f₁ ≫ C.f x₁ = f₂ ≫ C.f x₂) : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(U, ⊤) :=
  (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂).map
    (Limits.pullback.lift f₁ f₂ h).appTop

private theorem EtaleFrameCover.mat_self {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r)
    {U : Scheme.{u}} {x : T} (g : U ⟶ C.S x) :
    C.mat g g rfl = 1 := by
  let Δ : C.S x ⟶ Limits.pullback (C.f x) (C.f x) := Limits.pullback.lift (𝟙 (C.S x)) (𝟙 (C.S x)) rfl
  have hlift : Limits.pullback.lift g g rfl = g ≫ Δ := by
    apply Limits.pullback.hom_ext <;> simp [Δ]
  change (EtaleFramePreCover.transMat C.toEtaleFramePreCover x x).map
    (Limits.pullback.lift g g rfl).appTop = 1
  rw [hlift, Scheme.Hom.comp_appTop]
  ext l k
  change g.appTop (Δ.appTop (EtaleFramePreCover.transMat C.toEtaleFramePreCover x x l k)) = _
  have h1 := congrFun (congrFun (EtaleFramePreCover.transMat_self C.toEtaleFramePreCover x) l) k
  simp only [Matrix.map_apply] at h1
  rw [h1]
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk]

private theorem EtaleFrameCover.mat_comp {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r)
    {U : Scheme.{u}} {x₁ x₂ x₃ : T}
    (f₁ : U ⟶ C.S x₁) (f₂ : U ⟶ C.S x₂) (f₃ : U ⟶ C.S x₃)
    (h₁₂ : f₁ ≫ C.f x₁ = f₂ ≫ C.f x₂) (h₂₃ : f₂ ≫ C.f x₂ = f₃ ≫ C.f x₃) :
    C.mat f₂ f₃ h₂₃ * C.mat f₁ f₂ h₁₂ = C.mat f₁ f₃ (h₁₂.trans h₂₃) := by
  let P12 := Limits.pullback (C.f x₁) (C.f x₂)
  let fp12 : P12 ⟶ T := Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁
  let Q := Limits.pullback fp12 (C.f x₃)
  let q₁₂ : Q ⟶ P12 := Limits.pullback.fst fp12 (C.f x₃)
  let q₁ : Q ⟶ C.S x₁ := q₁₂ ≫ Limits.pullback.fst (C.f x₁) (C.f x₂)
  let q₂ : Q ⟶ C.S x₂ := q₁₂ ≫ Limits.pullback.snd (C.f x₁) (C.f x₂)
  let q₃ : Q ⟶ C.S x₃ := Limits.pullback.snd fp12 (C.f x₃)
  let q₂₃ : Q ⟶ Limits.pullback (C.f x₂) (C.f x₃) := Limits.pullback.lift q₂ q₃ (by
    simp [q₂, q₃, q₁₂, ← Limits.pullback.condition, fp12])
  let q₁₃ : Q ⟶ Limits.pullback (C.f x₁) (C.f x₃) := Limits.pullback.lift q₁ q₃ (by
    simpa [q₁, q₃, q₁₂, fp12] using Limits.pullback.condition)
  let ℓ : U ⟶ Q := Limits.pullback.lift (Limits.pullback.lift f₁ f₂ h₁₂) f₃ (by
    simp [fp12, h₁₂, h₂₃])
  have h12 : ℓ ≫ q₁₂ = Limits.pullback.lift f₁ f₂ h₁₂ := Limits.pullback.lift_fst _ _ _
  have h23 : ℓ ≫ q₂₃ = Limits.pullback.lift f₂ f₃ h₂₃ := by
    apply Limits.pullback.hom_ext
    · simp [q₂₃, q₂, reassoc_of% h12]
    · simp [q₂₃, q₃, ℓ]
  have h13 : ℓ ≫ q₁₃ = Limits.pullback.lift f₁ f₃ (h₁₂.trans h₂₃) := by
    apply Limits.pullback.hom_ext
    · simp [q₁₃, q₁, reassoc_of% h12]
    · simp [q₁₃, q₃, ℓ]
  have hcoc := congrArg (fun M : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(Q, ⊤) =>
    M.map ℓ.appTop) (EtaleFramePreCover.transMat_cocycle C.toEtaleFramePreCover x₁ x₂ x₃)
  rw [Matrix.map_mul] at hcoc
  have hmap : ∀ {Z : Scheme.{u}} (a : Q ⟶ Z)
      (M : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) Γ(Z, ⊤)),
      (M.map a.appTop).map ℓ.appTop = M.map (ℓ ≫ a).appTop := by
    intro Z a M
    ext i j
    simp only [Matrix.map_apply, Scheme.Hom.comp_appTop]
    rfl
  rw [hmap, hmap, hmap, h12, h23, h13] at hcoc
  exact hcoc

private theorem EtaleFrameCover.mat_pull {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r)
    {U' U : Scheme.{u}} {x₁ x₂ : T} (g : U' ⟶ U)
    (f₁ : U ⟶ C.S x₁) (f₂ : U ⟶ C.S x₂) (h : f₁ ≫ C.f x₁ = f₂ ≫ C.f x₂)
    (gf₁ : U' ⟶ C.S x₁) (gf₂ : U' ⟶ C.S x₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (C.mat f₁ f₂ h).map g.appTop =
      C.mat gf₁ gf₂ (by rw [← hgf₁, ← hgf₂, Category.assoc, h, Category.assoc]) := by
  have hlift : g ≫ Limits.pullback.lift f₁ f₂ h =
      Limits.pullback.lift gf₁ gf₂ (by rw [← hgf₁, ← hgf₂, Category.assoc, h, Category.assoc]) := by
    apply Limits.pullback.hom_ext <;> simp [hgf₁, hgf₂]
  ext l k
  change g.appTop ((Limits.pullback.lift f₁ f₂ h).appTop
      (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂ l k)) =
    (Limits.pullback.lift gf₁ gf₂ _).appTop
      (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂ l k)
  rw [← hlift, Scheme.Hom.comp_appTop]
  rfl

private theorem EtaleFrameCover.hA_pull {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) {Q : Scheme.{u}} {x₁ x₂ : T}
    (q₁ : Q ⟶ C.S x₁) (q₂ : Q ⟶ C.S x₂) (fq : Q ⟶ T) [Etale fq]
    (hq₁ : q₁ ≫ C.f x₁ = fq) (hq₂ : q₂ ≫ C.f x₂ = fq) (k : ULift.{u} (Fin r)) :
    have := C.hf_et x₁
    have := C.hf_et x₂
    E.val.map (schemeEtaleHom T q₁ hq₁).op (C.b x₁ k) =
      ∑ l : ULift.{u} (Fin r),
        schemeEtaleRingEquiv T fq (C.mat q₁ q₂ (hq₁.trans hq₂.symm) l k) •
          E.val.map (schemeEtaleHom T q₂ hq₂).op (C.b x₂ l) :=
  EtaleFramePreCover.transMat_pull C.toEtaleFramePreCover q₁ q₂ fq hq₁ hq₂ k

private theorem exists_etaleFramePreCover {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r) :
    Nonempty (EtaleFramePreCover T E r) := by
  classical
  let hT := schemeStack_isDeligneMumford T
  let Y := (schemeStack T).toSchPseudofunctor
  let B := structureSheafCommRing Y
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let eComp := structureSheafComparison (schemeStack T)
  obtain ⟨q₀, hq₀, hRank₀⟩ := hE.exists_frames
  obtain ⟨q₁, hq₁, e₀₁, -, g₁⟩ :=
    projectiveBundleTestEtalePullback_restrictScalarsTransport eComp _ q₀ hq₀
  obtain ⟨q, hq, e₁₂, -, g₂⟩ :=
    projectiveBundleTestEtalePullback_moduleIsoTransport
      ((sheafRestrictEquiv eComp).counitIso.app E) q₁ hq₁
  have hRank : ∀ i : q.I, Nonempty ((q.generators i).I ≃ Fin r) := fun i => by
    obtain ⟨a⟩ := g₂ i
    obtain ⟨b⟩ := g₁ (e₁₂ i)
    obtain ⟨c⟩ := hRank₀ (e₀₁ (e₁₂ i))
    exact ⟨a.trans (b.trans c)⟩
  have hpoint : ∀ x : T,
      ∃ (S_x : Scheme.{u}) (f_x : S_x ⟶ T) (hf_x : Etale f_x)
        (y_x : S_x) (_ : f_x y_x = x) (i_x : q.I),
        Nonempty (@schemeEtaleObj T S_x f_x hf_x ⟶ q.X i_x) := by
    intro x
    let px : Points (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T).obj :=
      Points.mk ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        T.fromSpecResidueField x⟩
    obtain ⟨Q, g, hrep, hget, hmem, y, hy⟩ :=
      etaleTopology_has_pointwise_scheme_lift Y (q.coversTop chart) px
    obtain ⟨i_x, ⟨k_x⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hmem
    let S_x : Scheme.{u} := Q.V.obj.reprX
    let e_x : Q.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_x :=
      ObjectProperty.isoMk _ Q.V.obj.reprW.symm
    let f_x : S_x ⟶ T :=
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage (e_x.inv ≫ EtaleSiteHom.φ g)
    have hf_map : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f_x =
        e_x.inv ≫ EtaleSiteHom.φ g :=
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_preimage _
    have het_inv : IsEtaleSpaceHom e_x.inv := by
      refine isEtaleSpaceHom_of_isPullback e_x.inv (fun A t => ?_)
      refine ⟨yoneda.obj A, TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _,
        t ≫ e_x.hom.hom, yoneda.map (𝟙 A), ?_, ?_⟩
      · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
      · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 A)).2
          (inferInstance : Etale (𝟙 A))
    have hf_et : Etale f_x :=
      (schemeYoneda_morphism_isEtale_iff T S_x f_x).2
        (hf_map ▸ isEtaleSpaceHom_comp _ _ het_inv hget)
    have : Etale f_x := hf_et
    let p_x : schemeEtaleObj T f_x ⟶ chart := schemeEtaleHom T f_x (Category.comp_id f_x)
    obtain ⟨l_x, _⟩ := etaleSiteHom_exists_lift p_x g e_x.inv hf_map.symm
    let y' : Points (yoneda.obj S_x) := Points.map e_x.hom.hom y
    have hy' : f_x (pointOfYoneda y') = x := by
      rw [← pointOfYoneda_map f_x y']
      have hmap : Points.map (yoneda.map f_x) y' = px := by
        change Points.map (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map f_x).hom
          (Points.map e_x.hom.hom y) = px
        rw [← pointsMap_comp, hf_map]
        have hcancel : e_x.hom.hom ≫ (e_x.inv ≫ EtaleSiteHom.φ g).hom = (EtaleSiteHom.φ g).hom := by
          change (e_x.hom ≫ e_x.inv ≫ EtaleSiteHom.φ g).hom = (EtaleSiteHom.φ g).hom
          rw [Iso.hom_inv_id_assoc]
        exact (congrArg (fun m => Points.map m y) hcancel).trans hy
      rw [hmap]
      exact pointOfYoneda_fromSpecResidueField x
    exact ⟨S_x, f_x, hf_et, pointOfYoneda y', hy', i_x, ⟨l_x ≫ k_x⟩⟩
  choose S f hf_et y_pt hy_pt i_idx m_hom using hpoint
  have (x : T) : Etale (f x) := hf_et x
  let I : Type u := ULift.{u} (Fin r)
  let α (x : T) : I ≃ (q.generators (i_idx x)).I :=
    Equiv.ulift.trans (Classical.choice (hRank (i_idx x))).symm
  let b (x : T) (k : I) : E.val.obj (op (schemeEtaleObj T (f x))) :=
    ((q.generators (i_idx x)).s (α x k)).eval (op (Over.mk (m_hom x).some))
  have b_map : ∀ (x : T) {V : AlgebraicSpaceEtaleObject Y}
      (h : V ⟶ schemeEtaleObj T (f x)) (k : I),
      E.val.map h.op (b x k) =
        ((q.generators (i_idx x)).s (α x k)).eval (op (Over.mk (h ≫ (m_hom x).some))) := by
    intro x V h k
    let φh : Over.mk (h ≫ (m_hom x).some) ⟶ Over.mk (m_hom x).some := Over.homMk h rfl
    exact PresheafOfModules.sections_property ((q.generators (i_idx x)).s (α x k)) φh.op
  have linComb_bijective : ∀ (x : T) {V : AlgebraicSpaceEtaleObject Y}
      (h : V ⟶ schemeEtaleObj T (f x)),
      Function.Bijective
        (fun c : I → B.obj.obj (op V) => ∑ k : I, c k • E.val.map h.op (b x k)) := by
    intro x V h
    let _ : Fintype (q.generators (i_idx x)).I := Fintype.ofEquiv I (α x)
    have hbij := TauCeti.SheafOfModules.bijective_linearCombination_of_isIso
      (R := B.over (q.X (i_idx x))) (M := E.over (q.X (i_idx x)))
      (hs := hq.isIso (i_idx x))
      (q.generators (i_idx x)).s (op (Over.mk (h ≫ (m_hom x).some)))
    let eFun : (I → B.obj.obj (op V)) ≃
        ((q.generators (i_idx x)).I → (B.over (q.X (i_idx x))).obj.obj
          (op (Over.mk (h ≫ (m_hom x).some)))) :=
      Equiv.arrowCongr (α x) (Equiv.refl _)
    have hcomp : (fun c : I → B.obj.obj (op V) => ∑ k : I, c k • E.val.map h.op (b x k)) =
        ⇑(Fintype.linearCombination ((B.over (q.X (i_idx x))).obj.obj
            (op (Over.mk (h ≫ (m_hom x).some))))
          (M := PresheafOfModulesOfCommRing.obj (R := (B.over (q.X (i_idx x))).obj)
            (E.over (q.X (i_idx x))).val (op (Over.mk (h ≫ (m_hom x).some))))
          fun j => ((q.generators (i_idx x)).s j).eval (op (Over.mk (h ≫ (m_hom x).some)))) ∘
          eFun := by
      funext c
      simp only [Function.comp_apply, Fintype.linearCombination_apply]
      refine (Finset.sum_congr rfl fun k _ => by rw [b_map x h k]).trans ?_
      refine Fintype.sum_equiv (α x) _ _ fun k => ?_
      change c k • _ = eFun c (α x k) • _
      have hck : eFun c (α x k) = c k := by
        change c ((α x).symm (α x k)) = c k
        rw [Equiv.symm_apply_apply]
      rw [hck]
      rfl
    rw [hcomp]
    exact hbij.comp eFun.bijective
  exact ⟨⟨S, f, hf_et, y_pt, hy_pt, b, linComb_bijective⟩⟩

private theorem exists_etaleFrameCover {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r) :
    Nonempty (EtaleFrameCover T E r) := by
  obtain ⟨P⟩ := exists_etaleFramePreCover E r hE
  exact ⟨⟨P⟩⟩

private def etaleFrameCover_descentData {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) :
    Descent.qcohPseudofunctor.{u}.DescentData C.f :=
  let I : Type u := ULift.{u} (Fin r)
  { obj := fun x =>
      (FiniteLocallyFreeSheaf.toQuasicoherent (C.S x)).obj (FiniteLocallyFreeSheaf.free (C.S x) I)
    hom := fun {U} _ {x₁ x₂} f₁ f₂ hf₁ hf₂ => ObjectProperty.homMk
      ((pullbackFreeIso f₁ I).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
        (pullbackFreeIso f₂ I).inv)
    hom_self := fun {U} _ {x} g _ => by
      apply ObjectProperty.hom_ext
      change (pullbackFreeIso g I).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat g g rfl)).hom ≫
        (pullbackFreeIso g I).inv = 𝟙 _
      rw [C.mat_self, FiniteLocallyFreeSheaf.freeMatrixHom_one]
      change (pullbackFreeIso g I).hom ≫ 𝟙 _ ≫ (pullbackFreeIso g I).inv = 𝟙 _
      rw [Category.id_comp, Iso.hom_inv_id]
    hom_comp := fun {U} _ {x₁ x₂ x₃} f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
      apply ObjectProperty.hom_ext
      change ((pullbackFreeIso f₁ I).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
          (pullbackFreeIso f₂ I).inv) ≫
        ((pullbackFreeIso f₂ I).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₂ f₃ (hf₂.trans hf₃.symm))).hom ≫
          (pullbackFreeIso f₃ I).inv) =
        (pullbackFreeIso f₁ I).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₃ (hf₁.trans hf₃.symm))).hom ≫
          (pullbackFreeIso f₃ I).inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      have hmul : (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₂ f₃ (hf₂.trans hf₃.symm))).hom =
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₃ (hf₁.trans hf₃.symm))).hom := by
        rw [← C.mat_comp f₁ f₂ f₃ (hf₁.trans hf₂.symm) (hf₂.trans hf₃.symm),
          FiniteLocallyFreeSheaf.freeMatrixHom_mul]
        rfl
      rw [reassoc_of% hmul]
    pullHom_hom := fun {U' U} g _ _ _ {x₁ x₂} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
      apply ObjectProperty.hom_ext
      refine (Descent.qcohPseudofunctor_pullHom_hom
        (M₁ := (FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₁)).obj (FiniteLocallyFreeSheaf.free (C.S x₁) I))
        (M₂ := (FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₂)).obj (FiniteLocallyFreeSheaf.free (C.S x₂) I))
        _ g gf₁ gf₂ hgf₁ hgf₂).trans ?_
      refine (Descent.modulesPseudofunctor_pullHom _ g gf₁ gf₂ hgf₁ hgf₂).trans ?_
      erw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
        Functor.map_comp (Scheme.Modules.pullback g) (pullbackFreeIso f₁ I).hom
          ((FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
            (pullbackFreeIso f₂ I).inv),
        Functor.map_comp (Scheme.Modules.pullback g)
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom
          (pullbackFreeIso f₂ I).inv]
      have hR : (pullbackFreeIso g I).inv ≫
          (Scheme.Modules.pullback g).map (pullbackFreeIso f₂ I).inv ≫
          (Scheme.Modules.pullbackComp g f₂).hom.app (FiniteLocallyFreeSheaf.free (C.S x₂) I).obj ≫
          (Scheme.Modules.pullbackCongr hgf₂).hom.app (FiniteLocallyFreeSheaf.free (C.S x₂) I).obj =
          (pullbackFreeIso gf₂ I).inv := by
        refine ((Iso.eq_comp_inv _).2 ?_).trans (Category.id_comp _)
        have h := pullbackComp_pullbackObjFreeIso g f₂ gf₂ hgf₂ I
        rw [← h]
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
          Iso.inv_hom_id_map_assoc, Iso.inv_hom_id, Category.comp_id]
      have hM : (Scheme.Modules.pullback g).map
            (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom ≫
            (pullbackFreeIso g I).hom =
          (pullbackFreeIso g I).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom ((C.mat f₁ f₂ (hf₁.trans hf₂.symm)).map g.appTop)).hom :=
        FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom
          g (C.mat f₁ f₂ (hf₁.trans hf₂.symm))
      have hM' : (Scheme.Modules.pullback g).map
          (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat f₁ f₂ (hf₁.trans hf₂.symm))).hom =
          (pullbackFreeIso g I).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom ((C.mat f₁ f₂ (hf₁.trans hf₂.symm)).map g.appTop)).hom ≫
          (pullbackFreeIso g I).inv := by
        rw [← Category.assoc, ← hM, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      erw [hM']
      try simp only [Category.assoc]
      have hR2 : (pullbackFreeIso g I).inv ≫
          (Scheme.Modules.pullback g).map (pullbackFreeIso f₂ I).inv ≫
          (Scheme.Modules.pullbackComp g f₂).hom.app
            ((FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₂)).obj
              (FiniteLocallyFreeSheaf.free (C.S x₂) I)).obj ≫
          (Scheme.Modules.pullbackCongr hgf₂).hom.app
            ((FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₂)).obj
              (FiniteLocallyFreeSheaf.free (C.S x₂) I)).obj =
          (pullbackFreeIso gf₂ I).inv := hR
      have hL2 : (Scheme.Modules.pullbackCongr hgf₁).inv.app
            ((FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₁)).obj
              (FiniteLocallyFreeSheaf.free (C.S x₁) I)).obj ≫
          (Scheme.Modules.pullbackComp g f₁).inv.app
            ((FiniteLocallyFreeSheaf.toQuasicoherent (C.S x₁)).obj
              (FiniteLocallyFreeSheaf.free (C.S x₁) I)).obj ≫
          (Scheme.Modules.pullback g).map (pullbackFreeIso f₁ I).hom ≫
          (pullbackFreeIso g I).hom =
          (pullbackFreeIso gf₁ I).hom := pullbackComp_pullbackObjFreeIso g f₁ gf₁ hgf₁ I
      erw [ObjectProperty.homMk_hom]
      rw [hR2, C.mat_pull g f₁ f₂ (hf₁.trans hf₂.symm) gf₁ gf₂ hgf₁ hgf₂, reassoc_of% hL2]
      exact Eq.symm (ObjectProperty.homMk_hom _) }

private theorem etaleFrameCover_descend {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) :
    ∃ (model : FiniteLocallyFreeSheaf T),
      FiniteLocallyFreeSheaf.isConstantRank T r model ∧
      ∃ θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
          (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj,
        ∀ {Z : Scheme.{u}} {x₁ x₂ : T} (z₁ : Z ⟶ C.S x₁) (z₂ : Z ⟶ C.S x₂)
          (h : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂),
          (Scheme.Modules.pullbackComp z₁ (C.f x₁)).inv.app model.obj ≫
            (Scheme.Modules.pullback z₁).map (θ x₁).hom ≫
            (pullbackFreeIso z₁ (ULift.{u} (Fin r))).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom =
          (Scheme.Modules.pullbackCongr h).hom.app model.obj ≫
            (Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app model.obj ≫
            (Scheme.Modules.pullback z₂).map (θ x₂).hom ≫
            (pullbackFreeIso z₂ (ULift.{u} (Fin r))).hom := by
  let I : Type u := ULift.{u} (Fin r)
  let D := etaleFrameCover_descentData C
  have hf_etale_sieve : Sieve.ofArrows C.S C.f ∈ Scheme.etaleTopology T := by
    let 𝒰 : Scheme.Cover (Scheme.precoverage @Etale) T :=
      Scheme.Cover.mkOfCovers T C.S C.f (fun x => ⟨x, C.y_pt x, C.hy_pt x⟩) (fun x => C.hf_et x)
    exact Precoverage.generate_mem_toGrothendieck 𝒰.mem₀
  have hf_fpqc : Sieve.ofArrows C.S C.f ∈ Scheme.fpqcTopology T :=
    Scheme.proetaleTopology_le_fpqcTopology T
      (Scheme.etaleTopology_le_proetaleTopology T hf_etale_sieve)
  have := Descent.qcohPseudofunctor.isEquivalence_toDescentData C.f hf_fpqc
  let Fdesc := Descent.qcohPseudofunctor.toDescentData C.f
  let M : QuasicoherentSheaf T := Fdesc.objPreimage D
  let eD : Fdesc.obj M ≅ D := Fdesc.objObjPreimageIso D
  have : M.obj.IsQuasicoherent := M.property
  let θ (x : T) : (Scheme.Modules.pullback (C.f x)).obj M.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) I).obj :=
    ((SheafOfModules.isQuasicoherent (C.S x).ringCatSheaf).ι).mapIso
      (Pseudofunctor.DescentData.isoApp eD x)
  have hLF : Scheme.Modules.isFiniteLocallyFree T M.obj :=
    isFiniteLocallyFree_of_forall_pullback_of_mem_fpqcTopology C.f hf_fpqc M.obj fun x =>
      (Scheme.Modules.isFiniteLocallyFree (C.S x)).prop_of_iso (θ x).symm
        (FiniteLocallyFreeSheaf.free (C.S x) I).property
  let model : FiniteLocallyFreeSheaf T := ⟨M.obj, hLF⟩
  have hRankModel : FiniteLocallyFreeSheaf.isConstantRank T r model := by
    rw [FiniteLocallyFreeSheaf.isConstantRank_iff]
    intro x
    have h1 := FiniteLocallyFreeSheaf.rank_pullback_apply (C.f x) model (C.y_pt x)
    rw [C.hy_pt x] at h1
    have h2 := congrArg (fun lc : LocallyConstant (C.S x) ℕ => lc (C.y_pt x))
      (FiniteLocallyFreeSheaf.rank_eq_of_iso
        (E := (FiniteLocallyFreeSheaf.pullback (C.f x)).obj model)
        (F := FiniteLocallyFreeSheaf.free (C.S x) I)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (C.f x) model) ≪≫ θ x))
    rw [← h1, h2, FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_ulift, Nat.card_fin]
  refine ⟨model, hRankModel, θ, fun {Z} {x₁ x₂} z₁ z₂ h => ?_⟩
  have hcomm := congrArg InducedCategory.Hom.hom (eD.hom.comm (z₁ ≫ C.f x₁) z₁ z₂ rfl h.symm)
  have hD1 : ((Fdesc.obj M).hom (z₁ ≫ C.f x₁) z₁ z₂ rfl h.symm).hom =
      (Scheme.Modules.pullbackComp z₁ (C.f x₁)).hom.app M.obj ≫
      (Scheme.Modules.pullbackCongr h).hom.app M.obj ≫
      (Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app M.obj := by
    have hcongr_symm : ∀ {a b : Z ⟶ T} (hab : a = b),
        (Scheme.Modules.pullbackCongr hab.symm).inv.app M.obj =
          (Scheme.Modules.pullbackCongr hab).hom.app M.obj := by
      intro a b hab; subst hab; rfl
    have h₁ := Descent.qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom (C.f x₁) z₁ (z₁ ≫ C.f x₁) rfl M
    have h₂ := Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom (C.f x₂) z₂ (z₁ ≫ C.f x₁) h.symm M
    rw [hcongr_symm h] at h₂
    have e : (Scheme.Modules.pullbackCongr (rfl : z₁ ≫ C.f x₁ = z₁ ≫ C.f x₁)).hom.app M.obj = 𝟙 _ := rfl
    rw [e, Category.comp_id] at h₁
    exact (InducedCategory.comp_hom _ _).trans (congrArg₂ (· ≫ ·) h₁ h₂)
  have hD2 : (D.hom (z₁ ≫ C.f x₁) z₁ z₂ rfl h.symm).hom =
      (pullbackFreeIso z₁ I).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom ≫
      (pullbackFreeIso z₂ I).inv := rfl
  have hcomm' : (Scheme.Modules.pullback z₁).map (θ x₁).hom ≫
      (pullbackFreeIso z₁ I).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom ≫
      (pullbackFreeIso z₂ I).inv =
      (Scheme.Modules.pullbackComp z₁ (C.f x₁)).hom.app M.obj ≫
      (Scheme.Modules.pullbackCongr h).hom.app M.obj ≫
      (Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app M.obj ≫
      (Scheme.Modules.pullback z₂).map (θ x₂).hom := by
    have hθhom : ∀ x : T, (θ x).hom = (eD.hom.hom x).hom := by
      intro x
      show (((SheafOfModules.isQuasicoherent (C.S x).ringCatSheaf).ι).mapIso
        (Pseudofunctor.DescentData.isoApp eD x)).hom = _
      erw [Functor.mapIso_hom, Pseudofunctor.DescentData.isoApp_hom, ObjectProperty.ι_map]
    have hcomp_eq : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {X Y₁ Y₂ W : 𝒞}
        {a a' : X ⟶ Y₁} {b b' : Y₁ ⟶ W} {c c' : X ⟶ Y₂} {d d' : Y₂ ⟶ W},
        a ≫ b = c ≫ d → a = a' → b = b' → c = c' → d = d' → a' ≫ b' = c' ≫ d' := by
      rintro 𝒞 _ X Y₁ Y₂ W a _ b _ c _ d _ hEq rfl rfl rfl rfl; exact hEq
    have h0 := (InducedCategory.comp_hom _ _).symm.trans (hcomm.trans (InducedCategory.comp_hom _ _))
    have ha := (Descent.qcohPseudofunctor_map_toFunctor_map_hom z₁.op.toLoc (eD.hom.hom x₁)).trans
      (congrArg (Scheme.Modules.pullback z₁).map (hθhom x₁).symm)
    have hd := (Descent.qcohPseudofunctor_map_toFunctor_map_hom z₂.op.toLoc (eD.hom.hom x₂)).trans
      (congrArg (Scheme.Modules.pullback z₂).map (hθhom x₂).symm)
    have hraw := hcomp_eq h0 ha hD2 hD1 hd
    exact hraw.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))
  have hCat : ∀ {𝒞 : Type (u + 1)} [Category.{u} 𝒞]
      {A A' B B' C₁ C₂ D₁ : 𝒞}
      (e₁ : B ≅ A) (e₂ : C₂ ≅ D₁)
      (u : B ⟶ C₁) (v : C₁ ⟶ D₁) (w : D₁ ⟶ D₁)
      (p₁ : A ⟶ A') (p₂ : A' ⟶ B') (p₃ : B' ⟶ C₂),
      u ≫ v ≫ w ≫ e₂.inv = e₁.hom ≫ p₁ ≫ p₂ ≫ p₃ →
      e₁.inv ≫ u ≫ v ≫ w = p₁ ≫ p₂ ≫ p₃ ≫ e₂.hom := by
    intro 𝒞 _ A A' B B' C₁ C₂ D₁ e₁ e₂ u v w p₁ p₂ p₃ hEq
    have := congrArg (fun φ => e₁.inv ≫ φ ≫ e₂.hom) hEq
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using this
  exact hCat
    ((Scheme.Modules.pullbackComp z₁ (C.f x₁)).app M.obj)
    (pullbackFreeIso z₂ I)
    ((Scheme.Modules.pullback z₁).map (θ x₁).hom)
    (pullbackFreeIso z₁ I).hom
    (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom
    ((Scheme.Modules.pullbackCongr h).hom.app M.obj)
    ((Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app M.obj)
    ((Scheme.Modules.pullback z₂).map (θ x₂).hom)
    hcomm'

private def coordIsoM {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x) :
    (Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free Z (ULift.{u} (Fin r))).obj :=
  { hom := (Scheme.Modules.pullbackComp z (C.f x)).inv.app model.obj
    inv := (Scheme.Modules.pullbackComp z (C.f x)).hom.app model.obj
    hom_inv_id := (Scheme.Modules.pullbackComp z (C.f x)).inv_hom_id_app model.obj
    inv_hom_id := (Scheme.Modules.pullbackComp z (C.f x)).hom_inv_id_app model.obj } ≪≫
    (Scheme.Modules.pullback z).mapIso (θ x) ≪≫
    pullbackFreeIso z (ULift.{u} (Fin r))

private def coordM {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    (s : Γ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj, ⊤)) :
    ULift.{u} (Fin r) → Γ(Z, ⊤) :=
  FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin r))
    ((unitHomEquivTop' ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj)).symm s ≫
      (coordIsoM C model θ x z).hom)

private theorem coordM_bijective {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x) :
    Function.Bijective (coordM C model θ x z) :=
  (FiniteLocallyFreeSheaf.unitHomFreeEquiv Z (ULift.{u} (Fin r))).bijective.comp
    ((coordIsoM C model θ x z).homToEquiv.bijective.comp (unitHomEquivTop' _).symm.bijective)

private theorem coordM_add {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    (s₁ s₂ : Γ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj, ⊤)) :
    coordM C model θ x z (s₁ + s₂) = coordM C model θ x z s₁ + coordM C model θ x z s₂ := by
  dsimp only [coordM]
  rw [unitHomEquivTop'_symm_add, Preadditive.add_comp, map_add]

private theorem coordM_smul {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x) (c : Γ(Z, ⊤))
    (s : Γ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj, ⊤)) :
    coordM C model θ x z (c • s) = c • coordM C model θ x z s := by
  dsimp only [coordM]
  rw [unitHomEquivTop'_symm_smul, Category.assoc,
    FiniteLocallyFreeSheaf.unitHomFreeEquiv_globalSectionsSmul_comp]

private theorem coordM_restrict {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (x : T) {Z' Z : Scheme.{u}} (g : Z' ⟶ Z) (z : Z ⟶ C.S x)
    (s : Γ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj, ⊤)) :
    coordM C model θ x (g ≫ z) (Scheme.Modules.bigSectionsRestrict model.obj
      (Over.homMk g (by simp) : Over.mk ((g ≫ z) ≫ C.f x) ⟶ Over.mk (z ≫ C.f x)) s) =
      fun k => g.appTop (coordM C model θ x z s k) := by
  let I : Type u := ULift.{u} (Fin r)
  let m : Over.mk ((g ≫ z) ≫ C.f x) ⟶ Over.mk (z ≫ C.f x) := Over.homMk g (by simp)
  have hbig := Scheme.Modules.bigSectionsEquiv_bigSectionsRestrict model.obj m s
  rw [Descent.modulesPseudofunctor_pullHom] at hbig
  have hbig_eq : ∀ (U : Over T) (v : Γ((Scheme.Modules.pullback U.hom).obj model.obj, ⊤)),
      model.obj.bigSectionsEquiv U v =
        (Scheme.Modules.pullbackObjUnitIso U.hom).hom ≫
          (unitHomEquivTop' ((Scheme.Modules.pullback U.hom).obj model.obj)).symm v := by
    intro U v
    apply (model.obj.bigSectionsEquiv U).symm.injective
    rw [Equiv.symm_apply_apply, Scheme.Modules.bigSectionsEquiv_symm_apply]
    change v = ((unitHomEquivTop' _).symm v).app ⊤
      (((Scheme.Modules.pullbackObjUnitIso U.hom).inv ≫
        (Scheme.Modules.pullbackObjUnitIso U.hom).hom).app ⊤ (1 : Γ(U.left, ⊤)))
    rw [Iso.inv_hom_id]
    change v = ((unitHomEquivTop' _).symm v).app ⊤ (1 : Γ(U.left, ⊤))
    rw [← unitHomEquivTop'_apply]
    exact ((unitHomEquivTop' _).apply_symm_apply v).symm
  have hsymm :
      (unitHomEquivTop' ((Scheme.Modules.pullback ((g ≫ z) ≫ C.f x)).obj model.obj)).symm
        (Scheme.Modules.bigSectionsRestrict model.obj m s) =
      (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map
          ((unitHomEquivTop' ((Scheme.Modules.pullback (z ≫ C.f x)).obj model.obj)).symm s) ≫
        (Scheme.Modules.pullbackComp g (z ≫ C.f x)).hom.app model.obj ≫
        (Scheme.Modules.pullbackCongr (Category.assoc g z (C.f x)).symm).hom.app model.obj := by
    have h1 := congrArg ((Scheme.Modules.pullbackObjUnitIso ((g ≫ z) ≫ C.f x)).inv ≫ ·) hbig
    rw [hbig_eq] at h1
    dsimp only [m, Over.homMk_left, Over.mk_hom] at h1
    rw [Iso.inv_hom_id_assoc] at h1
    refine h1.trans ?_
    have hunit : (Scheme.Modules.pullbackObjUnitIso ((g ≫ z) ≫ C.f x)).inv ≫
        (Scheme.Modules.pullbackCongr (Category.assoc g z (C.f x)).symm).inv.app (𝟙_ T.Modules) ≫
        (Scheme.Modules.pullbackComp g (z ≫ C.f x)).inv.app (𝟙_ T.Modules) =
        (Scheme.Modules.pullbackObjUnitIso g).inv ≫
          (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso (z ≫ C.f x)).inv := by
      rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp_congr g (z ≫ C.f x)
        (Category.assoc g z (C.f x)).symm, Iso.trans_hom, NatTrans.comp_app]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      exact Category.comp_id ((Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback g).map (Scheme.Modules.pullbackObjUnitIso (z ≫ C.f x)).inv)
    rw [hbig_eq (Over.mk (z ≫ C.f x)) s]
    dsimp only [Over.mk_hom]
    rw [reassoc_of% hunit]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  have hiso : (Scheme.Modules.pullbackComp g (z ≫ C.f x)).hom.app model.obj ≫
      (Scheme.Modules.pullbackCongr (Category.assoc g z (C.f x)).symm).hom.app model.obj ≫
      (coordIsoM C model θ x (g ≫ z)).hom =
      (Scheme.Modules.pullback g).map (coordIsoM C model θ x z).hom ≫
        (pullbackFreeIso g I).hom := by
    dsimp only [coordIsoM, Iso.trans_hom, Functor.mapIso_hom]
    have hassoc : (Scheme.Modules.pullbackComp g (z ≫ C.f x)).hom.app model.obj ≫
        (Scheme.Modules.pullbackCongr (Category.assoc g z (C.f x)).symm).hom.app model.obj ≫
        (Scheme.Modules.pullbackComp (g ≫ z) (C.f x)).inv.app model.obj =
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp z (C.f x)).inv.app model.obj) ≫
          (Scheme.Modules.pullbackComp g z).hom.app ((Scheme.Modules.pullback (C.f x)).obj model.obj) := by
      have hpa := congrArg (fun φ => (Scheme.Modules.pullbackComp g (z ≫ C.f x)).hom.app model.obj ≫
        φ ≫ (Scheme.Modules.pullbackComp (g ≫ z) (C.f x)).inv.app model.obj)
        (Scheme.Modules.pseudofunctor_associativity_app g z (C.f x) model.obj)
      have hpa' : (Scheme.Modules.pullbackComp g (z ≫ C.f x)).hom.app model.obj ≫
          (Scheme.Modules.pullbackCongr (Category.assoc g z (C.f x)).symm).hom.app model.obj ≫
          (Scheme.Modules.pullbackComp (g ≫ z) (C.f x)).inv.app model.obj =
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp z (C.f x)).inv.app model.obj) ≫
          (Scheme.Modules.pullbackComp g z).hom.app ((Scheme.Modules.pullback (C.f x)).obj model.obj) ≫
          𝟙 ((Scheme.Modules.pullback (C.f x) ⋙ Scheme.Modules.pullback (g ≫ z)).obj model.obj) := by
        simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
          Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app] using hpa.symm
      exact hpa'.trans (congrArg _ (Category.comp_id _))
    have hnat : (Scheme.Modules.pullbackComp g z).hom.app ((Scheme.Modules.pullback (C.f x)).obj model.obj) ≫
        (Scheme.Modules.pullback (g ≫ z)).map (θ x).hom =
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback z).map (θ x).hom) ≫
          (Scheme.Modules.pullbackComp g z).hom.app (FiniteLocallyFreeSheaf.free (C.S x) I).obj :=
      ((Scheme.Modules.pullbackComp g z).hom.naturality (θ x).hom).symm
    have hfree : (Scheme.Modules.pullbackComp g z).hom.app (FiniteLocallyFreeSheaf.free (C.S x) I).obj ≫
        (pullbackFreeIso (g ≫ z) I).hom =
        (Scheme.Modules.pullback g).map (pullbackFreeIso z I).hom ≫
          (pullbackFreeIso g I).hom := by
      have h := congrArg ((Scheme.Modules.pullbackComp g z).hom.app
          (FiniteLocallyFreeSheaf.free (C.S x) I).obj ≫ ·)
        (pullbackComp_pullbackObjFreeIso g z (g ≫ z) rfl I)
      have hid : (Scheme.Modules.pullbackCongr (rfl : g ≫ z = g ≫ z)).inv.app
          (FiniteLocallyFreeSheaf.free (C.S x) I).obj = 𝟙 _ := rfl
      rw [hid, Category.id_comp, Iso.hom_inv_id_app_assoc] at h
      exact h.symm
    rw [reassoc_of% hassoc, reassoc_of% hnat, hfree]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  dsimp only [coordM]
  rw [hsymm]
  simp only [Category.assoc]
  rw [hiso, ← Functor.map_comp_assoc]
  exact unitHomFreeEquiv_pullback g I _

private theorem coordM_overlap {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T)
    (θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
      (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj)
    (hθ_comm : ∀ {Z : Scheme.{u}} {x₁ x₂ : T} (z₁ : Z ⟶ C.S x₁) (z₂ : Z ⟶ C.S x₂)
      (h : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂),
      (Scheme.Modules.pullbackComp z₁ (C.f x₁)).inv.app model.obj ≫
        (Scheme.Modules.pullback z₁).map (θ x₁).hom ≫
        (pullbackFreeIso z₁ (ULift.{u} (Fin r))).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom =
      (Scheme.Modules.pullbackCongr h).hom.app model.obj ≫
        (Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app model.obj ≫
        (Scheme.Modules.pullback z₂).map (θ x₂).hom ≫
        (pullbackFreeIso z₂ (ULift.{u} (Fin r))).hom)
    {Z : Scheme.{u}} {x₁ x₂ : T} (z₁ : Z ⟶ C.S x₁) (z₂ : Z ⟶ C.S x₂)
    (h : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂)
    (s : Γ((Scheme.Modules.pullback (z₁ ≫ C.f x₁)).obj model.obj, ⊤)) :
    coordM C model θ x₂ z₂ (((Scheme.Modules.pullbackCongr h).hom.app model.obj).app ⊤ s) =
      C.mat z₁ z₂ h *ᵥ coordM C model θ x₁ z₁ s := by
  dsimp only [coordM]
  have hiso_eq : (coordIsoM C model θ x₁ z₁).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom =
      (Scheme.Modules.pullbackCongr h).hom.app model.obj ≫ (coordIsoM C model θ x₂ z₂).hom := by
    simpa only [coordIsoM, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using hθ_comm z₁ z₂ h
  rw [unitHomEquivTop'_symm_comp, Category.assoc, ← hiso_eq, ← Category.assoc,
    FiniteLocallyFreeSheaf.unitHomFreeEquiv_comp_freeMatrixHom]


private def coordE {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    [Etale (z ≫ C.f x)] (t : E.val.obj (op (schemeEtaleObj T (z ≫ C.f x)))) :
    ULift.{u} (Fin r) → Γ(Z, ⊤) :=
  have := C.hf_et x
  fun k => (schemeEtaleRingEquiv T (z ≫ C.f x)).symm
    ((EtaleFrameCover.linComb C x (schemeEtaleHom T z rfl)).symm t k)

private theorem coordE_bijective {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    [Etale (z ≫ C.f x)] :
    Function.Bijective (coordE C x z) := by
  have := C.hf_et x
  have h : coordE C x z =
      (Equiv.arrowCongr (Equiv.refl (ULift.{u} (Fin r)))
        (schemeEtaleRingEquiv T (z ≫ C.f x)).symm.toEquiv) ∘
        (EtaleFrameCover.linComb C x (schemeEtaleHom T z rfl)).symm := rfl
  rw [h]
  exact (Equiv.arrowCongr (Equiv.refl _)
    (schemeEtaleRingEquiv T (z ≫ C.f x)).symm.toEquiv).bijective.comp
    (EtaleFrameCover.linComb C x (schemeEtaleHom T z rfl)).symm.bijective

private theorem coordE_add {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    [Etale (z ≫ C.f x)] (t₁ t₂ : E.val.obj (op (schemeEtaleObj T (z ≫ C.f x)))) :
    coordE C x z (t₁ + t₂) = coordE C x z t₁ + coordE C x z t₂ := by
  funext k
  simp [coordE]

private theorem coordE_smul {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T) {Z : Scheme.{u}} (z : Z ⟶ C.S x)
    [Etale (z ≫ C.f x)] (c : Γ(Z, ⊤))
    (t : E.val.obj (op (schemeEtaleObj T (z ≫ C.f x)))) :
    coordE C x z (schemeEtaleRingEquiv T (z ≫ C.f x) c • t) = c • coordE C x z t := by
  funext k
  simp [coordE]

private theorem coordE_restrict {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (x : T) {Z' Z : Scheme.{u}} (g : Z' ⟶ Z)
    (z : Z ⟶ C.S x) [Etale (z ≫ C.f x)] [Etale ((g ≫ z) ≫ C.f x)]
    (t : E.val.obj (op (schemeEtaleObj T (z ≫ C.f x)))) :
    coordE C x (g ≫ z)
      (etaleMap E (schemeEtaleHom T g (Category.assoc g z (C.f x)).symm) t) =
      fun k => g.appTop (coordE C x z t k) := by
  have := C.hf_et x
  funext k
  apply (schemeEtaleRingEquiv T ((g ≫ z) ≫ C.f x)).injective
  have hvec : EtaleFrameCover.linComb C x (schemeEtaleHom T (g ≫ z) rfl)
        (fun l => schemeEtaleRingEquiv T ((g ≫ z) ≫ C.f x) (coordE C x (g ≫ z)
          (etaleMap E (schemeEtaleHom T g (Category.assoc g z (C.f x)).symm) t) l)) =
      EtaleFrameCover.linComb C x (schemeEtaleHom T (g ≫ z) rfl)
        (fun l => schemeEtaleRingEquiv T ((g ≫ z) ≫ C.f x) (g.appTop (coordE C x z t l))) := by
    have hL : EtaleFrameCover.linComb C x (schemeEtaleHom T (g ≫ z) rfl)
          (fun l => schemeEtaleRingEquiv T ((g ≫ z) ≫ C.f x) (coordE C x (g ≫ z)
            (etaleMap E (schemeEtaleHom T g (Category.assoc g z (C.f x)).symm) t) l)) =
        etaleMap E (schemeEtaleHom T g (Category.assoc g z (C.f x)).symm) t := by
      simp [coordE]
    have hR : E.val.map (schemeEtaleHom T g (Category.assoc g z (C.f x)).symm).op
          (EtaleFrameCover.linComb C x (schemeEtaleHom T z rfl)
            (fun l => schemeEtaleRingEquiv T (z ≫ C.f x) (coordE C x z t l))) =
        EtaleFrameCover.linComb C x (schemeEtaleHom T (g ≫ z) rfl)
          (fun l => schemeEtaleRingEquiv T ((g ≫ z) ≫ C.f x) (g.appTop (coordE C x z t l))) := by
      rw [EtaleFrameCover.linComb_map, ← schemeEtaleHom_comp]
      congr 1
      funext l
      exact schemeEtaleRingEquiv_naturality T g (Category.assoc g z (C.f x)).symm (coordE C x z t l)
    have ht : EtaleFrameCover.linComb C x (schemeEtaleHom T z rfl)
        (fun l => schemeEtaleRingEquiv T (z ≫ C.f x) (coordE C x z t l)) = t := by
      simp [coordE]
    rw [hL]
    change E.val.map _ t = _
    rw [← hR, ht]
  exact congrFun ((EtaleFrameCover.linComb C x (schemeEtaleHom T (g ≫ z) rfl)).injective hvec) k

private theorem coordE_overlap {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r)
    {Z : Scheme.{u}} {x₁ x₂ : T} (z₁ : Z ⟶ C.S x₁) (z₂ : Z ⟶ C.S x₂)
    (h : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂) [Etale (z₁ ≫ C.f x₁)] [Etale (z₂ ≫ C.f x₂)]
    (t : E.val.obj (op (schemeEtaleObj T (z₁ ≫ C.f x₁)))) :
    coordE C x₂ z₂ (etaleMap E
        (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
          (by rw [Category.id_comp, h])) t) =
      C.mat z₁ z₂ h *ᵥ coordE C x₁ z₁ t := by
  have := C.hf_et x₁
  have := C.hf_et x₂
  funext l
  apply (schemeEtaleRingEquiv T (z₂ ≫ C.f x₂)).injective
  have hhom : schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
        (by rw [Category.id_comp, h]) ≫ schemeEtaleHom T z₁ rfl =
      schemeEtaleHom T z₁ h := by
    rw [← schemeEtaleHom_comp]
    refine schemeEtaleHom_ext T _ _ ?_
    change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 Z ≫ z₁) =
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₁
    rw [Category.id_comp]
  have hL : EtaleFrameCover.linComb C x₂ (schemeEtaleHom T z₂ rfl)
      (fun j => schemeEtaleRingEquiv T (z₂ ≫ C.f x₂)
        (coordE C x₂ z₂ (etaleMap E (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
          (by rw [Category.id_comp, h])) t) j)) =
      etaleMap E (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
        (by rw [Category.id_comp, h])) t := by
    simp [coordE]
  have ht : EtaleFrameCover.linComb C x₁ (schemeEtaleHom T z₁ rfl)
      (fun k => schemeEtaleRingEquiv T (z₁ ≫ C.f x₁) (coordE C x₁ z₁ t k)) = t := by
    simp [coordE]
  have hmap : etaleMap E (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
        (by rw [Category.id_comp, h])) t =
      EtaleFrameCover.linComb C x₁
        (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
          (by rw [Category.id_comp, h]) ≫ schemeEtaleHom T z₁ rfl)
        (fun k => (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map
          (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
            (by rw [Category.id_comp, h])).op
          (schemeEtaleRingEquiv T (z₁ ≫ C.f x₁) (coordE C x₁ z₁ t k))) := by
    have hgen : ∀ {V' V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
        (k : V' ⟶ V) (hψ : V ⟶ @schemeEtaleObj T (C.S x₁) (C.f x₁) (C.hf_et x₁))
        (c : ULift.{u} (Fin r) →
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj (op V))
        (s : E.val.obj (op V)), EtaleFrameCover.linComb C x₁ hψ c = s →
        etaleMap E k s = EtaleFrameCover.linComb C x₁ (k ≫ hψ)
          (fun i => (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map k.op (c i)) := by
      intro V' V k hψ c s hs; subst hs; exact EtaleFrameCover.linComb_map C x₁ k hψ c
    exact hgen _ _ _ t ht
  have hR1 : etaleMap E (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
        (by rw [Category.id_comp, h])) t =
      EtaleFrameCover.linComb C x₁ (schemeEtaleHom T z₁ h)
        (fun k => schemeEtaleRingEquiv T (z₂ ≫ C.f x₂) (coordE C x₁ z₁ t k)) :=
    hmap.trans ((congrArg (fun g => EtaleFrameCover.linComb C x₁ g _) hhom).trans
      (congrArg (EtaleFrameCover.linComb C x₁ (schemeEtaleHom T z₁ h)) (funext fun k =>
        (schemeEtaleRingEquiv_naturality T (𝟙 Z) (by rw [Category.id_comp, h])
          (coordE C x₁ z₁ t k)).trans (by rw [Scheme.Hom.id_appTop]; rfl))))
  have hdef : ∀ (y₁ y₂ : T) (k : ULift.{u} (Fin r)),
      have := C.hf_et y₁
      have := C.hf_et y₂
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
      have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
      etaleMap E (schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl) (C.b y₁ k) =
        ∑ j : ULift.{u} (Fin r),
          schemeEtaleRingEquiv T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁)
              (EtaleFramePreCover.transMat C.toEtaleFramePreCover y₁ y₂ j k) •
            etaleMap E (schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂))
              Limits.pullback.condition.symm) (C.b y₂ j) := by
    intro y₁ y₂ k
    have := C.hf_et y₁
    have := C.hf_et y₂
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f y₁) (C.f y₂)).flip (C.hf_et y₂)
    have : Etale (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) := Etale.etale_comp _ _
    let π₁' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₁) :=
      schemeEtaleHom T (Limits.pullback.fst (C.f y₁) (C.f y₂)) rfl
    let π₂' : schemeEtaleObj T (Limits.pullback.fst (C.f y₁) (C.f y₂) ≫ C.f y₁) ⟶
        schemeEtaleObj T (C.f y₂) :=
      schemeEtaleHom T (Limits.pullback.snd (C.f y₁) (C.f y₂)) Limits.pullback.condition.symm
    have h := (EtaleFramePreCover.linComb C.toEtaleFramePreCover y₂ π₂').apply_symm_apply
      (etaleMap E π₁' (C.b y₁ k))
    rw [EtaleFramePreCover.linComb_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (congrArg (· • etaleMap E π₂' (C.b y₂ j)) (RingEquiv.apply_symm_apply _ _)).symm
  have hA : ∀ k : ULift.{u} (Fin r),
      etaleMap E (schemeEtaleHom T z₁ h) (C.b x₁ k) =
        ∑ j : ULift.{u} (Fin r),
          schemeEtaleRingEquiv T (z₂ ≫ C.f x₂) (C.mat z₁ z₂ h j k) •
            etaleMap E (schemeEtaleHom T z₂ rfl) (C.b x₂ j) := by
    intro k
    let P' := Limits.pullback (C.f x₁) (C.f x₂)
    let fp' : P' ⟶ T := Limits.pullback.fst (C.f x₁) (C.f x₂) ≫ C.f x₁
    have : Etale (Limits.pullback.fst (C.f x₁) (C.f x₂)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (C.f x₁) (C.f x₂)).flip (C.hf_et x₂)
    have : Etale fp' := Etale.etale_comp _ _
    let π₁ : schemeEtaleObj T fp' ⟶ schemeEtaleObj T (C.f x₁) :=
      schemeEtaleHom T (Limits.pullback.fst (C.f x₁) (C.f x₂)) rfl
    let π₂ : schemeEtaleObj T fp' ⟶ schemeEtaleObj T (C.f x₂) :=
      schemeEtaleHom T (Limits.pullback.snd (C.f x₁) (C.f x₂)) Limits.pullback.condition.symm
    let ℓ : Z ⟶ P' := Limits.pullback.lift z₁ z₂ h
    have hℓ : ℓ ≫ fp' = z₂ ≫ C.f x₂ := by simp [ℓ, fp', h]
    let eℓ : schemeEtaleObj T (z₂ ≫ C.f x₂) ⟶ schemeEtaleObj T fp' := schemeEtaleHom T ℓ hℓ
    have h1 : eℓ ≫ π₁ = schemeEtaleHom T z₁ h :=
      (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
        change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.fst _ _) =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₁
        simp [ℓ]))
    have h2 : eℓ ≫ π₂ = schemeEtaleHom T z₂ rfl :=
      (schemeEtaleHom_comp T _ _ _ _).symm.trans (schemeEtaleHom_ext T _ _ (by
        change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (ℓ ≫ pullback.snd _ _) =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₂
        simp [ℓ]))
    have hA' : EtaleFramePreCover.linComb C.toEtaleFramePreCover x₂ π₂
          (fun j => schemeEtaleRingEquiv T fp' (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂ j k)) =
        etaleMap E π₁ (C.b x₁ k) :=
      (EtaleFramePreCover.linComb_apply C.toEtaleFramePreCover x₂ π₂ _).trans (hdef x₁ x₂ k).symm
    have hmap1 : etaleMap E eℓ (etaleMap E π₁ (C.b x₁ k)) =
        etaleMap E (schemeEtaleHom T z₁ h) (C.b x₁ k) :=
      (etaleMap_comp E eℓ π₁ (C.b x₁ k)).trans (congrArg (fun g => etaleMap E g (C.b x₁ k)) h1)
    have hmap2 : etaleMap E eℓ
          (EtaleFramePreCover.linComb C.toEtaleFramePreCover x₂ π₂
            (fun j => schemeEtaleRingEquiv T fp' (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂ j k))) =
        EtaleFramePreCover.linComb C.toEtaleFramePreCover x₂ (schemeEtaleHom T z₂ rfl)
          (fun j => schemeEtaleRingEquiv T (z₂ ≫ C.f x₂) (C.mat z₁ z₂ h j k)) := by
      change E.val.map eℓ.op _ = _
      rw [EtaleFramePreCover.linComb_map, h2]
      exact congrArg (EtaleFramePreCover.linComb C.toEtaleFramePreCover x₂ (schemeEtaleHom T z₂ rfl))
        (funext fun j =>
          schemeEtaleRingEquiv_naturality T ℓ hℓ (EtaleFramePreCover.transMat C.toEtaleFramePreCover x₁ x₂ j k))
    exact hmap1.symm.trans ((congrArg (etaleMap E eℓ) hA'.symm).trans
      (hmap2.trans (EtaleFramePreCover.linComb_apply C.toEtaleFramePreCover x₂ (schemeEtaleHom T z₂ rfl) _)))
  have hAlg : ∀ {R₀ : Type u} {R : Type (u + 1)} [CommRing R₀] [CommRing R] (φ : R₀ →+* R)
      {M : Type (u + 1)} [AddCommGroup M] [Module R M]
      (v₁ v₂ : ULift.{u} (Fin r) → M) (e₂ : (ULift.{u} (Fin r) → R) ≃ₗ[R] M)
      (he₂ : ∀ c, e₂ c = ∑ j : ULift.{u} (Fin r), c j • v₂ j)
      (u w : ULift.{u} (Fin r) → R₀) (A : Matrix (ULift.{u} (Fin r)) (ULift.{u} (Fin r)) R₀)
      (hEq : e₂ (fun j => φ (u j)) = ∑ k : ULift.{u} (Fin r), φ (w k) • v₁ k)
      (hA : ∀ k : ULift.{u} (Fin r), v₁ k = ∑ j : ULift.{u} (Fin r), φ (A j k) • v₂ j),
      φ (u l) = φ ((A *ᵥ w) l) := by
    intro R₀ R _ _ φ M _ _ v₁ v₂ e₂ he₂ u w A hEq hA
    have hv : e₂ (fun j => φ (u j)) = e₂ (fun j => φ ((A *ᵥ w) j)) := by
      rw [hEq, he₂]
      refine (Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hA k)).trans ?_
      refine (sum_smul_sum_smul _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg (· • v₂ j) ?_
      rw [Matrix.mulVec_apply_eq_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => (map_mul φ (A j k) (w k)).symm
    exact congrFun (e₂.injective hv) l
  exact hAlg (M := E.val.obj (op (schemeEtaleObj T (z₂ ≫ C.f x₂))))
    (schemeEtaleRingEquiv T (z₂ ≫ C.f x₂)).toRingHom
    (fun k => etaleMap E (schemeEtaleHom T z₁ h) (C.b x₁ k))
    (fun j => etaleMap E (schemeEtaleHom T z₂ rfl) (C.b x₂ j))
    (EtaleFrameCover.linComb C x₂ (schemeEtaleHom T z₂ rfl))
    (EtaleFrameCover.linComb_apply C x₂ (schemeEtaleHom T z₂ rfl))
    (coordE C x₂ z₂ (etaleMap E (schemeEtaleHom T (u' := z₂ ≫ C.f x₂) (u := z₁ ≫ C.f x₁) (𝟙 Z)
      (by rw [Category.id_comp, h])) t))
    (coordE C x₁ z₁ t)
    (C.mat z₁ z₂ h)
    (hL.trans (hR1.trans (EtaleFrameCover.linComb_apply C x₁ (schemeEtaleHom T z₁ h) _)))
    hA

private structure EtaleFrameDescentModel {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) where
  model : FiniteLocallyFreeSheaf T
  θ : ∀ x : T, (Scheme.Modules.pullback (C.f x)).obj model.obj ≅
    (FiniteLocallyFreeSheaf.free (C.S x) (ULift.{u} (Fin r))).obj
  hθ_comm : ∀ {Z : Scheme.{u}} {x₁ x₂ : T} (z₁ : Z ⟶ C.S x₁) (z₂ : Z ⟶ C.S x₂)
    (h : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂),
    (Scheme.Modules.pullbackComp z₁ (C.f x₁)).inv.app model.obj ≫
      (Scheme.Modules.pullback z₁).map (θ x₁).hom ≫
      (pullbackFreeIso z₁ (ULift.{u} (Fin r))).hom ≫
      (FiniteLocallyFreeSheaf.freeMatrixHom (C.mat z₁ z₂ h)).hom =
    (Scheme.Modules.pullbackCongr h).hom.app model.obj ≫
      (Scheme.Modules.pullbackComp z₂ (C.f x₂)).inv.app model.obj ≫
      (Scheme.Modules.pullback z₂).map (θ x₂).hom ≫
      (pullbackFreeIso z₂ (ULift.{u} (Fin r))).hom

private def zariskiSiteF (T : Scheme.{u}) :
    T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale

private theorem EtaleFrameCover.etale_preimage_comp {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens) (x : T) :
    Etale (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) :=
  have := C.hf_et x
  Etale.etale_comp _ _

private def schemeEtaleIsoOfUnderlyingIso (T : Scheme.{u})
    {A B : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (e : A.V ≅ B.V)
    (forward : ∀ (C : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj C),
      (A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (B.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk (e.hom.hom.app C x))))
    (backward : ∀ (C : Scheme.{u}ᵒᵖ) (x : B.V.obj.obj C),
      (B.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk (e.inv.hom.app C x)))) :
    A ≅ B :=
  let hSubY : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack T).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  { hom := EtaleSiteHom.ofComponents e.hom forward (fun _ _ => (hSubY _ _ _).elim _ _)
    inv := EtaleSiteHom.ofComponents e.inv backward (fun _ _ => (hSubY _ _ _).elim _ _)
    hom_inv_id := schemeEtaleHom_ext T _ _ e.hom_inv_id
    inv_hom_id := schemeEtaleHom_ext T _ _ e.inv_hom_id }

private theorem zariskiIsoG_hom_point {A U T : Scheme.{u}} (ι : U ⟶ T) (a : A ⟶ U) :
    (ULift.up (Discrete.mk (a ≫ ι)) : ULift.{u + 1} (Discrete (A ⟶ T))) =
      ULift.up (Discrete.mk ((a ≫ ι) ≫ 𝟙 T)) :=
  congrArg (fun y => ULift.up (Discrete.mk y)) (Category.comp_id (a ≫ ι)).symm

private theorem zariskiIsoG_inv_point {A U T : Scheme.{u}} (ι : U ⟶ T) (a : A ⟶ U) :
    (ULift.up (Discrete.mk ((a ≫ ι) ≫ 𝟙 T)) : ULift.{u + 1} (Discrete (A ⟶ T))) =
      ULift.up (Discrete.mk (a ≫ ι)) :=
  congrArg (fun y => ULift.up (Discrete.mk y)) (Category.comp_id (a ≫ ι))


private theorem zariskiIsoG_nat (T : Scheme.{u}) {W' W : T.Opens} (i : W' ⟶ W) :
    schemeEtaleHom T (T.homOfLE i.le) (by simp) ≫ (zariskiIsoG T W).hom =
      (zariskiIsoG T W').hom ≫ (zariskiSiteF T).map i :=
  schemeEtaleHom_ext T _ _ (by
    have h1 : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (T.homOfLE i.le) ≫
        EtaleSiteHom.φ (zariskiIsoG T W).hom =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (T.homOfLE i.le) :=
      (congrArg (_ ≫ ·) (zariskiIsoG_hom_φ T W)).trans (Category.comp_id _)
    have h2 : EtaleSiteHom.φ (zariskiIsoG T W').hom ≫
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (T.homOfLE i.le) =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (T.homOfLE i.le) :=
      (congrArg (· ≫ _) (zariskiIsoG_hom_φ T W')).trans (Category.id_comp _)
    exact h1.trans h2.symm)

private def zariskiCoverMOver {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens) (x : T) :
    Over.mk (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) ⟶ Over.mk W.ι :=
  Over.homMk ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl)

private def zariskiCoverGEt {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens) (x : T) :
    @schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) (C.etale_preimage_comp W x) ⟶
      (zariskiSiteF T).obj W :=
  @schemeEtaleHom T _ _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) W.ι
    (C.etale_preimage_comp W x) inferInstance
    ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫
    (zariskiIsoG T W).hom

private theorem zariskiCover_surj {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens) (w : W) :
    ∃ (x : T) (u : (C.f x) ⁻¹ᵁ W), (C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl u = w := by
  refine ⟨W.ι w, ⟨C.y_pt (W.ι w), ?_⟩, ?_⟩
  · change C.f (W.ι w) (C.y_pt (W.ι w)) ∈ W
    rw [C.hy_pt (W.ι w)]
    exact w.property
  · apply Subtype.ext
    rw [Scheme.Hom.coe_resLE_apply]
    exact C.hy_pt (W.ι w)

private theorem zariskiCover_isSheafFor_M {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (model : FiniteLocallyFreeSheaf T) (W : T.Opens) :
    Presieve.IsSheafFor
      (model.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u})
      (Presieve.ofArrows (fun x => Over.mk (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)) (zariskiCoverMOver C W)) := by
  have het : ∀ x : T, Etale ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) := by
    intro x
    have hfx := C.hf_et x
    exact Stacks.AlgebraicGeometry.etale_resLE hfx _ _ le_rfl
  have hsurj : ∀ w : (W : Scheme.{u}), ∃ x : T,
      w ∈ Set.range ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) := by
    intro w
    obtain ⟨x, u, hu⟩ := zariskiCover_surj C W w
    exact ⟨x, u, hu⟩
  have hpre : Presieve.ofArrows (fun x => (((C.f x) ⁻¹ᵁ W : (C.S x).Opens) : Scheme.{u}))
        (fun x => (C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) ∈
      Scheme.etalePrecoverage (W : Scheme.{u}) :=
    (Stacks.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff).2 ⟨hsurj, het⟩
  have hpqc : Presieve.ofArrows (fun x => (((C.f x) ⁻¹ᵁ W : (C.S x).Opens) : Scheme.{u}))
        (fun x => (C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) ∈
      Scheme.fpqcPrecoverage (W : Scheme.{u}) :=
    Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fpqcPrecoverage _ hpre
  have hmem : Sieve.ofArrows (fun x => (Over.mk (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)).left)
        (fun x => (zariskiCoverMOver C W x).left) ∈
      Scheme.fpqcTopology (Over.mk W.ι).left :=
    CategoryTheory.Precoverage.generate_mem_toGrothendieck hpqc
  exact CategoryTheory.Presieve.IsSheaf.isSheafFor_ofArrows_over
    (AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology model.obj)
    (zariskiCoverMOver C W) hmem

private theorem zariskiCover_isSheafFor_E {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens) :
    Presieve.IsSheafFor
      (E.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1})
      (Presieve.ofArrows
        (fun x => @schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) (C.etale_preimage_comp W x))
        (zariskiCoverGEt C W)) := by
  have hetall : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
      (f : A ⟶ B), IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
    intro A B f
    exact isEtaleSpaceHom_of_stackMaps_repEtale (EtaleSiteHom.φ f) A.v B.v f.iso
      A.isEtale B.isEtale
  have hpoints : ∀ x : Points ((zariskiSiteF T).obj W).V.obj,
      ∃ (W' : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
        (f : W' ⟶ (zariskiSiteF T).obj W),
        Sieve.ofArrows
          (fun x => @schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)
            (C.etale_preimage_comp W x)) (zariskiCoverGEt C W) f ∧
        ∃ y : Points W'.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
    intro x
    obtain ⟨a, rfl⟩ := Points.exists_rep x
    let v : a.S ⟶ (W : Scheme.{u}) := a.x
    obtain ⟨pt⟩ := isSpecOfField_nonempty a.isSpecOfField
    obtain ⟨t, u, hu⟩ := zariskiCover_surj C W (v pt)
    obtain ⟨L, hL, i, wf, hlift⟩ := exists_fieldPoint_lift
      (a := (C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl) a.isSpecOfField v u ⟨pt, hu⟩
    haveI := C.etale_preimage_comp W t
    have hφ : (EtaleSiteHom.φ (zariskiCoverGEt C W t)).hom =
        yoneda.map ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl) := by
      have h1 : (EtaleSiteHom.φ (schemeEtaleHom T ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl)
          (Scheme.Hom.resLE_comp_ι (C.f t) le_rfl))).hom =
          yoneda.map ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl) :=
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom _
      have hcomp : EtaleSiteHom.φ (zariskiCoverGEt C W t) =
          EtaleSiteHom.φ (schemeEtaleHom T ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f t) le_rfl)) ≫ 𝟙 _ :=
        congrArg (_ ≫ ·) (zariskiIsoG_hom_φ T W)
      rw [hcomp]
      change (EtaleSiteHom.φ (schemeEtaleHom T ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f t) le_rfl)) ≫ 𝟙 _).hom =
          yoneda.map ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl)
      rw [Category.comp_id]
      exact h1
    refine ⟨@schemeEtaleObj T _ (((C.f t) ⁻¹ᵁ W).ι ≫ C.f t) (C.etale_preimage_comp W t),
      zariskiCoverGEt C W t, ?_, Points.mk ⟨L, hL, wf⟩, ?_⟩
    · exact (Sieve.mem_ofArrows_iff _ _ _).2
        ⟨t, 𝟙 _, (Category.id_comp (zariskiCoverGEt C W t)).symm⟩
    · rw [Points.map_mk, hφ]
      apply Points.sound
      refine ⟨L, hL, 𝟙 L, i, ?_⟩
      change wf ≫ ((C.f t).resLE W ((C.f t) ⁻¹ᵁ W) le_rfl) = i ≫ v
      exact hlift
  have hmem : Sieve.ofArrows
        (fun x => @schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)
          (C.etale_preimage_comp W x)) (zariskiCoverGEt C W) ∈
      etaleTopology (schemeStack T).toSchPseudofunctor ((zariskiSiteF T).obj W) :=
    etaleTopology_sieve_mem_of_pointSurj (by
      intro W' f _
      exact hetall f) hpoints
  exact (Stacks.SheafOfModules.isSheafFor_ofArrows E) (zariskiCoverGEt C W) hmem

private def zariskiPsi {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (x : T) :
    Γ((Scheme.Modules.pullback (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)).obj M.model.obj, ⊤) ≃
      E.val.obj (op (@schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) (C.etale_preimage_comp W x))) :=
  have := C.etale_preimage_comp W x
  (Equiv.ofBijective (coordM C M.model M.θ x ((C.f x) ⁻¹ᵁ W).ι)
    (coordM_bijective C M.model M.θ x ((C.f x) ⁻¹ᵁ W).ι)).trans
    (Equiv.ofBijective (coordE C x ((C.f x) ⁻¹ᵁ W).ι)
      (coordE_bijective C x ((C.f x) ⁻¹ᵁ W).ι)).symm

private theorem zariskiPsi_coordE {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (x : T)
    (s : Γ((Scheme.Modules.pullback (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)).obj M.model.obj, ⊤)) :
    have := C.etale_preimage_comp W x
    coordE C x ((C.f x) ⁻¹ᵁ W).ι (zariskiPsi C M W x s) =
      coordM C M.model M.θ x ((C.f x) ⁻¹ᵁ W).ι s := by
  dsimp [zariskiPsi]
  exact Equiv.ofBijective_apply_symm_apply _ _ _

private theorem zariskiPsi_symm_coordM {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (x : T)
    (t : E.val.obj (op (@schemeEtaleObj T _ (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) (C.etale_preimage_comp W x)))) :
    have := C.etale_preimage_comp W x
    coordM C M.model M.θ x ((C.f x) ⁻¹ᵁ W).ι ((zariskiPsi C M W x).symm t) =
      coordE C x ((C.f x) ⁻¹ᵁ W).ι t := by
  dsimp [zariskiPsi]
  exact Equiv.ofBijective_apply_symm_apply _ _ _

private theorem zariskiPsi_add {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (x : T)
    (s₁ s₂ : Γ((Scheme.Modules.pullback (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)).obj M.model.obj, ⊤)) :
    zariskiPsi C M W x (s₁ + s₂) = zariskiPsi C M W x s₁ + zariskiPsi C M W x s₂ := by
  have := C.etale_preimage_comp W x
  apply (coordE_bijective C x ((C.f x) ⁻¹ᵁ W).ι).1
  rw [coordE_add, zariskiPsi_coordE, zariskiPsi_coordE, zariskiPsi_coordE, coordM_add]

private theorem zariskiPsi_smul {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (x : T) (c : Γ((C.f x) ⁻¹ᵁ W, ⊤))
    (s : Γ((Scheme.Modules.pullback (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)).obj M.model.obj, ⊤)) :
    have := C.etale_preimage_comp W x
    zariskiPsi C M W x (c • s) =
      schemeEtaleRingEquiv T (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) c • zariskiPsi C M W x s := by
  have := C.etale_preimage_comp W x
  apply (coordE_bijective C x ((C.f x) ⁻¹ᵁ W).ι).1
  rw [coordE_smul, zariskiPsi_coordE, zariskiPsi_coordE, coordM_smul]

private theorem zariskiToE_compat {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (s : Γ(M.model.obj, W)) :
    Presieve.Arrows.Compatible
      (E.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1})
      (zariskiCoverGEt C W)
      (fun x => zariskiPsi C M W x (Scheme.Modules.bigSectionsRestrict M.model.obj
        (zariskiCoverMOver C W x) (M.model.obj.bigPresheafOpensAddEquiv W s))) := by
  intro x₁ x₂ Y φ₁ φ₂ h_eq
  change etaleMap E φ₁ _ = etaleMap E φ₂ _
  obtain ⟨S_sch, a, ha⟩ := Y.V.property.exists_etaleAtlas
  let a' : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_sch ⟶ Y.V := ⟨a⟩
  have haet : IsEtaleSpaceHom a' := isEtaleSpaceHom_of_etaleAtlas a' ha
  let Q : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S_sch
      v := (HodgeAtoms.Stack.ofPresheafHom a).vcomp Y.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 haet) Y.isEtale }
  let g : Q ⟶ Y := (⟨a', Iso.refl _⟩ : EtaleSiteHom Q Y)
  let QFam : PUnit.{u + 1} → AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    fun _ => Q
  let gFam : ∀ i : PUnit.{u + 1}, QFam i ⟶ Y := fun _ => g
  have hmem : Sieve.ofArrows QFam gFam ∈
      etaleTopology (schemeStack T).toSchPseudofunctor Y := by
    refine etaleTopology_sieve_mem_of_pointSurj (fun W' f _ =>
      isEtaleSpaceHom_of_stackMaps_repEtale (EtaleSiteHom.φ f) W'.v Y.v f.iso W'.isEtale Y.isEtale)
      (fun x => ?_)
    obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback (IsPullback.id_horiz (𝟙 Y.V.obj)) ha x x rfl
    exact ⟨Q, g, (Sieve.mem_ofArrows_iff _ _ _).2 ⟨PUnit.unit, 𝟙 Q, (Category.id_comp g).symm⟩, q,
      (congrArg (fun m => Points.map m q) (Category.comp_id a)).symm.trans hq⟩
  refine ((Stacks.SheafOfModules.isSheafFor_ofArrows E) gFam hmem).isSeparatedFor.ext fun _ _ hf => ?_
  rcases hf with ⟨⟨⟩⟩
  change etaleMap E g (etaleMap E φ₁ _) = etaleMap E g (etaleMap E φ₂ _)
  let V₁ : (C.S x₁).Opens := (C.f x₁) ⁻¹ᵁ W
  let V₂ : (C.S x₂).Opens := (C.f x₂) ⁻¹ᵁ W
  haveI : Etale (V₁.ι ≫ C.f x₁) := C.etale_preimage_comp W x₁
  haveI : Etale (V₂.ι ≫ C.f x₂) := C.etale_preimage_comp W x₂
  let r₁ : (V₁ : Scheme.{u}) ⟶ (W : Scheme.{u}) := (C.f x₁).resLE W V₁ le_rfl
  let r₂ : (V₂ : Scheme.{u}) ⟶ (W : Scheme.{u}) := (C.f x₂).resLE W V₂ le_rfl
  let gφ₁ : Q ⟶ schemeEtaleObj T (V₁.ι ≫ C.f x₁) := g ≫ φ₁
  let gφ₂ : Q ⟶ schemeEtaleObj T (V₂.ι ≫ C.f x₂) := g ≫ φ₂
  let z₁' : S_sch ⟶ (V₁ : Scheme.{u}) :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage (EtaleSiteHom.φ gφ₁)
  let z₂' : S_sch ⟶ (V₂ : Scheme.{u}) :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.preimage (EtaleSiteHom.φ gφ₂)
  have hz₁'_map : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₁' =
      EtaleSiteHom.φ gφ₁ :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_preimage _
  have hz₂'_map : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₂' =
      EtaleSiteHom.φ gφ₂ :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_preimage _
  haveI : Etale z₁' :=
    (schemeYoneda_morphism_isEtale_iff _ S_sch z₁').2
      (hz₁'_map ▸ isEtaleSpaceHom_of_stackMaps_repEtale (EtaleSiteHom.φ gφ₁) Q.v
        (schemeEtaleObj T (V₁.ι ≫ C.f x₁)).v gφ₁.iso Q.isEtale
        (schemeEtaleObj T (V₁.ι ≫ C.f x₁)).isEtale)
  haveI : Etale z₂' :=
    (schemeYoneda_morphism_isEtale_iff _ S_sch z₂').2
      (hz₂'_map ▸ isEtaleSpaceHom_of_stackMaps_repEtale (EtaleSiteHom.φ gφ₂) Q.v
        (schemeEtaleObj T (V₂.ι ≫ C.f x₂)).v gφ₂.iso Q.isEtale
        (schemeEtaleObj T (V₂.ι ≫ C.f x₂)).isEtale)
  have haZ : z₁' ≫ r₁ = z₂' ≫ r₂ := by
    apply TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_injective
    have h1 : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (z₁' ≫ r₁) =
        EtaleSiteHom.φ (gφ₁ ≫ zariskiCoverGEt C W x₁) := by
      rw [Functor.map_comp, hz₁'_map]
      exact (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (gφ₁.φ ≫ ·) (congrArg (_ ≫ ·) (zariskiIsoG_hom_φ T W).symm)))
    have h2 : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (z₂' ≫ r₂) =
        EtaleSiteHom.φ (gφ₂ ≫ zariskiCoverGEt C W x₂) := by
      rw [Functor.map_comp, hz₂'_map]
      exact (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (gφ₂.φ ≫ ·) (congrArg (_ ≫ ·) (zariskiIsoG_hom_φ T W).symm)))
    have hcomp : EtaleSiteHom.φ (gφ₁ ≫ zariskiCoverGEt C W x₁) =
        EtaleSiteHom.φ (gφ₂ ≫ zariskiCoverGEt C W x₂) :=
      congrArg EtaleSiteHom.φ
        ((Category.assoc g φ₁ _).trans
          ((congrArg (g ≫ ·) h_eq).trans (Category.assoc g φ₂ _).symm))
    exact h1.trans (hcomp.trans h2.symm)
  let z₁ : S_sch ⟶ C.S x₁ := z₁' ≫ V₁.ι
  let z₂ : S_sch ⟶ C.S x₂ := z₂' ≫ V₂.ι
  haveI : Etale (z₁ ≫ C.f x₁) := by
    dsimp only [z₁]; rw [Category.assoc]; exact Etale.etale_comp _ _
  haveI : Etale (z₂ ≫ C.f x₂) := by
    dsimp only [z₂]; rw [Category.assoc]; exact Etale.etale_comp _ _
  have hz : z₁ ≫ C.f x₁ = z₂ ≫ C.f x₂ := by
    dsimp only [z₁, z₂]
    rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι (C.f x₁) le_rfl,
      ← Scheme.Hom.resLE_comp_ι (C.f x₂) le_rfl, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ W.ι) haZ
  let A := schemeEtaleObj T (z₁ ≫ C.f x₁)
  let c₁ : A ⟶ schemeEtaleObj T (V₁.ι ≫ C.f x₁) :=
    schemeEtaleHom T z₁' (Category.assoc z₁' V₁.ι (C.f x₁)).symm
  let c₂ : schemeEtaleObj T (z₂ ≫ C.f x₂) ⟶ schemeEtaleObj T (V₂.ι ≫ C.f x₂) :=
    schemeEtaleHom T z₂' (Category.assoc z₂' V₂.ι (C.f x₂)).symm
  let cid : A ⟶ schemeEtaleObj T (z₂ ≫ C.f x₂) :=
    schemeEtaleHom T (u' := z₁ ≫ C.f x₁) (u := z₂ ≫ C.f x₂) (𝟙 S_sch)
      ((Category.id_comp _).trans hz.symm)
  have hφ_cr : EtaleSiteHom.φ c₁ = EtaleSiteHom.φ gφ₁ := hz₁'_map
  let fwd : ∀ (K : Scheme.{u}ᵒᵖ) (p : A.V.obj.obj K),
      (A.v.app ⟨K⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
        (Q.v.app ⟨K⟩).toFunctor.obj (ULift.up (Discrete.mk p)) :=
    fun K p => EtaleSiteHom.α c₁ K p ≪≫ eqToIso (congrArg
      (fun (m : A.V ⟶ (schemeEtaleObj T (V₁.ι ≫ C.f x₁)).V) =>
        ((schemeEtaleObj T (V₁.ι ≫ C.f x₁)).v.app ⟨K⟩).toFunctor.obj
          (ULift.up (Discrete.mk (m.hom.app K p)))) hφ_cr) ≪≫ (EtaleSiteHom.α gφ₁ K p).symm
  let eQ : A ≅ Q := schemeEtaleIsoOfUnderlyingIso T (Iso.refl _) fwd (fun K p => (fwd K p).symm)
  have hinj_eQ : Function.Injective (etaleMap E eQ.hom) := by
    intro u v huv
    have h2 := congrArg (etaleMap E eQ.inv) huv
    rw [etaleMap_comp, etaleMap_comp, eQ.inv_hom_id] at h2
    exact (ConcreteCategory.congr_hom (E.val.map_id (op Q)) u).symm.trans
      (h2.trans (ConcreteCategory.congr_hom (E.val.map_id (op Q)) v))
  have heQ₁ : eQ.hom ≫ gφ₁ = c₁ :=
    schemeEtaleHom_ext T _ _ ((Category.id_comp _).trans hz₁'_map.symm)
  have heQ₂ : eQ.hom ≫ gφ₂ = cid ≫ c₂ := by
    apply schemeEtaleHom_ext T
    refine (Category.id_comp _).trans (hz₂'_map.symm.trans ?_)
    exact (Category.id_comp (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₂')).symm.trans
      (congrArg (· ≫ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map z₂')
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_id S_sch).symm)
  let s₁ := Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x₁)
    (M.model.obj.bigPresheafOpensAddEquiv W s)
  let s₂ := Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x₂)
    (M.model.obj.bigPresheafOpensAddEquiv W s)
  have hlhs : etaleMap E eQ.hom (etaleMap E g (etaleMap E φ₁ (zariskiPsi C M W x₁ s₁))) =
      etaleMap E c₁ (zariskiPsi C M W x₁ s₁) := by
    rw [etaleMap_comp, etaleMap_comp]
    exact congrArg (fun m => etaleMap E m (zariskiPsi C M W x₁ s₁))
      ((Category.assoc eQ.hom g φ₁).trans heQ₁)
  have hrhs : etaleMap E eQ.hom (etaleMap E g (etaleMap E φ₂ (zariskiPsi C M W x₂ s₂))) =
      etaleMap E cid (etaleMap E c₂ (zariskiPsi C M W x₂ s₂)) := by
    rw [etaleMap_comp, etaleMap_comp, etaleMap_comp]
    exact congrArg (fun m => etaleMap E m (zariskiPsi C M W x₂ s₂))
      ((Category.assoc eQ.hom g φ₂).trans heQ₂)
  refine hinj_eQ (hlhs.trans (Eq.trans ?_ hrhs.symm))
  let m₁ : Over.mk (z₁ ≫ C.f x₁) ⟶ Over.mk (V₁.ι ≫ C.f x₁) :=
    Over.homMk z₁' (Category.assoc z₁' V₁.ι (C.f x₁)).symm
  let m₂ : Over.mk (z₂ ≫ C.f x₂) ⟶ Over.mk (V₂.ι ≫ C.f x₂) :=
    Over.homMk z₂' (Category.assoc z₂' V₂.ι (C.f x₂)).symm
  have hc₁ : coordE C x₁ z₁ (etaleMap E c₁ (zariskiPsi C M W x₁ s₁)) =
      coordM C M.model M.θ x₁ z₁ (Scheme.Modules.bigSectionsRestrict M.model.obj m₁ s₁) := by
    rw [coordE_restrict, zariskiPsi_coordE, coordM_restrict]
  have hc₂ : coordE C x₂ z₂ (etaleMap E c₂ (zariskiPsi C M W x₂ s₂)) =
      coordM C M.model M.θ x₂ z₂ (Scheme.Modules.bigSectionsRestrict M.model.obj m₂ s₂) := by
    rw [coordE_restrict, zariskiPsi_coordE, coordM_restrict]
  have hcongr_restrict : ∀ {a b : S_sch ⟶ T} (h : a = b)
      (u : Γ((Scheme.Modules.pullback a).obj M.model.obj, ⊤)),
      ((Scheme.Modules.pullbackCongr h).hom.app M.model.obj).app ⊤ u =
        Scheme.Modules.bigSectionsRestrict M.model.obj
          (Over.homMk (𝟙 S_sch) ((Category.id_comp a).trans h) : Over.mk b ⟶ Over.mk a) u := by
    intro a b h u
    cases h
    have hid : (Over.homMk (𝟙 S_sch) (Category.id_comp a) : Over.mk a ⟶ Over.mk a) = 𝟙 _ :=
      Over.OverMorphism.ext rfl
    rw [hid, Scheme.Modules.bigSectionsRestrict_id]
    rfl
  have hsZ : Scheme.Modules.bigSectionsRestrict M.model.obj m₂ s₂ =
      ((Scheme.Modules.pullbackCongr hz).hom.app M.model.obj).app ⊤
        (Scheme.Modules.bigSectionsRestrict M.model.obj m₁ s₁) := by
    rw [hcongr_restrict hz, ← Scheme.Modules.bigSectionsRestrict_comp,
      ← Scheme.Modules.bigSectionsRestrict_comp, ← Scheme.Modules.bigSectionsRestrict_comp]
    have hm_eq : m₂ ≫ zariskiCoverMOver C W x₂ =
        ((Over.homMk (𝟙 S_sch) ((Category.id_comp _).trans hz) :
          Over.mk (z₂ ≫ C.f x₂) ⟶ Over.mk (z₁ ≫ C.f x₁)) ≫ m₁) ≫
          zariskiCoverMOver C W x₁ := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, Category.id_comp, m₁, m₂, zariskiCoverMOver]
      exact haZ.symm
    exact congrArg (fun (k : Over.mk (z₂ ≫ C.f x₂) ⟶ Over.mk W.ι) =>
      Scheme.Modules.bigSectionsRestrict M.model.obj k
        (M.model.obj.bigPresheafOpensAddEquiv W s)) hm_eq
  apply (coordE_bijective C x₁ z₁).1
  rw [hc₁, coordE_overlap C z₂ z₁ hz.symm _, hc₂, hsZ,
    coordM_overlap C M.model M.θ M.hθ_comm z₁ z₂ hz _, Matrix.mulVec_mulVec,
    EtaleFrameCover.mat_comp C z₁ z₂ z₁ hz hz.symm, EtaleFrameCover.mat_self, Matrix.one_mulVec]

private theorem zariskiToE_existsUnique {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (s : Γ(M.model.obj, W)) :
    ∃! t : E.val.obj (op ((zariskiSiteF T).obj W)),
      ∀ x : T, etaleMap E (zariskiCoverGEt C W x) t =
        zariskiPsi C M W x (Scheme.Modules.bigSectionsRestrict M.model.obj
          (zariskiCoverMOver C W x) (M.model.obj.bigPresheafOpensAddEquiv W s)) :=
  ((Presieve.isSheafFor_arrows_iff _ _).mp (zariskiCover_isSheafFor_E C W))
    _ (zariskiToE_compat C M W s)

private def zariskiToE {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (s : Γ(M.model.obj, W)) :
    E.val.obj (op ((zariskiSiteF T).obj W)) :=
  (zariskiToE_existsUnique C M W s).choose

private theorem zariskiToE_restrict {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (s : Γ(M.model.obj, W)) (x : T) :
    etaleMap E (zariskiCoverGEt C W x) (zariskiToE C M W s) =
      zariskiPsi C M W x (Scheme.Modules.bigSectionsRestrict M.model.obj
        (zariskiCoverMOver C W x) (M.model.obj.bigPresheafOpensAddEquiv W s)) :=
  (zariskiToE_existsUnique C M W s).choose_spec.1 x

private theorem zariskiToE_ext {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (W : T.Opens)
    (t₁ t₂ : E.val.obj (op ((zariskiSiteF T).obj W)))
    (h : ∀ x : T, etaleMap E (zariskiCoverGEt C W x) t₁ = etaleMap E (zariskiCoverGEt C W x) t₂) :
    t₁ = t₂ :=
  (zariskiCover_isSheafFor_E C W).isSeparatedFor.ext fun _ _ hf => by
    rcases hf with ⟨x⟩
    exact h x

private theorem zariskiFromE_compat {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (t : E.val.obj (op ((zariskiSiteF T).obj W))) :
    Presieve.Arrows.Compatible
      (M.model.obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u})
      (zariskiCoverMOver C W)
      (fun x => (zariskiPsi C M W x).symm (etaleMap E (zariskiCoverGEt C W x) t)) := by
  intro x₁ x₂ Z g₁ g₂ hg
  change Scheme.Modules.bigSectionsRestrict M.model.obj g₁ _ =
    Scheme.Modules.bigSectionsRestrict M.model.obj g₂ _
  let V₁ : (C.S x₁).Opens := (C.f x₁) ⁻¹ᵁ W
  let V₂ : (C.S x₂).Opens := (C.f x₂) ⁻¹ᵁ W
  let r₁ : (V₁ : Scheme.{u}) ⟶ (W : Scheme.{u}) := (C.f x₁).resLE W V₁ le_rfl
  let r₂ : (V₂ : Scheme.{u}) ⟶ (W : Scheme.{u}) := (C.f x₂).resLE W V₂ le_rfl
  haveI : Etale (V₁.ι ≫ C.f x₁) := C.etale_preimage_comp W x₁
  haveI : Etale (V₂.ι ≫ C.f x₂) := C.etale_preimage_comp W x₂
  have hz₁ : (g₁.left ≫ V₁.ι) ≫ C.f x₁ = Z.hom := by
    rw [Category.assoc]; exact g₁.w
  have hz₂ : (g₂.left ≫ V₂.ι) ≫ C.f x₂ = Z.hom := by
    rw [Category.assoc]; exact g₂.w
  have hzz : (g₁.left ≫ V₁.ι) ≫ C.f x₁ = (g₂.left ≫ V₂.ι) ≫ C.f x₂ := hz₁.trans hz₂.symm
  have hE : (fun k => g₁.left.appTop
        (coordE C x₁ V₁.ι (etaleMap E (zariskiCoverGEt C W x₁) t) k)) =
      C.mat (g₂.left ≫ V₂.ι) (g₁.left ≫ V₁.ι) hzz.symm *ᵥ
        (fun k => g₂.left.appTop
          (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) k)) := by
    let P := Limits.pullback r₁ r₂
    let π₁ : P ⟶ (V₁ : Scheme.{u}) := Limits.pullback.fst r₁ r₂
    let π₂ : P ⟶ (V₂ : Scheme.{u}) := Limits.pullback.snd r₁ r₂
    have hr₁_et : Etale r₁ := Stacks.AlgebraicGeometry.etale_resLE (C.hf_et x₁) _ _ le_rfl
    have hr₂_et : Etale r₂ := Stacks.AlgebraicGeometry.etale_resLE (C.hf_et x₂) _ _ le_rfl
    haveI : Etale π₁ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback r₁ r₂).flip hr₂_et
    haveI : Etale π₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback r₁ r₂) hr₁_et
    haveI : Etale ((π₁ ≫ V₁.ι) ≫ C.f x₁) := by
      rw [Category.assoc]; exact Etale.etale_comp _ _
    haveI : Etale ((π₂ ≫ V₂.ι) ≫ C.f x₂) := by
      rw [Category.assoc]; exact Etale.etale_comp _ _
    have hp : (π₁ ≫ V₁.ι) ≫ C.f x₁ = (π₂ ≫ V₂.ι) ≫ C.f x₂ := by
      rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι (C.f x₁) le_rfl,
        ← Scheme.Hom.resLE_comp_ι (C.f x₂) le_rfl, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ W.ι) Limits.pullback.condition
    let e₁ := schemeEtaleHom T π₁ (Category.assoc π₁ V₁.ι (C.f x₁)).symm
    let e₂ := schemeEtaleHom T π₂ (Category.assoc π₂ V₂.ι (C.f x₂)).symm
    let eid := schemeEtaleHom T (u' := (π₁ ≫ V₁.ι) ≫ C.f x₁) (u := (π₂ ≫ V₂.ι) ≫ C.f x₂)
      (𝟙 P) ((Category.id_comp _).trans hp.symm)
    have hcomp_et : e₁ ≫ zariskiCoverGEt C W x₁ = eid ≫ e₂ ≫ zariskiCoverGEt C W x₂ := by
      apply schemeEtaleHom_ext T
      have hφ_cov (x : T) : EtaleSiteHom.φ (zariskiCoverGEt C W x) =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
            ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl) :=
        (congrArg (_ ≫ ·) (zariskiIsoG_hom_φ T W)).trans (Category.comp_id _)
      change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map π₁ ≫
          EtaleSiteHom.φ (zariskiCoverGEt C W x₁) =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 P) ≫
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map π₂ ≫
            EtaleSiteHom.φ (zariskiCoverGEt C W x₂))
      rw [hφ_cov x₁, hφ_cov x₂,
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map_id, Category.id_comp]
      change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map π₁ ≫
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map r₁ =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map π₂ ≫
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map r₂
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
        Limits.pullback.condition
    have ht_eq : etaleMap E e₁ (etaleMap E (zariskiCoverGEt C W x₁) t) =
        etaleMap E eid (etaleMap E e₂ (etaleMap E (zariskiCoverGEt C W x₂) t)) := by
      rw [etaleMap_comp, etaleMap_comp, etaleMap_comp, hcomp_et]
      exact congrArg (fun m => etaleMap E m t) (Category.assoc _ _ _).symm
    have hP := congrArg (coordE C x₁ (π₁ ≫ V₁.ι)) ht_eq
    rw [coordE_restrict, coordE_overlap C (π₂ ≫ V₂.ι) (π₁ ≫ V₁.ι) hp.symm _,
      coordE_restrict] at hP
    let ℓ : Z.left ⟶ P := Limits.pullback.lift g₁.left g₂.left (congrArg CommaMorphism.left hg)
    have hℓ₁ : ℓ ≫ π₁ = g₁.left := Limits.pullback.lift_fst _ _ _
    have hℓ₂ : ℓ ≫ π₂ = g₂.left := Limits.pullback.lift_snd _ _ _
    funext k
    have hk := congrArg ℓ.appTop (congrFun hP k)
    dsimp only at hk
    have hL : ℓ.appTop (π₁.appTop (coordE C x₁ V₁.ι (etaleMap E (zariskiCoverGEt C W x₁) t) k)) =
        g₁.left.appTop (coordE C x₁ V₁.ι (etaleMap E (zariskiCoverGEt C W x₁) t) k) := by
      rw [← hℓ₁, Scheme.Hom.comp_appTop]; rfl
    have hR : ℓ.appTop ((C.mat (π₂ ≫ V₂.ι) (π₁ ≫ V₁.ι) hp.symm *ᵥ
          fun j => π₂.appTop (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) j)) k) =
        (C.mat (g₂.left ≫ V₂.ι) (g₁.left ≫ V₁.ι) hzz.symm *ᵥ
          fun j => g₂.left.appTop (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) j)) k := by
      change ℓ.appTop.hom ((C.mat (π₂ ≫ V₂.ι) (π₁ ≫ V₁.ι) hp.symm *ᵥ
          fun j => π₂.appTop (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) j)) k) = _
      rw [RingHom.map_mulVec ℓ.appTop.hom]
      have hmat : (C.mat (π₂ ≫ V₂.ι) (π₁ ≫ V₁.ι) hp.symm).map ℓ.appTop.hom =
          C.mat (g₂.left ≫ V₂.ι) (g₁.left ≫ V₁.ι) hzz.symm :=
        C.mat_pull ℓ (π₂ ≫ V₂.ι) (π₁ ≫ V₁.ι) hp.symm (g₂.left ≫ V₂.ι) (g₁.left ≫ V₁.ι)
          (by rw [← Category.assoc, hℓ₂]) (by rw [← Category.assoc, hℓ₁])
      have hvec : (ℓ.appTop.hom ∘
            fun j => π₂.appTop (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) j)) =
          fun j => g₂.left.appTop (coordE C x₂ V₂.ι (etaleMap E (zariskiCoverGEt C W x₂) t) j) := by
        funext j
        change ℓ.appTop (π₂.appTop _) = _
        rw [← hℓ₂, Scheme.Hom.comp_appTop]; rfl
      rw [hmat, hvec]
    exact hL.symm.trans (hk.trans hR)
  have hcongr_restrict : ∀ {a b : Z.left ⟶ T} (h : a = b)
      (u : Γ((Scheme.Modules.pullback a).obj M.model.obj, ⊤)),
      ((Scheme.Modules.pullbackCongr h).hom.app M.model.obj).app ⊤ u =
        Scheme.Modules.bigSectionsRestrict M.model.obj
          (Over.homMk (𝟙 Z.left) ((Category.id_comp a).trans h) : Over.mk b ⟶ Over.mk a) u := by
    intro a b h u
    cases h
    have hid : (Over.homMk (𝟙 Z.left) (Category.id_comp a) : Over.mk a ⟶ Over.mk a) = 𝟙 _ :=
      Over.OverMorphism.ext rfl
    rw [hid, Scheme.Modules.bigSectionsRestrict_id]
    rfl
  let u₁ := (zariskiPsi C M W x₁).symm (etaleMap E (zariskiCoverGEt C W x₁) t)
  let u₂ := (zariskiPsi C M W x₂).symm (etaleMap E (zariskiCoverGEt C W x₂) t)
  let m₁ : Over.mk ((g₁.left ≫ V₁.ι) ≫ C.f x₁) ⟶ Over.mk (V₁.ι ≫ C.f x₁) :=
    Over.homMk g₁.left (Category.assoc g₁.left V₁.ι (C.f x₁)).symm
  let m₂ : Over.mk ((g₂.left ≫ V₂.ι) ≫ C.f x₂) ⟶ Over.mk (V₂.ι ≫ C.f x₂) :=
    Over.homMk g₂.left (Category.assoc g₂.left V₂.ι (C.f x₂)).symm
  have htr₁ : ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M.model.obj).app ⊤
        (Scheme.Modules.bigSectionsRestrict M.model.obj g₁ u₁) =
      Scheme.Modules.bigSectionsRestrict M.model.obj m₁ u₁ := by
    rw [hcongr_restrict hz₁.symm, ← Scheme.Modules.bigSectionsRestrict_comp]
    congr 1
  have htr₂ : ((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M.model.obj).app ⊤
        (Scheme.Modules.bigSectionsRestrict M.model.obj g₂ u₂) =
      ((Scheme.Modules.pullbackCongr hzz.symm).hom.app M.model.obj).app ⊤
        (Scheme.Modules.bigSectionsRestrict M.model.obj m₂ u₂) := by
    rw [hcongr_restrict hz₁.symm, hcongr_restrict hzz.symm,
      ← Scheme.Modules.bigSectionsRestrict_comp, ← Scheme.Modules.bigSectionsRestrict_comp]
    congr 1
  have hinj : Function.Injective (((Scheme.Modules.pullbackCongr hz₁.symm).hom.app
      M.model.obj).app ⊤) := by
    intro a b hab
    have h2 := congrArg (((Scheme.Modules.pullbackCongr hz₁.symm).inv.app M.model.obj).app ⊤) hab
    have hcancel : ∀ x,
        ((Scheme.Modules.pullbackCongr hz₁.symm).inv.app M.model.obj).app ⊤
          (((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M.model.obj).app ⊤ x) = x := by
      intro x
      change (((Scheme.Modules.pullbackCongr hz₁.symm).hom.app M.model.obj ≫
        (Scheme.Modules.pullbackCongr hz₁.symm).inv.app M.model.obj).app ⊤) x = x
      rw [Iso.hom_inv_id_app]; rfl
    exact (hcancel a).symm.trans (h2.trans (hcancel b))
  apply hinj
  rw [htr₁, htr₂]
  apply (coordM_bijective C M.model M.θ x₁ (g₁.left ≫ V₁.ι)).1
  rw [coordM_overlap C M.model M.θ M.hθ_comm (g₂.left ≫ V₂.ι) (g₁.left ≫ V₁.ι) hzz.symm _,
    coordM_restrict, coordM_restrict, zariskiPsi_symm_coordM, zariskiPsi_symm_coordM]
  exact hE

private theorem zariskiFromE_existsUnique {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (t : E.val.obj (op ((zariskiSiteF T).obj W))) :
    ∃! u : Γ((Scheme.Modules.pullback W.ι).obj M.model.obj, ⊤),
      ∀ x : T, Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x) u =
        (zariskiPsi C M W x).symm (etaleMap E (zariskiCoverGEt C W x) t) :=
  ((Presieve.isSheafFor_arrows_iff _ _).mp (zariskiCover_isSheafFor_M C M.model W))
    _ (zariskiFromE_compat C M W t)

private def zariskiFromE {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (t : E.val.obj (op ((zariskiSiteF T).obj W))) :
    Γ(M.model.obj, W) :=
  (M.model.obj.bigPresheafOpensAddEquiv W).symm (zariskiFromE_existsUnique C M W t).choose

private theorem zariskiFromE_restrict {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C)
    (W : T.Opens) (t : E.val.obj (op ((zariskiSiteF T).obj W))) (x : T) :
    Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x)
        (M.model.obj.bigPresheafOpensAddEquiv W (zariskiFromE C M W t)) =
      (zariskiPsi C M W x).symm (etaleMap E (zariskiCoverGEt C W x) t) := by
  dsimp only [zariskiFromE]
  rw [AddEquiv.apply_symm_apply]
  exact (zariskiFromE_existsUnique C M W t).choose_spec.1 x

private theorem etaleFrameCover_zariskiIso {T : Scheme.{u}}
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    {r : ℕ} (C : EtaleFrameCover T E r) (M : EtaleFrameDescentModel C) :
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    Nonempty (uliftModulePresheaf.{u + 1} _ M.model.obj.val ≅
      ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).obj E)).val) := by
  let hT := schemeStack_isDeligneMumford T
  let Y := (schemeStack T).toSchPseudofunctor
  let K := etaleTopology Y
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let B := structureSheafCommRing Y
  let Q := ((zariskiRestriction Y T chart.v chart.isEtale).obj
    ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack T)).inv).obj E)).val
  have h_inv_hom : ∀ (W : T.Opens) (t : E.val.obj (op ((zariskiSiteF T).obj W))),
      zariskiToE C M W (zariskiFromE C M W t) = t := by
    intro W t
    apply zariskiToE_ext C W
    intro x
    rw [zariskiToE_restrict, zariskiFromE_restrict, Equiv.apply_symm_apply]
  have h_hom_inv : ∀ (W : T.Opens) (s : Γ(M.model.obj, W)),
      zariskiFromE C M W (zariskiToE C M W s) = s := by
    intro W s
    apply (M.model.obj.bigPresheafOpensAddEquiv W).injective
    exact (zariskiCover_isSheafFor_M C M.model W).isSeparatedFor.ext fun _ _ hf => by
      rcases hf with ⟨x⟩
      change Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x)
          (M.model.obj.bigPresheafOpensAddEquiv W (zariskiFromE C M W (zariskiToE C M W s))) =
        Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x)
          (M.model.obj.bigPresheafOpensAddEquiv W s)
      rw [zariskiFromE_restrict, zariskiToE_restrict, Equiv.symm_apply_apply]
  have h_add : ∀ (W : T.Opens) (s₁ s₂ : Γ(M.model.obj, W)),
      zariskiToE C M W (s₁ + s₂) = zariskiToE C M W s₁ + zariskiToE C M W s₂ := by
    intro W s₁ s₂
    apply zariskiToE_ext C W
    intro x
    rw [zariskiToE_restrict, map_add, map_add, zariskiPsi_add, ← zariskiToE_restrict,
      ← zariskiToE_restrict]
    exact (map_add (E.val.map (zariskiCoverGEt C W x).op).hom _ _).symm
  have h_smul : ∀ (W : T.Opens) (c : Γ(T, W)) (s : Γ(M.model.obj, W)),
      zariskiToE C M W (c • s) =
        @HSMul.hSMul (T.ringCatSheaf.obj.obj (op W)) (Q.obj (op W)) (Q.obj (op W))
          instHSMul c (zariskiToE C M W s) := by
    intro W c s
    let C₀ : T.Opens ⥤ Scheme.{u} := T.restrictFunctor ⋙ Over.forget T
    let γ : ∀ V : T.Opens, T.ringCatSheaf.obj.obj (op V) →+*
        globalFunctions (yoneda.obj (C₀.obj V)) := fun V =>
      (representedGlobalSectionsEvaluation (C₀.obj V)).symm.toRingHom.comp
        (T.restrictFunctorΓ.inv.app (op V)).hom
    let σW : B.obj.obj (op ((zariskiSiteF T).obj W)) :=
      ((structureSheafComparison (schemeStack T)).inv.hom.app (op ((zariskiSiteF T).obj W)))
        (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app
          (op ((zariskiSiteF T).obj W))) (γ W c))
    change zariskiToE C M W (c • s) = σW • zariskiToE C M W s
    have hσW_eq : σW =
        ((toSheafify K (structurePresheaf Y)).app (op ((zariskiSiteF T).obj W))) (γ W c) := by
      dsimp only [σW, structureSheafComparison, Iso.trans_inv, ObjectProperty.isoMk]
      have hcancel := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).hom_inv_id
          (op ((zariskiSiteF T).obj W)))
        (γ W c)
      change (toSheafify K (structurePresheaf Y)).app (op ((zariskiSiteF T).obj W))
        ((CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).inv.app
          (op ((zariskiSiteF T).obj W))
          (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app
            (op ((zariskiSiteF T).obj W))) (γ W c))) = _
      exact congrArg ((toSheafify K (structurePresheaf Y)).app (op ((zariskiSiteF T).obj W))) hcancel
    let cW : Γ(W, ⊤) := (T.restrictFunctorΓ.inv.app (op W)).hom c
    have hσW_pull : B.obj.map (zariskiIsoG T W).hom.op σW =
        schemeEtaleRingEquiv T W.ι cW := by
      rw [hσW_eq, schemeEtaleRingEquiv_apply]
      have hnat := ConcreteCategory.congr_hom
        ((toSheafify K (structurePresheaf Y)).naturality (zariskiIsoG T W).hom.op) (γ W c)
      refine hnat.symm.trans (congrArg
        ((toSheafify K (structurePresheaf Y)).app (op (schemeEtaleObj T W.ι))) ?_)
      apply Subtype.ext
      funext j
      show (globalFunctionsMap (EtaleSiteHom.φ (zariskiIsoG T W).hom).hom (γ W c)).1 j =
        (γ W c).1 j
      rw [zariskiIsoG_hom_φ]
      change (globalFunctionsMap (𝟙 (yoneda.obj (C₀.obj W))) (γ W c)).1 j = (γ W c).1 j
      erw [globalFunctionsMap_apply_val]
      cases j
      rfl
    have h_appLE_eq : (W.ι.appLE W ⊤ (by simp)).hom c = cW := by
      have h1 : W.ι.appLE W ⊤ (by simp) =
          (T.restrictFunctorΓ.inv.app (op W) : Γ(T, W) ⟶ Γ(W, ⊤)) := by
        let f₁ : op W ⟶ op (W.isOpenEmbedding.functor.obj (W.ι ⁻¹ᵁ W)) :=
          (homOfLE (fun _ ⟨y, _, hy⟩ => hy ▸ y.2)).op
        let f₂ : op (W.isOpenEmbedding.functor.obj (W.ι ⁻¹ᵁ W)) ⟶
            op (W.isOpenEmbedding.functor.obj ⊤) :=
          (homOfLE (fun _ ⟨y, _, hy⟩ => ⟨y, y.2, hy⟩)).op
        have hL : W.ι.appLE W ⊤ (by simp) = T.presheaf.map (f₁ ≫ f₂) := by
          simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app]
          exact (T.presheaf.map_comp f₁ f₂).symm
        rw [hL, Scheme.restrictFunctorΓ_inv_app]
        exact congrArg T.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      exact congrArg (fun f => f.hom c) h1
    apply zariskiToE_ext C W
    intro x
    have := C.etale_preimage_comp W x
    rw [zariskiToE_restrict, M.model.obj.bigPresheafOpensAddEquiv_smul, h_appLE_eq,
      map_smulₛₗ, zariskiPsi_smul, ← zariskiToE_restrict]
    dsimp only [etaleMap]
    refine (congrArg (· • E.val.map (zariskiCoverGEt C W x).op (zariskiToE C M W s)) ?_).trans
      (PresheafOfModules.map_smul E.val (zariskiCoverGEt C W x).op σW (zariskiToE C M W s)).symm
    change schemeEtaleRingEquiv T (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)
        (((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl).appTop cW) =
      B.obj.map (zariskiCoverGEt C W x).op σW
    have hstep : B.obj.map (zariskiCoverGEt C W x).op σW =
        B.obj.map (schemeEtaleHom T ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl)
          (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl)).op (B.obj.map (zariskiIsoG T W).hom.op σW) :=
      ConcreteCategory.congr_hom (B.obj.map_comp (zariskiIsoG T W).hom.op
        (schemeEtaleHom T ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl)
          (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl)).op) σW
    rw [hstep, hσW_pull]
    exact (schemeEtaleRingEquiv_naturality T ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl)
      (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) cW).symm
  have h_nat : ∀ {W' W : T.Opens} (i : W' ⟶ W) (s : Γ(M.model.obj, W)),
      etaleMap E ((zariskiSiteF T).map i) (zariskiToE C M W s) =
        zariskiToE C M W' (M.model.obj.presheaf.map i.op s) := by
    intro W' W i s
    apply zariskiToE_ext C W'
    intro x
    have hpre : (C.f x) ⁻¹ᵁ W' ≤ (C.f x) ⁻¹ᵁ W := fun u hu => i.le hu
    let inc : (((C.f x) ⁻¹ᵁ W' : (C.S x).Opens) : Scheme.{u}) ⟶
        (((C.f x) ⁻¹ᵁ W : (C.S x).Opens) : Scheme.{u}) := (C.S x).homOfLE hpre
    have hinc_ι : inc ≫ ((C.f x) ⁻¹ᵁ W).ι = ((C.f x) ⁻¹ᵁ W').ι := Scheme.homOfLE_ι _ _
    have hres_comm : (C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl ≫ T.homOfLE i.le =
        inc ≫ (C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl := by
      rw [← cancel_mono W.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hinc_ι]
    have := C.etale_preimage_comp W x
    have := C.etale_preimage_comp W' x
    have hcov_nat : zariskiCoverGEt C W' x ≫ (zariskiSiteF T).map i =
        schemeEtaleHom T inc (by rw [← Category.assoc, hinc_ι]) ≫ zariskiCoverGEt C W x := by
      have h1 : zariskiCoverGEt C W' x ≫ (zariskiSiteF T).map i =
          schemeEtaleHom T ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫
          ((zariskiIsoG T W').hom ≫ (zariskiSiteF T).map i) :=
        Category.assoc _ _ _
      have h2 := congrArg (schemeEtaleHom T ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫ ·) (zariskiIsoG_nat T i).symm
      have h3 : schemeEtaleHom T ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫
          (schemeEtaleHom T (T.homOfLE i.le) (by simp) ≫ (zariskiIsoG T W).hom) =
          (schemeEtaleHom T ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫
            schemeEtaleHom T (T.homOfLE i.le) (by simp)) ≫ (zariskiIsoG T W).hom :=
        (Category.assoc _ _ _).symm
      have h4 : schemeEtaleHom T ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl)
            (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) ≫
            schemeEtaleHom T (T.homOfLE i.le) (by simp) =
          schemeEtaleHom T inc (by rw [← Category.assoc, hinc_ι]) ≫
            schemeEtaleHom T ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl)
              (Scheme.Hom.resLE_comp_ι (C.f x) le_rfl) :=
        schemeEtaleHom_ext T _ _ (by
          change TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
              ((C.f x).resLE W' ((C.f x) ⁻¹ᵁ W') le_rfl) ≫
              TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (T.homOfLE i.le) =
            TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map inc ≫
              TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
                ((C.f x).resLE W ((C.f x) ⁻¹ᵁ W) le_rfl)
          rw [← Functor.map_comp, ← Functor.map_comp, hres_comm])
      exact h1.trans (h2.trans (h3.trans ((congrArg (· ≫ (zariskiIsoG T W).hom) h4).trans
        (Category.assoc _ _ _))))
    rw [etaleMap_comp, hcov_nat, ← etaleMap_comp, zariskiToE_restrict, zariskiToE_restrict]
    let mInc : Over.mk (((C.f x) ⁻¹ᵁ W').ι ≫ C.f x) ⟶ Over.mk (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x) :=
      Over.homMk inc (by dsimp only [Over.mk_hom]; rw [← Category.assoc, hinc_ι])
    let mW : Over.mk W'.ι ⟶ Over.mk W.ι := Over.homMk (T.homOfLE i.le) (by simp)
    have hmOver_comm : mInc ≫ zariskiCoverMOver C W x =
        zariskiCoverMOver C W' x ≫ mW := by
      apply Over.OverMorphism.ext
      exact hres_comm.symm
    have hsec : Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W' x)
          (M.model.obj.bigPresheafOpensAddEquiv W' (M.model.obj.presheaf.map i.op s)) =
        Scheme.Modules.bigSectionsRestrict M.model.obj mInc
          (Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x)
            (M.model.obj.bigPresheafOpensAddEquiv W s)) := by
      have hi : i = homOfLE i.le := Subsingleton.elim _ _
      rw [hi, ← Scheme.Modules.bigPresheaf_map_bigPresheafOpensAddEquiv M.model.obj i.le s]
      change Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W' x)
          (Scheme.Modules.bigSectionsRestrict M.model.obj mW
            (M.model.obj.bigPresheafOpensAddEquiv W s)) = _
      rw [← Scheme.Modules.bigSectionsRestrict_comp, ← Scheme.Modules.bigSectionsRestrict_comp,
        hmOver_comm]
    rw [hsec]
    let sW := Scheme.Modules.bigSectionsRestrict M.model.obj (zariskiCoverMOver C W x)
      (M.model.obj.bigPresheafOpensAddEquiv W s)
    apply (coordE_bijective C x ((C.f x) ⁻¹ᵁ W').ι).1
    rw [zariskiPsi_coordE]
    have haux : ∀ (z' : (((C.f x) ⁻¹ᵁ W' : (C.S x).Opens) : Scheme.{u}) ⟶ C.S x)
        (hz' : inc ≫ ((C.f x) ⁻¹ᵁ W).ι = z') [Etale (z' ≫ C.f x)],
        coordE C x z' (etaleMap E (schemeEtaleHom T inc (by rw [← Category.assoc, hz']))
          (zariskiPsi C M W x sW)) =
        coordM C M.model M.θ x z' (Scheme.Modules.bigSectionsRestrict M.model.obj
          (Over.homMk inc (by dsimp only [Over.mk_hom]; rw [← Category.assoc, hz']) :
            Over.mk (z' ≫ C.f x) ⟶ Over.mk (((C.f x) ⁻¹ᵁ W).ι ≫ C.f x)) sW) := by
      intro z' hz' _
      subst hz'
      rw [coordE_restrict, zariskiPsi_coordE, coordM_restrict]
    exact haux ((C.f x) ⁻¹ᵁ W').ι hinc_ι
  have hIsoMk : ∀ {R : T.Opensᵒᵖ ⥤ RingCat.{u}}
      (P₁ P₂ : PresheafOfModules.{u + 1} R)
      (toFun : ∀ W : T.Opens, P₁.obj (op W) → P₂.obj (op W))
      (invFun : ∀ W : T.Opens, P₂.obj (op W) → P₁.obj (op W))
      (h_hom_inv : ∀ (W : T.Opens) (x : P₁.obj (op W)), invFun W (toFun W x) = x)
      (h_inv_hom : ∀ (W : T.Opens) (y : P₂.obj (op W)), toFun W (invFun W y) = y)
      (h_add : ∀ (W : T.Opens) (x₁ x₂ : P₁.obj (op W)),
        toFun W (x₁ + x₂) = toFun W x₁ + toFun W x₂)
      (h_smul : ∀ (W : T.Opens) (c : R.obj (op W)) (x : P₁.obj (op W)),
        toFun W (c • x) = c • toFun W x)
      (h_nat : ∀ {W' W : T.Opens} (i : W' ⟶ W) (x : P₁.obj (op W)),
        toFun W' (P₁.map i.op x) = P₂.map i.op (toFun W x)),
      Nonempty (P₁ ≅ P₂) := by
    intro R P₁ P₂ toFun invFun h_hom_inv h_inv_hom h_add h_smul h_nat
    refine ⟨PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)⟩
    · let W := U.unop
      let homU : P₁.obj U ⟶ P₂.obj U :=
        ModuleCat.ofHom (X := P₁.obj U) (Y := P₂.obj U)
          { toFun := toFun W
            map_add' := h_add W
            map_smul' := h_smul W }
      let invU : P₂.obj U ⟶ P₁.obj U :=
        ModuleCat.ofHom (X := P₂.obj U) (Y := P₁.obj U)
          { toFun := invFun W
            map_add' := fun y₁ y₂ => by
              have h1 := (h_add W (invFun W y₁) (invFun W y₂)).trans
                (congrArg₂ (· + ·) (h_inv_hom W y₁) (h_inv_hom W y₂))
              exact (congrArg (invFun W) h1.symm).trans (h_hom_inv W _)
            map_smul' := fun c y => by
              have h1 := (h_smul W c (invFun W y)).trans (congrArg (c • ·) (h_inv_hom W y))
              exact (congrArg (invFun W) h1.symm).trans (h_hom_inv W _) }
      exact
        { hom := homU
          inv := invU
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext (h_hom_inv W))
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (h_inv_hom W)) }
    · exact ModuleCat.hom_ext (LinearMap.ext (fun x => h_nat i.unop x))
  exact hIsoMk (R := T.ringCatSheaf.obj)
    (uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj M.model.obj.val) Q
    (fun W (x : ULift.{u + 1} Γ(M.model.obj, W)) => zariskiToE C M W x.down)
    (fun W y => ULift.up (zariskiFromE C M W y))
    (fun W (x : ULift.{u + 1} Γ(M.model.obj, W)) => ULift.ext (h_hom_inv W x.down))
    (fun W y => h_inv_hom W y)
    (fun W (x₁ x₂ : ULift.{u + 1} Γ(M.model.obj, W)) => h_add W x₁.down x₂.down)
    (fun W c (x : ULift.{u + 1} Γ(M.model.obj, W)) => h_smul W c x.down)
    (fun {W' W} i (x : ULift.{u + 1} Γ(M.model.obj, W)) => (h_nat i x.down).symm)

private theorem nativeZariskiModule_of_etaleModuleHasRank_aux {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r) :
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    ∃ model : FiniteLocallyFreeSheaf T,
      FiniteLocallyFreeSheaf.isConstantRank T r model ∧
        Nonempty (uliftModulePresheaf.{u + 1} _ model.obj.val ≅
          ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
            chart.v chart.isEtale).obj
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison (schemeStack T)).inv).obj E)).val) := by
  obtain ⟨C⟩ := exists_etaleFrameCover E r hE
  obtain ⟨model, hRankModel, θ, hθ_comm⟩ := etaleFrameCover_descend C
  exact ⟨model, hRankModel, etaleFrameCover_zariskiIso C ⟨model, θ, hθ_comm⟩⟩

/-- A rank-r module on the small étale site of a scheme has a finite locally free native
Zariski model whose lifted identity-chart presheaf agrees with its Zariski restriction. -/
@[blueprint "stack_projective_bundle_test_module_native_zariski_model_exists"]
private theorem nativeZariskiModule_of_etaleModuleHasRank_exists {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r) :
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    ∃ model : FiniteLocallyFreeSheaf T,
      Nonempty (uliftModulePresheaf.{u + 1} _ model.obj.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val) := by
  obtain ⟨model, _, hmodel⟩ := nativeZariskiModule_of_etaleModuleHasRank_aux E r hE
  exact ⟨model, hmodel⟩

@[blueprint "stack_projective_bundle_test_module_native_zariski_model_constant_rank"]
private theorem nativeZariskiModule_of_etaleModuleHasRank_constantRank {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r)
    (model : FiniteLocallyFreeSheaf T)
    (hmodel :
      let hT := schemeStack_isDeligneMumford T
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      Nonempty (uliftModulePresheaf.{u + 1} _ model.obj.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val)) :
    FiniteLocallyFreeSheaf.isConstantRank T r model := by
  obtain ⟨model₀, hrank₀, ⟨hiso₀⟩⟩ := nativeZariskiModule_of_etaleModuleHasRank_aux E r hE
  obtain ⟨hmodel⟩ := hmodel
  obtain ⟨eObj⟩ := uliftModulePresheaf_reflectIso (hmodel ≪≫ hiso₀.symm)
  let e : model ≅ model₀ := ObjectProperty.isoMk _ eObj
  exact (FiniteLocallyFreeSheaf.isConstantRank T r).prop_of_iso e.symm hrank₀

@[blueprint "stack_projective_bundle_test_module_native_zariski_model"]
private theorem nativeZariskiModule_of_etaleModuleHasRank {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (r : ℕ)
    (hE : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj E) r) :
    let hT := schemeStack_isDeligneMumford T
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    ∃ model : FiniteLocallyFreeSheaf T,
      FiniteLocallyFreeSheaf.isConstantRank T r model ∧
        Nonempty (uliftModulePresheaf.{u + 1} _ model.obj.val ≅
          ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
            chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison (schemeStack T)).inv).obj E)).val) := by
  obtain ⟨model, hmodel⟩ := nativeZariskiModule_of_etaleModuleHasRank_exists E r hE
  exact ⟨model, nativeZariskiModule_of_etaleModuleHasRank_constantRank E r hE model hmodel,
    hmodel⟩

/-- The native Zariski lift is the sheafification of its presheaf lift. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.nativeZariskiModuleLift_sheafifyPresheafLift"]
private theorem nativeZariskiModuleLift_sheafifyPresheafLift
    {T : Scheme.{u}} (M : T.Modules) :
    Nonempty ((nativeZariskiModuleLift T).obj M ≅
      (PresheafOfModules.sheafification (𝟙 _)).obj ((nativeZariskiPresheafLift T).obj M)) := by
  exact ⟨Iso.refl _⟩

private theorem nativeZariskiModuleLift_directImageUnderlyingPresheaf_aux
    {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (M : T.Modules)
    (hM :
      let hT := schemeStack_isDeligneMumford T
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      uliftModulePresheaf.{u + 1} _ M.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val) :
    Nonempty ((nativeZariskiPresheafLift T).obj M ≅
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E).val)) := by
  let hT := schemeStack_isDeligneMumford T
  let Y := (schemeStack T).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let J₀ := _root_.Opens.grothendieckTopology T
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  let φ := etaleZariskiRingedToposMorphism T
  let g := φ.geometric
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let B := structureSheafCommRing Y
  let _ : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts g.R := inferInstance
  let _ : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  have hμ : ∀ (X₁ X₂ : Sheaf K (Type (u + 1))) (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (x : X₁.obj.obj (F.op.obj U)) (y : X₂.obj.obj (F.op.obj U)),
      (Functor.LaxMonoidal.μ g.R X₁ X₂).hom.app U (x, y) = (x, y) := by
    intro X₁ X₂ U x y
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst g.R X₁ X₂)) U) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd g.R X₁ X₂)) U) (x, y)
    exact Prod.ext h₁ h₂
  have hadd : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (x y : E.val.obj (F.op.obj U)),
      @HAdd.hAdd
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        instHAdd x y =
      @HAdd.hAdd
        (E.val.obj (F.op.obj U))
        (E.val.obj (F.op.obj U))
        (E.val.obj (F.op.obj U))
        instHAdd x y := by
    intro U x y
    let X := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj E
    let _ : AddGrpObj X := Sheaf.moduleSheafAdditiveObject B E
    change (g.R.map (AddMonObj.add (X := X))).hom.app U
      ((Functor.LaxMonoidal.μ g.R X X).hom.app U (x, y)) = x + y
    rw [hμ X X U x y]
    rfl
  let C := T.restrictFunctor ⋙ Over.forget T
  let γ : ∀ W : T.Opens, T.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (T.restrictFunctorΓ.inv.app (op W)).hom
  have hring : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (r : (TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U),
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r =
      ((structureSheafComparison (schemeStack T)).inv.hom.app (F.op.obj U))
        (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
          (γ (e.inverse.obj U.unop) r.down)) := by
    intro U r
    have hL : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r =
      ((toSheafify K (structurePresheaf Y)).app (F.op.obj U)) (γ (e.inverse.obj U.unop) r.down) := by
      have hadj : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
          φ.structureMap = _ :=
        Equiv.apply_symm_apply
          ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B) _
      let _ : G.IsContinuous J₀ K :=
        openRestriction_isContinuous Y T G
          (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
      let _ : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
      have hδ := Classical.choose_spec (Sheaf.ringedDirectImage_precomposition F g rfl) B
      have hδ_app : ∀ s : B.obj.obj (F.op.obj U),
          ((Classical.choose (Sheaf.ringedDirectImage_precomposition F g rfl)).hom.app B).hom.app U s = s := by
        intro s
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ) U) s
      have heval := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hadj) U) r
      exact heval.trans (hδ_app _)
    have hR : ((structureSheafComparison (schemeStack T)).inv.hom.app (F.op.obj U))
        (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
          (γ (e.inverse.obj U.unop) r.down)) =
      ((toSheafify K (structurePresheaf Y)).app (F.op.obj U))
        (γ (e.inverse.obj U.unop) r.down) := by
      dsimp only [structureSheafComparison, Iso.trans_inv, ObjectProperty.isoMk]
      have hcancel := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).hom_inv_id
          (F.op.obj U))
        (γ (e.inverse.obj U.unop) r.down)
      change (toSheafify K (structurePresheaf Y)).app (F.op.obj U)
        ((CategoryTheory.isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).inv.app
          (F.op.obj U)
          (((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app (F.op.obj U))
            (γ (e.inverse.obj U.unop) r.down))) = _
      exact congrArg ((toSheafify K (structurePresheaf Y)).app (F.op.obj U)) hcancel
    exact hL.trans hR.symm
  have hsmul : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (r : (TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U)
      (x : E.val.obj (F.op.obj U)),
      @HSMul.hSMul
        ((TauCeti.SheafOfModules.ringCatSheaf A).obj.obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        ((((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        instHSMul r x =
      @HSMul.hSMul
        (T.ringCatSheaf.obj.obj (e.inverse.op.obj U))
        ((((zariskiRestriction Y T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val).obj
          (e.inverse.op.obj U))
        ((((zariskiRestriction Y T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val).obj
          (e.inverse.op.obj U))
        instHSMul r.down x := by
    intro U r x
    let X := (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj E
    let SR := (sheafCompose K (forget CommRingCat.{u + 1})).obj B
    let s : B.obj.obj (F.op.obj U) :=
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv A B)
        φ.structureMap).hom.app U r
    have h1 : (g.R.map (Sheaf.moduleSheafScalarAction B E)).hom.app U
        ((Functor.LaxMonoidal.μ g.R SR X).hom.app U (s, x)) = s • x := by
      rw [hμ SR X U s x]
      rfl
    exact h1.trans (congrArg (fun c : B.obj.obj (F.op.obj U) => c • x) (hring U r))
  refine ⟨PresheafOfModules.isoMk (fun U => ?_) (fun {U V} i => ?_)⟩
  · let W := e.inverse.op.obj U
    let homU : ((nativeZariskiPresheafLift T).obj M).obj U ⟶
        (((Sheaf.moduleDirectImage φ).obj E).val).obj U :=
      ModuleCat.ofHom
        (X := ((nativeZariskiPresheafLift T).obj M).obj U)
        (Y := (((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        { toFun := fun x => (hM.hom.app W) x
          map_add' := fun x y =>
            (map_add (hM.hom.app W).hom x y).trans (hadd U _ _).symm
          map_smul' := fun r x =>
            ((hM.hom.app W).hom.map_smul r.down x).trans (hsmul U r _).symm }
    let invU : (((Sheaf.moduleDirectImage φ).obj E).val).obj U ⟶
        ((nativeZariskiPresheafLift T).obj M).obj U :=
      ModuleCat.ofHom
        (X := (((Sheaf.moduleDirectImage φ).obj E).val).obj U)
        (Y := ((nativeZariskiPresheafLift T).obj M).obj U)
        { toFun := fun y => (hM.inv.app W) y
          map_add' := fun y₁ y₂ =>
            (congrArg (hM.inv.app W) (hadd U y₁ y₂)).trans ((hM.inv.app W).hom.map_add' y₁ y₂)
          map_smul' := fun r y =>
            (congrArg (hM.inv.app W) (hsmul U r y)).trans
              ((hM.inv.app W).hom.map_smul r.down y) }
    exact
      { hom := homU
        inv := invU
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact congrArg (fun f => (f.app W) x) hM.hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro y
          exact congrArg (fun f => (f.app W) y) hM.inv_hom_id }
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (hM.hom.naturality (e.inverse.op.map i)) x

/-- The underlying abelian presheaf of the native Zariski presheaf lift agrees with that of
the underlying presheaf of the module direct image along the étale-to-lifted-Zariski
ringed-topos morphism, once the universe-lifted underlying presheaf of the native module is
identified with the identity-chart Zariski restriction. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.nativeZariskiModuleLift_directImagePresheafComparison"]
private theorem nativeZariskiModuleLift_directImagePresheafComparison
    {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (M : T.Modules)
    (hM :
      let hT := schemeStack_isDeligneMumford T
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      Nonempty (uliftModulePresheaf.{u + 1} _ M.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val)) :
    Nonempty ((PresheafOfModules.toPresheaf _).obj ((nativeZariskiPresheafLift T).obj M) ≅
      (PresheafOfModules.toPresheaf _).obj
        (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E).val)) := by
  obtain ⟨hM⟩ := hM
  obtain ⟨iso⟩ := nativeZariskiModuleLift_directImageUnderlyingPresheaf_aux E M hM
  exact ⟨(PresheafOfModules.toPresheaf _).mapIso iso⟩

/-- Let `T` be a scheme, `E` a module on its small étale site, and `M` a module on its
Zariski site. Assume an isomorphism of presheaves of modules on `T.Opens`, over the structure
sheaf of `T`, from the value-universe lift of `M` to the identity-chart Zariski restriction
of `E` after restricting scalars along the inverse structure-sheaf comparison. Reindexing
`M` along `AsSmall.equiv` and lifting its values by `ULift` gives a presheaf of modules over
the lifted structure sheaf on the universe-lifted Zariski site. This presheaf is isomorphic,
in that category of presheaves of modules, to the underlying presheaf of the module direct
image of `E` along the canonical étale-to-lifted-Zariski ringed-topos morphism. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.0.HodgeAtoms.Stack.nativeZariskiModuleLift_directImageUnderlyingPresheaf"]
private theorem nativeZariskiModuleLift_directImageUnderlyingPresheaf
    {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (M : T.Modules)
    (hM :
      let hT := schemeStack_isDeligneMumford T
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      uliftModulePresheaf.{u + 1} _ M.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val) :
    Nonempty ((nativeZariskiPresheafLift T).obj M ≅
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E).val)) :=
  nativeZariskiModuleLift_directImageUnderlyingPresheaf_aux E M hM

/-- The native Zariski lift and the étale-to-Zariski module direct image agree when the
universe-lifted underlying presheaf is identified with the identity-chart restriction. -/
@[blueprint "stack_projective_bundle_test_module_native_direct_image_iso"]
private theorem nativeZariskiModuleLift_iso_moduleDirectImage_of_identityChart
    {T : Scheme.{u}}
    (E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (M : T.Modules)
    (hM :
      let hT := schemeStack_isDeligneMumford T
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      Nonempty (uliftModulePresheaf.{u + 1} _ M.val ≅
        ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
          chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison (schemeStack T)).inv).obj E)).val)) :
    Nonempty ((nativeZariskiModuleLift T).obj M ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E) := by
  obtain ⟨hM⟩ := hM
  obtain ⟨eB⟩ := nativeZariskiModuleLift_directImageUnderlyingPresheaf E M hM
  let eC := TauCeti.SheafOfModules.sheafificationIso _
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E)
  exact ⟨(PresheafOfModules.sheafification (𝟙 _)).mapIso eB ≪≫ eC⟩

/-- A sheaf of modules with étale local frames of rank `r` pulls back to every test scheme with
a native finite locally free Zariski model of constant rank `r`. The model's native module lift
is isomorphic to the module direct image of the ordinary pullback along the canonical small
étale to lifted Zariski ringed-topos morphism. Its universe-lifted underlying presheaf is also
isomorphic to the underlying presheaf obtained by restricting that pullback to the identity
chart, with scalars transported by the structure-sheaf comparisons. -/
@[blueprint "stack_projective_bundle_test_module_native"]
theorem projectiveBundleTestModule_native_exists (r : ℕ) (hF : EtaleModuleHasRank F r)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    Nonempty (ProjectiveBundleTestModuleModel hY F r x) := by
  have hPullback : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack T)).inv).obj
        (projectiveBundleTestEtalePullback hY F x)) r :=
    projectiveBundleTestEtalePullback_hasRank hY F r hF x
  obtain ⟨model, hrank, hrestriction⟩ :=
    nativeZariskiModule_of_etaleModuleHasRank
      (projectiveBundleTestEtalePullback hY F x) r hPullback
  obtain ⟨hcomparison⟩ :=
    nativeZariskiModuleLift_iso_moduleDirectImage_of_identityChart
      (projectiveBundleTestEtalePullback hY F x) model.obj hrestriction
  obtain ⟨hr⟩ := hrestriction
  exact ⟨{ model := model
           comparison := hcomparison
           rank := hrank
           restriction := ⟨hr ≪≫
             ((SheafOfModules.forget _).mapIso
               (eqToIso (projectiveBundleTestModuleLarge_eq hY F x)).symm)⟩ }⟩

end HodgeAtoms.Stack
