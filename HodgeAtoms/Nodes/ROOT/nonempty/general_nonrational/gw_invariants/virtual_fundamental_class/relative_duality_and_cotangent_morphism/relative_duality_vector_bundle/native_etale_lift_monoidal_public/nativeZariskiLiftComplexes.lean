module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1
import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCofiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import StacksFrontier.CategoryTheory.Localization.MonoidalLiftUnique
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.Monoidal

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace NativeZariskiLiftAssembly

section Generic

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]

/-- The monoidal category of cochain complexes of sheaves of modules over a sheaf of rings,
via Mathlib's total tensor product. -/
instance monoidalCategoryCochain (R : Sheaf J CommRingCat.{1}) :
    MonoidalCategory (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
  HomologicalComplex.monoidalCategory (SheafOfModules.{1} (ringCatSheaf R)) (ComplexShape.up ℤ)

end Generic


variable (T : Scheme.{0})

/-- Exactness of the native Zariski module lift. -/
theorem moduleLift_exact_iff :
    (nativeZariskiModuleLift T).Additive ∧ PreservesFiniteLimits (nativeZariskiModuleLift T) ∧
      PreservesFiniteColimits (nativeZariskiModuleLift T) :=
  private_decl% (nativeZariskiModuleLift_exact T)

instance moduleLift_additive : (nativeZariskiModuleLift T).Additive :=
  (moduleLift_exact_iff T).1

instance moduleLift_preservesFiniteLimits : PreservesFiniteLimits (nativeZariskiModuleLift T) :=
  (moduleLift_exact_iff T).2.1

instance moduleLift_preservesFiniteColimits : PreservesFiniteColimits (nativeZariskiModuleLift T) :=
  (moduleLift_exact_iff T).2.2

/-- The degreewise lift of a cochain complex by the native Zariski module lift. -/
abbrev liftComplex :
    CochainComplex T.Modules ℤ ⥤
      CochainComplex (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ :=
  (nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)

/-! ### Flat-term K-flat subcategories and the lifted functor on them -/

/-- The flat-term K-flat full subcategory of Zariski cochain complexes. -/
abbrev FlatKFlat (T : Scheme.{0}) : ObjectProperty (CochainComplex T.Modules ℤ) :=
  fun K => CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat T.sheaf (K.X n)

/-- The flat-term K-flat full subcategory of lifted Zariski cochain complexes. -/
abbrev FlatKFlatZ (T : Scheme.{0}) :
    ObjectProperty
      (CochainComplex (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ) :=
  fun K => CochainComplex.IsKFlat K ∧ ∀ n,
    _root_.Flat.{1} (zariskiLiftedCommRingSheaf.{0, 1} T).1 (K.X n)

instance flatKFlat_monoidal : (FlatKFlat T).IsMonoidal :=
  flat_kflat_monoidal_closure T.sheaf

instance flatKFlatZ_monoidal : (FlatKFlatZ T).IsMonoidal :=
  flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{0, 1} T).1

/-- The lifted terms of a flat-term complex are flat. -/
theorem liftComplex_flat (K : CochainComplex T.Modules ℤ) (hK : FlatKFlat T K) :
    ∀ n, _root_.Flat.{1} (zariskiLiftedCommRingSheaf.{0, 1} T).1 (((liftComplex T).obj K).X n) :=
  fun n => nativeZariskiModuleLift_flat_obj T (hK.2 n)

/-- The degreewise lift of a flat-term K-flat complex is K-flat. -/
theorem liftComplex_isKFlat (K : CochainComplex T.Modules ℤ) (hK : FlatKFlat T K) :
    CochainComplex.IsKFlat ((liftComplex T).obj K) := by
  let F := nativeZariskiModuleLift T
  haveI : ∀ ι : Type, PreservesColimitsOfShape (Discrete ι) F :=
    fun _ => nativeZariskiModuleLift_preservesCoproducts T
  haveI : PreservesColimitsOfSize.{0, 0} F :=
    CategoryTheory.Limits.preservesColimits_of_preservesCoequalizers_and_coproducts F
  have hGen : ∀ X : T.Modules, ∃ (Y : T.Modules) (p : Y ⟶ X), Epi p ∧ Flat T.sheaf Y := by
    intro X
    obtain ⟨ι, Y, f, hf, hflat⟩ := flatSheafGenerators T.sheaf X
    exact ⟨_, f, hf, hflat⟩
  choose E p hp hE using hGen
  haveI : ∀ X, Epi (p X) := hp
  haveI : ∀ X, PreservesFiniteLimits (tensorLeft (E X)) := fun X => (hE X).1
  haveI : ∀ X, PreservesFiniteColimits (tensorLeft (E X)) := fun X => (hE X).2
  haveI : ∀ X, PreservesFiniteLimits (tensorLeft (F.obj (E X))) :=
    fun X => (nativeZariskiModuleLift_flat_obj T (hE X)).1
  haveI : ∀ X, PreservesFiniteColimits (tensorLeft (F.obj (E X))) :=
    fun X => (nativeZariskiModuleLift_flat_obj T (hE X)).2
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{0} (ringCatSheaf T.sheaf)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, 0, 0}
  have : AB5OfSize.{0, 0} (SheafOfModules.{0} (ringCatSheaf T.sheaf)) :=
    AB5OfSize_shrink.{0, 0, 0, 0} _
  have : HasFiniteBiproducts (SheafOfModules.{0} (ringCatSheaf T.sheaf)) :=
    Abelian.hasFiniteBiproducts
  have : CountableAB4 (SheafOfModules.{0} (ringCatSheaf T.sheaf)) :=
    CountableAB4.of_countableAB5 _
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, 1, 1}
  have : AB5OfSize.{0, 0} (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
    AB5OfSize_shrink.{0, 0, 1, 1} _
  have : HasFiniteBiproducts (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
    Abelian.hasFiniteBiproducts
  have : CountableAB4 (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) :=
    CountableAB4.of_countableAB5 _
  let Q := CochainComplex.kFlatResolution E p K
  let π : Q ⟶ K := CochainComplex.kFlatResolution.π E p K
  have hQ_qi : QuasiIso π := inferInstance
  have hQ_kflat : CochainComplex.IsKFlat Q := inferInstance
  have hQ_flat : ∀ n, Flat T.sheaf (Q.X n) := fun n => ⟨inferInstance, inferInstance⟩
  have hPQ : CochainComplex.IsKFlat ((liftComplex T).obj Q) :=
    CategoryTheory.Functor.isKFlat_map_kFlatResolution F E p K
  let Ck := CochainComplex.mappingCone π
  have hC_acyc : Ck.Acyclic := (CochainComplex.quasiIso_iff_acyclic_mappingCone π).1 hQ_qi
  have hC_kflat_flat :=
    (FlatKResolution.subcategory_localization.{0, 0} T.sheaf).2.1 π hQ_kflat hK.1 hQ_flat hK.2
  have hC_cycles_flat : ∀ n, Flat T.sheaf (Ck.cycles n) :=
    acyclic_kflat_cycles_flat T.sheaf Ck hC_acyc hC_kflat_flat.1 hC_kflat_flat.2
  have hPCk : CochainComplex.IsKFlat ((liftComplex T).obj Ck) := by
    refine isKFlat_of_flat_terms_and_cycles (zariskiLiftedCommRingSheaf.{0, 1} T).1 _ (fun i => ?_) (fun i => ?_)
    · exact liftComplex_flat T Ck hC_kflat_flat i
    · have eCyc : F.obj (Ck.cycles i) ≅ ((liftComplex T).obj Ck).cycles i :=
        (ShortComplex.mapCyclesIso (Ck.sc i) F).symm
      exact (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso eCyc)
        (nativeZariskiModuleLift_flat_obj T (hC_cycles_flat i))
  let S₀ := CochainComplex.mappingCone.triangleRotateShortComplex π
  have hS₀ : S₀.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting π n).shortExact
  have hsp₀ (n : ℤ) : IsSplitMono (S₀.f.f n) :=
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting π n).isSplitMono_f
  have hFS : (S₀.map (liftComplex T)).ShortExact ∧ ∀ i, IsSplitMono ((S₀.map (liftComplex T)).f.f i) := by
    refine ⟨?_, fun i => ?_⟩
    · exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => by
        have hi : (S₀.map (HomologicalComplex.eval _ _ i)).ShortExact :=
          ShortComplex.ShortExact.map_of_exact hS₀ (HomologicalComplex.eval _ _ i)
        exact hi.map_of_exact F
    · have hsp := hsp₀ i
      exact IsSplitMono.mk'
        { retraction := F.map (retraction (S₀.f.f i))
          id := by
            change F.map (S₀.f.f i) ≫ F.map (retraction (S₀.f.f i)) = 𝟙 _
            rw [← F.map_comp, IsSplitMono.id, F.map_id] }
  obtain ⟨hS₁, hsp₁⟩ := hFS
  have : CochainComplex.IsKFlat (S₀.map (liftComplex T)).X₂ := hPCk
  have hShiftQ : CochainComplex.IsKFlat
      ((((nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        shiftFunctor (HomologicalComplex (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
          (ComplexShape.up ℤ)) (1 : ℤ)).obj Q) :=
    CochainComplex.isKFlat_shift ((liftComplex T).obj Q) (1 : ℤ)
  have : CochainComplex.IsKFlat (S₀.map (liftComplex T)).X₃ :=
    @CochainComplex.isKFlat_of_iso _ _ _ _ _ _ _ _
      (((liftComplex T).commShiftIso (1 : ℤ)).app Q).symm hShiftQ
  exact hS₁.isKFlat_X₁

/-- The degreewise lift carries flat-term K-flat complexes to flat-term K-flat complexes. -/
theorem liftComplex_mem (K : CochainComplex T.Modules ℤ) (hK : FlatKFlat T K) :
    FlatKFlatZ T ((liftComplex T).obj K) :=
  ⟨liftComplex_isKFlat T K hK, liftComplex_flat T K hK⟩


end NativeZariskiLiftAssembly

end HodgeAtoms
