module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_tensor_ge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
public section
open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated


open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- After any derived pullback the split cotangent complex with flat differential
sheaves preserves lower cohomology bounds under tensor product. -/
theorem cechCotangentTensorGE
    {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    {D : Type (u + 1)} [SmallCategory.{u + 1} D] {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify Ktop AddCommGrpCat.{u + 1}]
    [Ktop.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {S : Sheaf Ktop CommRingCat.{u + 1}}
    (φ : Sheaf.RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf U) S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (hAug : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Ringed t).structureMap).choose))
    (hΩt : _root_.Flat.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U)
      (sheafDifferentialPair (Ringed t).structureMap).1)
    (hΩp₁ : _root_.Flat.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf W)
      (sheafDifferentialPair (Ringed p₁).structureMap).1)
    (E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf S))) (n : ℤ) [E.IsGE n] :
    letI := derived_monoidal_structure S
    (((Sheaf.ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf U) S φ).obj
      (DerivedCategory.Q.obj (cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht))) ⊗ E).IsGE n := by
  let := derived_monoidal_structure S
  let R := SimplicialSpaceEtaleSite.structureSheaf U
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures R S φ
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  obtain ⟨cs, tr⟩ := derivedSheafTensorRight_triangulated S E
  let F := L ⋙ tensorRight E
  let αring := (sheafCompose (SimplicialSpaceEtaleSite.topology U)
      (forget₂ CommRingCat RingCat.{u + 1})).map (Ringed d).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (SimplicialSpaceEtaleSite.topology U)).inv.app
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) αring.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward αring.hom
  let _ : (SheafOfModules.pushforward.{u + 1} αring).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward αring
  let βring := (sheafCompose Ktop
      (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      Ktop).inv.app
      (ringCatSheaf S)
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) βring.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward βring.hom
  let _ : (SheafOfModules.pushforward.{u + 1} βring).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward βring
  have hs : ∀ (N : SheafOfModules.{u+1} (ringCatSheaf R)), _root_.Flat R N →
      (F.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj N))).IsGE n := by
    intro N hN
    have : IsIso (ringedToposSinglePullbackComparison φ 0 N) :=
      singlePullbackIsIsoOfFlat R S φ N hN 0
    have h := derivedTensorSingleFlatGE S _ ((Sheaf.modulePullback_preserves_flat R S φ).1 _ hN) E n
    exact @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
      (((tensorRight E).mapIso (asIso (ringedToposSinglePullbackComparison φ 0 N)).symm) ≪≫
        F.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)) n h
  obtain ⟨M,m,⟨eM⟩,⟨e⟩⟩ := cechCotangentCochainSplit_exists_twoTerm_iso t p₁ p₂ d hd₁ hd₂ ht hAug
  let f := (CochainComplex.singleFunctor _ 0).map m
  have hT := F.map_distinguished _ (DerivedCategory.mappingCocone_triangle_distinguished f)
  have hM := hs _ ((Sheaf.modulePullback_preserves_flat _ _ (Ringed d)).1 _ hΩp₁)
  have h3 := @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    (F.mapIso (DerivedCategory.Q.mapIso ((CochainComplex.singleFunctor _ 0).mapIso eM.symm))) n hM
  have h3' := DerivedCategory.TStructure.t.isGE_of_ge
    (F.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M))) (n - 1) n (by omega)
  have h1 := DerivedCategory.TStructure.t.isGE₁ _ hT n (hs _ hΩt) h3'
  exact @CategoryTheory.Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _ (F.mapIso e.symm) n h1

end HodgeAtoms.Stack
