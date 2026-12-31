module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import all HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat

public noncomputable section

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The derived pullback of `cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht` along any
ringed-topos morphism `φ` lies in `D^{≥ 0}` whenever `t` has quasi-isomorphic degree-zero
augmentation onto a flat relative differential sheaf and `p₁` has flat relative differential
sheaf. -/
theorem cechCotangentCochainSplit_pullback_isGE_zero_of_flat
    {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    {D : Type (u + 1)} [SmallCategory.{u + 1} D] {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify Ktop AddCommGrpCat.{u + 1}]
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
      (sheafDifferentialPair (Ringed p₁).structureMap).1) :
    ((Sheaf.ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf U) S φ).obj
      (DerivedCategory.Q.obj (cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht))).IsGE 0 := by
  unfold cechCotangentCochainSplit
  dsimp only
  let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
  let i := structureSheafSectionOfRingedRetraction (Ringed p₁) (Ringed d) P.choose
  let j := structureSheafSectionOfRingedRetraction (Ringed p₂) (Ringed d) P.choose_spec.choose
  obtain ⟨eSplit⟩ := splitCorrectionModule_iso_modulePullback (Ringed p₁) (Ringed d) P.choose
  let αring := (sheafCompose (SimplicialSpaceEtaleSite.topology U)
      (forget₂ CommRingCat RingCat.{u + 1})).map (Ringed d).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (SimplicialSpaceEtaleSite.topology U)).inv.app
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) αring.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward αring.hom
  let _ : (SheafOfModules.pushforward.{u + 1} αring).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward αring
  have hFlatPB : _root_.Flat.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U)
      ((Sheaf.modulePullback (SimplicialSpaceEtaleSite.structureSheaf W)
        (SimplicialSpaceEtaleSite.structureSheaf U) (Ringed d)).obj
        (sheafDifferentialPair (Ringed p₁).structureMap).1) :=
    (Sheaf.modulePullback_preserves_flat _ _ (Ringed d)).1 _ hΩp₁
  let RU := SimplicialSpaceEtaleSite.structureSheaf U
  let M : SheafOfModules.{u + 1} (ringCatSheaf RU) :=
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf RU).obj)).obj
      (PresheafCotangent.augmentedModule
        (Over.mk (Under.homMk (Ringed d).structureMap.hom
            (congrArg InducedCategory.Hom.hom i.property) :
          Under.mk i.val.hom ⟶ Under.mk (𝟙 RU.obj))))
  have hFlatM : _root_.Flat.{u + 1} RU M := by
    have hEq := Sheaf.equationalFlat_of_flat RU _ hFlatPB
    refine Sheaf.flat_of_equationalFlat RU M fun X n a s hs => ?_
    have hs' : ∑ idx, a idx • (eSplit.hom.val.app (op X) (s idx)) = 0 := by
      have hlin : (eSplit.hom.val.app (op X)).hom (∑ idx, a idx • s idx) = 0 := by
        rw [hs, map_zero]
      rw [map_sum] at hlin
      simpa [map_smul] using hlin
    refine (SimplicialSpaceEtaleSite.topology U).superset_covering ?_
      (hEq X n a (fun idx => eSplit.hom.val.app (op X) (s idx)) hs')
    rintro Y g ⟨m, b, t', hst, hab⟩
    refine ⟨m, b, fun k => eSplit.inv.val.app (op Y) (t' k), fun idx => ?_, hab⟩
    have hnat : eSplit.inv.val.app (op Y)
          (((Sheaf.modulePullback _ _ (Ringed d)).obj
            (sheafDifferentialPair (Ringed p₁).structureMap).1).val.map g.op
              (eSplit.hom.val.app (op X) (s idx))) =
        M.val.map g.op (s idx) := by
      have h1 := ConcreteCategory.congr_hom (eSplit.inv.val.naturality g.op)
        (eSplit.hom.val.app (op X) (s idx))
      have h2 : eSplit.inv.val.app (op X) (eSplit.hom.val.app (op X) (s idx)) = s idx :=
        ConcreteCategory.congr_hom
          (congrArg (fun ψ : M ⟶ M => ψ.val.app (op X)) eSplit.hom_inv_id) (s idx)
      exact h1.trans (congrArg (M.val.map g.op) h2)
    rw [← hnat, hst idx, map_sum]
    exact Finset.sum_congr rfl fun k _ => (eSplit.inv.val.app (op Y)).hom.map_smul (b idx k) (t' k)
  exact cotangentCochainWithSplitCorrection_pullback_isGE_zero_of_flat
    (Ringed t).structureMap i.val j.val (Ringed d).structureMap
    i.property j.property P.choose_spec.choose_spec.2.2 φ hAug hΩt hFlatM

end HodgeAtoms.Stack
