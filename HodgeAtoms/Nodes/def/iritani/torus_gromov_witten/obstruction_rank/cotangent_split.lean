module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_rings
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mappingCocone_single_zero_map_terms
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

attribute [local instance] cechSiteHasDerivedCategory

/-- A module sheaf isomorphic to a flat one is flat. -/
theorem flat_of_moduleIso {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (e : M ≅ N) (hM : _root_.Flat.{u} R M) : _root_.Flat.{u} R N := by
  have := hM.1
  have := hM.2
  let E := (MonoidalCategory.curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapIso e
  exact ⟨preservesFiniteLimits_of_natIso E, preservesFiniteColimits_of_natIso E⟩

/-- Let `t : U ⟶ V` be levelwise smooth with a split pair `(p₁, p₂, d)` over it, `p₁` levelwise
smooth, and let `a : U' ⟶ U`. If at a point `q` the pulled back differentials of `t` and of `p₁`
have free stalks of ranks `r₁` and `r₂`, then the stalk of the derived pullback of the corrected
cotangent complex is a complex of free modules of ranks `r₁` and `r₂` in degrees `0` and `1`. -/
theorem exists_stalk_cechCotangentCochainSplit
    {W U V U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : U' ⟶ U)
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    (htS : ∀ n, smoothSpaceHom (t.app n)) (hpS : ∀ n, smoothSpaceHom (p₁.app n))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (q : (SimplicialSpaceEtaleSite.topology U').Point)
    [HasDerivedCategory.{u + 1} (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj
      (SimplicialSpaceEtaleSite.structureSheaf U').obj))]
    (r₁ r₂ : ℕ)
    (h₁ : Nonempty ((Stacks.sheafModuleFiberOfCommRing q
        (SimplicialSpaceEtaleSite.structureSheaf U')).obj
          ((Sheaf.modulePullback _ _ (Ringed a)).obj
            (sheafDifferentialPair (Ringed t).structureMap).1) ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r₁) → (q.presheafFiber (A := CommRingCat.{u + 1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf U').obj)))
    (h₂ : Nonempty ((Stacks.sheafModuleFiberOfCommRing q
        (SimplicialSpaceEtaleSite.structureSheaf U')).obj
          ((Sheaf.modulePullback _ _ (Ringed a)).obj ((Sheaf.modulePullback _ _ (Ringed d)).obj
            (sheafDifferentialPair (Ringed p₁).structureMap).1)) ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r₂) → (q.presheafFiber (A := CommRingCat.{u + 1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf U').obj))) :
    ∃ F : CochainComplex (ModuleCat.{u + 1} ((q.presheafFiber (A := CommRingCat.{u + 1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf U').obj)) ℤ,
      Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{u + 1} (Fin r₁) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf U').obj)) ∧
      Nonempty (F.X 1 ≅ ModuleCat.of _ (ULift.{u + 1} (Fin r₂) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf U').obj)) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → IsZero (F.X i)) ∧
      Nonempty ((Stacks.derivedModuleFiber q (SimplicialSpaceEtaleSite.structureSheaf U')).obj
        ((Sheaf.ringedToposTotalLeftPullback _ _ (Ringed a)).obj
          (DerivedCategory.Q.obj (cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht))) ≅
        DerivedCategory.Q.obj F) := by
  obtain ⟨hAug, hΩt⟩ := simplicial_smooth_cotangent_comparison t htS
  obtain ⟨_, hΩp⟩ := simplicial_smooth_cotangent_comparison p₁ hpS
  obtain ⟨M, m, ⟨eM⟩, ⟨eC⟩⟩ :=
    cechCotangentCochainSplit_exists_twoTerm_iso t p₁ p₂ d hd₁ hd₂ ht hAug
  let G := CochainComplex.mappingCocone
    ((CochainComplex.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf U))) 0).map m)
  obtain ⟨e0⟩ := mappingCocone_single_zero_map_X_zero_iso m
  obtain ⟨e1⟩ := mappingCocone_single_zero_map_X_one_iso m
  have hz : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (G.X i) := mappingCocone_single_zero_map_support m
  let α := (sheafCompose (SimplicialSpaceEtaleSite.topology U)
      (forget₂ CommRingCat RingCat.{u + 1})).map (Ringed d).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (SimplicialSpaceEtaleSite.topology U)).inv.app
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward α.hom
  let _ : (SheafOfModules.pushforward.{u + 1} α).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward α
  have hM : _root_.Flat.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U) M :=
    flat_of_moduleIso.{u + 1} eM.symm ((Sheaf.modulePullback_preserves_flat _ _ (Ringed d)).1 _ hΩp)
  have hflat : ∀ i, _root_.Flat.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U) (G.X i) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; exact flat_of_moduleIso.{u + 1} e0.symm hΩt
    by_cases h1 : i = 1
    · subst h1; exact flat_of_moduleIso.{u + 1} e1.symm hM
    exact Sheaf.isZero_flat.{u + 1} _ _ (hz i h0 h1)
  have hLE : G.IsStrictlyLE 1 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hz i (by omega) (by omega)
  obtain ⟨F, hFX, ⟨eF⟩⟩ := exists_stalk_totalLeftPullback_of_flat _ _ (Ringed a) q G 1 hLE hflat
  let T := Sheaf.modulePullback.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U)
      (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed a) ⋙
    Stacks.sheafModuleFiberOfCommRing q (SimplicialSpaceEtaleSite.structureSheaf U')
  refine ⟨F, ?_, ?_, ?_, ⟨(Sheaf.ringedToposTotalLeftPullback.{u + 1} (SimplicialSpaceEtaleSite.structureSheaf U)
      (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed a) ⋙
    Stacks.derivedModuleFiber q (SimplicialSpaceEtaleSite.structureSheaf U')).mapIso eC ≪≫ eF⟩⟩
  · obtain ⟨e⟩ := hFX 0
    obtain ⟨f⟩ := h₁
    exact ⟨e ≪≫ T.mapIso e0 ≪≫ f⟩
  · obtain ⟨e⟩ := hFX 1
    obtain ⟨f⟩ := h₂
    exact ⟨e ≪≫ T.mapIso (e1 ≪≫ eM) ≪≫ f⟩
  · intro i h0 h1
    obtain ⟨e⟩ := hFX i
    have hAdd : (Sheaf.modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
        (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed a)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ (Ringed a)).choose
    exact (T.map_isZero (hz i h0 h1)).of_iso e

end HodgeAtoms.Stack
