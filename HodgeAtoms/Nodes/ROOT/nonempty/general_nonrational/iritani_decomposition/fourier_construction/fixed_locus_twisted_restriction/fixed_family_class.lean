module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_interfaces.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.derived_rank
import Mathlib.Topology.Order
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import StacksFrontier.Topology.Sheaves.Modules.TensorAndDuals.EpiOfConstantRank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Refinement
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_site_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.weight_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.invariant

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_class.dual_rank

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- A fixed stack equivalent over the complex point to a smooth connected projective variety has connected space of stack points. -/
theorem fixedStackPointsConnected (F : SmoothProjectiveComplexVariety)
    (G : FppfSliceStack S)
    (w : StackOver.Hom (⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ : StackOver S) (Base(G)))
    (hwF : w.left.IsFiberwiseEquiv) :
    ConnectedSpace (StackPoints (Base(G)).X) := by
  have hsurjId : Function.Surjective (StackPoints.ofScheme (𝟙 (schemeStack F.scheme))) := by
    intro p
    obtain ⟨a, rfl⟩ := Quot.exists_rep p
    set f : a.S ⟶ F.scheme := a.x.down.as with hfdef
    obtain ⟨t₀⟩ : Nonempty a.S := nonempty_of_isSpecOfField a.isSpecOfField
    have heq : (AlgebraicGeometry.Spec.map (f.residueFieldMap t₀)) ≫
        F.scheme.fromSpecResidueField (f t₀) =
        a.S.fromSpecResidueField t₀ ≫ f :=
      AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := f) t₀
    have hobj : (((schemeStack F.scheme).toSchPseudofunctor.map
        (AlgebraicGeometry.Spec.map (f.residueFieldMap t₀)).op.toLoc).toFunctor.obj
        (((schemeStack F.scheme).toSchPseudofunctor.map
          (F.scheme.fromSpecResidueField (f t₀)).op.toLoc).toFunctor.obj
          (show ULift.{1} (Discrete (F.scheme ⟶ F.scheme)) from ⟨⟨𝟙 F.scheme⟩⟩))) =
        (((schemeStack F.scheme).toSchPseudofunctor.map
          (a.S.fromSpecResidueField t₀).op.toLoc).toFunctor.obj a.x) := by
      apply ULift.ext
      apply Discrete.ext
      show (AlgebraicGeometry.Spec.map (f.residueFieldMap t₀)) ≫
          F.scheme.fromSpecResidueField (f t₀) ≫ 𝟙 F.scheme =
        a.S.fromSpecResidueField t₀ ≫ f
      rw [Category.comp_id]
      exact heq
    refine ⟨f t₀, ?_⟩
    apply Quot.sound
    show ∃ (L : Scheme) (_ : IsSpecOfField L) (i : L ⟶ Spec (F.scheme.residueField (f t₀)))
        (j : L ⟶ a.S), Nonempty ((((schemeStack F.scheme).toSchPseudofunctor.map
          i.op.toLoc).toFunctor.obj
          (((schemeStack F.scheme).toSchPseudofunctor.map
            (F.scheme.fromSpecResidueField (f t₀)).op.toLoc).toFunctor.obj
            (show ULift.{1} (Discrete (F.scheme ⟶ F.scheme)) from ⟨⟨𝟙 F.scheme⟩⟩))) ≅
        (((schemeStack F.scheme).toSchPseudofunctor.map
          j.op.toLoc).toFunctor.obj a.x))
    exact ⟨Spec (a.S.residueField t₀), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      AlgebraicGeometry.Spec.map (f.residueFieldMap t₀), a.S.fromSpecResidueField t₀,
      ⟨eqToIso hobj⟩⟩
  have hcontOfScheme : ∀ (X : StackInGroupoids) (U : Scheme)
      (p : StackInGroupoids.Hom (schemeStack U) X), Continuous (StackPoints.ofScheme p) := by
    intro X U p
    rw [continuous_iff_coinduced_le]
    show TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance ≤
      ⨆ (U : Scheme) (p : StackInGroupoids.Hom (schemeStack U) X),
        TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance
    apply le_trans (le_iSup (fun p : StackInGroupoids.Hom (schemeStack U) X =>
      TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance) p)
    exact le_iSup (fun U : Scheme => ⨆ p : StackInGroupoids.Hom (schemeStack U) X,
      TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance) U
  have hcontId : Continuous (StackPoints.ofScheme (𝟙 (schemeStack F.scheme))) :=
    hcontOfScheme _ _ _
  have hconnL : ConnectedSpace (StackPoints (schemeStack F.scheme)) := by
    have hpre : IsPreconnected (Set.univ : Set (StackPoints (schemeStack F.scheme))) := by
      have h := IsConnected.image isConnected_univ _ hcontId.continuousOn
      rw [Set.image_univ, Set.range_eq_univ.mpr hsurjId] at h
      exact h.isPreconnected
    have pt : F.scheme := Classical.choice inferInstance
    exact { toNonempty := ⟨StackPoints.ofScheme (𝟙 (schemeStack F.scheme)) pt⟩,
            isPreconnected_univ := hpre }
  have hRel : ∀ ⦃a b : StackFieldPoint (schemeStack F.scheme).toSchPseudofunctor⦄,
      StackPoints.Rel a b →
      StackPoints.Rel (⟨a.S, a.isSpecOfField,
          (w.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩ :
        StackFieldPoint (Base(G)).X.toSchPseudofunctor)
        ⟨b.S, b.isSpecOfField, (w.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩ := by
    intro a b h
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
    refine StackPoints.rel_iff.mpr ⟨L, hL, i, j, ⟨?_⟩⟩
    exact (asIso ((w.left.naturality i.op.toLoc).hom.toNatTrans.app a.x)).symm ≪≫
      ((w.left.app ⟨Opposite.op L⟩).toFunctor.mapIso e) ≪≫
        (asIso ((w.left.naturality j.op.toLoc).hom.toNatTrans.app b.x))
  have hsurjMap : Function.Surjective (StackPoints.map
      (fun a => (⟨a.S, a.isSpecOfField,
        (w.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩ :
        StackFieldPoint (Base(G)).X.toSchPseudofunctor)) hRel) := by
    intro p
    obtain ⟨b, rfl⟩ := Quot.exists_rep p
    haveI : ((w.left.app ⟨Opposite.op b.S⟩).toFunctor).IsEquivalence :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hwF b.S
    obtain ⟨a', ⟨e⟩⟩ :=
      (inferInstance : CategoryTheory.Functor.EssSurj
        ((w.left.app ⟨Opposite.op b.S⟩).toFunctor)).mem_essImage b.x
    refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, a'⟩, ?_⟩
    show StackPoints.map _ _ (StackPoints.mk ⟨b.S, b.isSpecOfField, a'⟩) = Quot.mk _ b
    rw [StackPoints.map_mk]
    apply Quot.sound
    show ∃ (L : Scheme) (_ : IsSpecOfField L) (i : L ⟶ b.S) (j : L ⟶ b.S),
      Nonempty (((Base(G)).X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((w.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a') ≅
        ((Base(G)).X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)
    have e' : ((Base(G)).X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.obj
          ((w.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a') ≅
        ((Base(G)).X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.obj b.x :=
      (asIso (((Base(G)).X.toSchPseudofunctor.mapId ⟨Opposite.op b.S⟩).hom.toNatTrans.app
        ((w.left.app ⟨Opposite.op b.S⟩).toFunctor.obj a'))) ≪≫ e ≪≫
        (asIso (((Base(G)).X.toSchPseudofunctor.mapId ⟨Opposite.op b.S⟩).hom.toNatTrans.app
          b.x)).symm
    exact ⟨b.S, b.isSpecOfField, 𝟙 b.S, 𝟙 b.S, ⟨e'⟩⟩
  have hcontMap : Continuous (StackPoints.map
      (fun a => (⟨a.S, a.isSpecOfField,
        (w.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩ :
        StackFieldPoint (Base(G)).X.toSchPseudofunctor)) hRel) := by
    rw [continuous_iff_coinduced_le]
    show TopologicalSpace.coinduced _ (⨆ (U : Scheme)
        (p : StackInGroupoids.Hom (schemeStack U) (schemeStack F.scheme)),
        TopologicalSpace.coinduced (StackPoints.ofScheme p) inferInstance) ≤ _
    rw [coinduced_iSup]
    apply iSup_le; intro U
    rw [coinduced_iSup]
    apply iSup_le; intro p
    rw [coinduced_compose]
    have heqfun : (StackPoints.map (fun a => (⟨a.S, a.isSpecOfField,
          (w.left.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩ :
          StackFieldPoint (Base(G)).X.toSchPseudofunctor)) hRel) ∘
        (StackPoints.ofScheme p) =
        StackPoints.ofScheme (p.vcomp w.left) := by
      funext y
      show StackPoints.map _ _ (StackPoints.ofScheme p y) =
        StackPoints.ofScheme (p.vcomp w.left) y
      simp only [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.map_mk]
      apply Quot.sound
      refine ⟨Spec (U.residueField y), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      have hnat : ((w.left.app ⟨Opposite.op (Spec (U.residueField y))⟩).toFunctor.obj
            (((schemeStack F.scheme).toSchPseudofunctor.map
              (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
              ((p.app ⟨Opposite.op U⟩).toFunctor.obj
                (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))) ≅
          (((Base(G)).X.toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
            (((p.vcomp w.left).app ⟨Opposite.op U⟩).toFunctor.obj
              (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
        (asIso ((w.left.naturality (U.fromSpecResidueField y).op.toLoc).hom.toNatTrans.app
          ((p.app ⟨Opposite.op U⟩).toFunctor.obj
            (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))
      exact (asIso (((Base(G)).X.toSchPseudofunctor.mapId
          ⟨Opposite.op (Spec (U.residueField y))⟩).hom.toNatTrans.app _)) ≪≫ hnat ≪≫
        (asIso (((Base(G)).X.toSchPseudofunctor.mapId
          ⟨Opposite.op (Spec (U.residueField y))⟩).hom.toNatTrans.app _)).symm
    rw [heqfun]
    exact continuous_iff_coinduced_le.mp (hcontOfScheme _ _ _)
  haveI : ConnectedSpace (StackPoints (Base(G)).X) := by
    haveI := hconnL
    have hpre : IsPreconnected (Set.univ : Set (StackPoints (Base(G)).X)) := by
      have h := IsConnected.image (isConnected_univ (α := StackPoints (schemeStack F.scheme)))
        _ hcontMap.continuousOn
      rw [Set.image_univ, Set.range_eq_univ.mpr hsurjMap] at h
      exact h.isPreconnected
    have pt : F.scheme := Classical.choice inferInstance
    exact { toNonempty := ⟨StackPoints.map _ hRel
        (StackPoints.ofScheme (𝟙 (schemeStack F.scheme)) pt)⟩,
            isPreconnected_univ := hpre }
  exact inferInstance

/-- When the moving dual sequence of a fixed component is the sum of the bundles `V j`, the fixed
part of the obstruction theory has the total rank minus the ranks of the `V j`. -/
@[blueprint "HodgeAtoms.fixedFamily_virtualClass"]
theorem fixedFamily_virtualClass (F : SmoothProjectiveComplexVariety)
    {Y : Over S} (i : F.over ⟶ Y)
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (f : StackInGroupoids.Hom (Base(G)).X (schemeStack Y.left))
    {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    (inc : StackOver.Hom (Base(G)) X) (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory X.toBase hX.1 hS) {r₁ r₀ : ℕ}
    (he : E.HasRanks r₁ r₀)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (desc : _) (x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1))
    (ht : AbsoluteRestrictedVirtualLocalizationTerm 1 G hG hX.1 hS inc E.presentation
      E.morphism desc (trivialEquivariantDMStack G hG 1) x)
    (hm : bigJFixedMovingPresentation G hG F i V χ f
      ((dmStackDerivedPullback inc.left hX.1 hG.1).obj (DerivedCategory.Q.obj E.resolution)) desc) :
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q : StackOver.Hom (Base(G)) base := StackOver.Hom.mk' (Base(G)).toBase (fun _ _ => rfl)
    let Fc := trivialEquivariantDMStack G hG 1
    ∃ (hB : SmoothAlgebraicStackOfDimension base 0)
      (E₀ : RelativePerfectObstructionTheory q.left hG.1 hB.1)
      (a₁ a₀ : ℕ) (H : BehrendFantechiConeWitness hG hB q E₀ a₁ a₀)
      (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
        (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
      (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
        (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d'),
      RestrictedMovingEulerCorrection 1 G hG
        ((dmStackDerivedPullback inc.left hX.1 hG.1).obj (DerivedCategory.Q.obj E.resolution))
        desc Fc (trivialActionQuotientProjection T G d' hd').left
        (localizedHomogeneousChowClass Fc _ (trivialEquivariantChowLift 1 G hG hd _
          (behrendFantechiVirtualClass hG hB q E₀ H))) x ∧
      (a₀ : ℤ) - a₁ = (r₀ : ℤ) - r₁ - ∑ j, ((V j).rank (genericPoint F.scheme) : ℤ) := by
  intro base q Fc
  obtain ⟨hB, cell, C, W, P, h₀, h₁, a₁, a₀, H, d, hd, d', hd', hmCorr⟩ :=
    bigJFixed_fixed_arrow 1 G hG hX.1 hS inc E.presentation E.morphism desc x ht
  obtain ⟨Pr, N₁, N₀, hPrvan⟩ := fixedFamilyMovingData 1 G hG _ desc _ _ _ x hmCorr
  have hm' := (bigJFixedMovingPresentation_iff G hG F i V χ f _ desc).mp hm
  have hSeq := hm' d hd Pr hPrvan N₁ N₀
  obtain ⟨w, hwF, hwEq, Cw, hCwIso, hSeq⟩ := hSeq
  have hSeqRank : (N₀.characters.attach.map N₀.rank).sum =
      ((Finset.univ.sort (· ≤ ·)).map fun j => (V j).rank (genericPoint F.scheme)).sum +
        (N₁.characters.attach.map N₁.rank).sum :=
    fixedFamilyMovingSequenceRank _ _ _ _ _ _ _ _ hSeq
  haveI := fixedStackPointsConnected F G w hwF
  have hUniq := etaleModuleHasRank_unique G hG
  obtain ⟨ρ₁, hρ₁⟩ := exists_etaleModuleHasRank_of_finiteLocallyFree_connected hG.1
    (Pr.complex.X (-1)) (Pr.locallyFree (-1))
  obtain ⟨ρ₀, hρ₀⟩ := exists_etaleModuleHasRank_of_finiteLocallyFree_connected hG.1
    (Pr.complex.X 0) (Pr.locallyFree 0)
  obtain ⟨φ₁, hφ₁⟩ := exists_etaleModuleHasRank_of_finiteLocallyFree_connected hG.1
    ((Pr.weightSubbundleComplex 1).X (-1))
    ((splitTorus_moduleWeightProjectors 1 G hG.1).2.2.2.2.2.1 (Pr.complex.X (-1))
      (Pr.locallyFree (-1)) (Pr.quasicoherent (-1)) (Pr.lin (-1)) |>.1 1)
  obtain ⟨φ₀, hφ₀⟩ := exists_etaleModuleHasRank_of_finiteLocallyFree_connected hG.1
    ((Pr.weightSubbundleComplex 1).X 0)
    ((splitTorus_moduleWeightProjectors 1 G hG.1).2.2.2.2.2.1 (Pr.complex.X 0)
      (Pr.locallyFree 0) (Pr.quasicoherent 0) (Pr.lin 0) |>.1 1)
  have hSub₁ := fixedWeightRankOfDual G hG _ (Pr.locallyFree (-1)) _ _ N₁
  have hSub₀ := fixedWeightRankOfDual G hG _ (Pr.locallyFree 0) _ _ N₀
  have hDecomp₁ := fixedMovingWeightRankSum G hG _ (Pr.locallyFree (-1)) _ _ N₁ φ₁ hφ₁ hSub₁
  have hDecomp₀ := fixedMovingWeightRankSum G hG _ (Pr.locallyFree 0) _ _ N₀ φ₀ hφ₀ hSub₀
  have hρ₁eq := hUniq _ (Pr.locallyFree (-1)) _ _ hρ₁ hDecomp₁
  have hρ₀eq := hUniq _ (Pr.locallyFree 0) _ _ hρ₀ hDecomp₀
  have hInvTot := fixedPullbackRankDifference G hG hX inc hS E he desc Pr
    hPrvan ρ₁ ρ₀ hρ₁ hρ₀
  have hSumSort : (((Finset.univ.sort (· ≤ ·)).map
      fun j => (V j).rank (genericPoint F.scheme)).sum : ℤ) =
      ∑ j, ((V j).rank (genericPoint F.scheme) : ℤ) := by
    rw [(Finset.sort_perm_toList _ _).map _ |>.sum_eq]
    simp [Finset.sum]
  let jterm : StackOver.Hom base base := 𝟙 base.toOver
  let φ₀map := fixedFullObstructionWeightZeroMorphism (hX := hX.1) (hS := hS) (hB := hB.1)
    inc.left jterm.left cell E.presentation C E.morphism W
  let E₀ := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hG.1 hB.1 C _ P φ₀map h₀ h₁
  have hInvFix := fixedWeightZeroRankDifference G hG _ desc Pr hPrvan W P hB.1 C φ₀map h₀ h₁
    a₁ a₀ H.presentation.obstructionRanks φ₁ φ₀ hφ₁ hφ₀
  refine ⟨hB, E₀, a₁, a₀, H, d, hd, d', hd', hmCorr, ?_⟩
  have hSeqRankZ : ((N₀.characters.attach.map N₀.rank).sum : ℤ) =
      (∑ j, ((V j).rank (genericPoint F.scheme) : ℤ)) +
        ((N₁.characters.attach.map N₁.rank).sum : ℤ) := by
    rw [← hSumSort]
    exact_mod_cast hSeqRank
  have e₀ : (ρ₀ : ℤ) = (φ₀ : ℤ) + ((N₀.characters.attach.map N₀.rank).sum : ℤ) := by
    exact_mod_cast hρ₀eq
  have e₁ : (ρ₁ : ℤ) = (φ₁ : ℤ) + ((N₁.characters.attach.map N₁.rank).sum : ℤ) := by
    exact_mod_cast hρ₁eq
  linarith [hInvTot, hInvFix, e₀, e₁, hSeqRankZ]

end HodgeAtoms
