module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_bridge
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization
public import StacksFrontier.AlgebraicGeometry.Stacks.EtaleLocalStructureRealization
public import StacksFrontier.AlgebraicGeometry.Stacks.SmallQuotientStackMap
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.QuotientStackDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.IntegralQuasiSeparatedStack
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.KeelMoriTheorem
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.ModuliFiniteType
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.ModuliSpaceSeparation
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.SpaceSeparationBridge
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackModuliSpace
public import StacksFrontier.AlgebraicGeometry.Stacks.VersalSituationBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.CoproductAlgebraic
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteProperQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PointsOfFiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMoriEtaleLocal.GeometricPoints
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientProjectionEtaleGroupoidScheme
public import StacksFrontier.AlgebraicGeometry.Stacks.ClassifyingStackUniversallyInjective
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
public import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality
public import StacksFrontier.AlgebraicGeometry.Stacks.CancelTwoFibreProductAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.LiftingAffinesRestriction
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsAlgebraicSpaceStack
public import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianPointsAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsEquivalenceHomeomorph
public import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationEquivalenceInvariance

/-!
# Keel–Mori bridge, part 1: sites, realization charts and the small quotient

Split out of `stacks_keel_mori_bridge` (compile time). Site-level continuity lemmas, the small
Keel–Mori cover of an étale groupoid realization, descent along étale surjections, and the
quotient's initiality and geometric points on a small site.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Cardinal
open _root_.Stacks.AlgebraicGeometry.Stack AlgebraicGeometry.Space

namespace HodgeAtoms.Stack.StacksKeelMoriBridge

universe u

local instance (priority := high) hasPullbacks_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

private lemma bigFppfSite_isCocontinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) :
    B.inclusion.IsCocontinuous B.topology Scheme.fppfTopology.{u} where
  cover_lift {T} {R} hR := by
    rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
    obtain ⟨P, hP, hPR⟩ := hR
    rw [Precoverage.mem_iff_exists_zeroHypercover] at hP
    obtain ⟨E, rfl⟩ := hP
    have hE : E.presieve₀ ∈ Scheme.fppfPrecoverage (B.inclusion.obj T) := E.mem₀
    obtain ⟨V, hV, ⟨φ⟩⟩ := Stacks.AlgebraicGeometry.exists_isCovering_refining_fppfCovering B T E.toPreZeroHypercover hE
    refine B.topology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck
        (show V.presieve₀ ∈ B.precoverage T from ⟨V, rfl, hV⟩))
    rw [Sieve.generate_le_iff]
    rintro W g ⟨j⟩
    change R (B.inclusion.map (V.f j))
    have hfac : B.inclusion.map (V.f j) = φ.h₀ j ≫ E.f (φ.s₀ j) := (φ.w₀ j).symm
    rw [hfac]
    exact R.downward_closed (hPR _ _ (Presieve.ofArrows.mk (φ.s₀ j))) (φ.h₀ j)

public theorem bigFppfOver_toScheme_isCocontinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsCocontinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} := by
  have : B.inclusion.IsCocontinuous B.topology Scheme.fppfTopology.{u} :=
    bigFppfSite_isCocontinuous_fppf B
  exact CategoryTheory.isCocontinuous_comp (Stacks.AlgebraicGeometry.BigFppfOver.forget B S hS) B.inclusion
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) B.topology

public theorem bigFppfOver_toScheme_isContinuous_fppf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} :=
  Functor.isContinuous_comp (Stacks.AlgebraicGeometry.BigFppfOver.forget B S hS) B.inclusion
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) B.topology Scheme.fppfTopology.{u}

/-- Convert a finite morphism in `BigFppfOver B S hS` into `Space.finiteMorphismProperty` on its
Yoneda image. -/
private lemma isFinite_yoneda_map_of_isFinite (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f)) :
    Stacks.AlgebraicGeometry.Space.IsFinite B S hS (yoneda.map f) := by
  obtain ⟨hProp, hQF⟩ := (IsFinite.iff_isProper_and_locallyQuasiFinite _).1 hf
  refine Stacks.AlgebraicGeometry.Space.isFinite_of_isProper_of_isLocallyQuasiFinite B S hS
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS X) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS Y) (yoneda.map f)
    (Stacks.AlgebraicGeometry.Space.isProper_yoneda_map B S hS f hProp) ?_
  refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType_inf_locallyQuasiFinite f).2 ?_
  exact ⟨((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 hf).2, hQF⟩

/-- The `sourceTarget` morphism of the realization of a groupoid scheme is finite whenever
`(t, s) : R ⟶ U ×_S U` is finite. -/
private lemma realization_sourceTarget_isFinite (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}}
    (hS : B.Contains S) (G : Stacks.Groupoids.GroupoidScheme S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP : B.Contains (pullback G.source G.target).left)
    (hfin : IsFinite (pullback.lift G.target.left G.source.left (G.target.w.trans G.source.w.symm) :
      G.arrows.left ⟶ pullback G.objects.hom G.objects.hom)) :
    Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS
      (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget (G.realization B hS hU hR hP)) := by
  let H := G.realization B hS hU hR hP
  let toS : G.objects ⟶ Over.mk (𝟙 S) := Over.homMk G.objects.hom (Category.comp_id _)
  let P_ov : Over S := pullback toS toS
  have hP_ov_pb : IsPullback ((Over.forget S).map (pullback.fst toS toS))
      ((Over.forget S).map (pullback.snd toS toS)) G.objects.hom G.objects.hom :=
    (IsPullback.of_hasPullback toS toS).map (Over.forget S)
  let hP_iso : P_ov.left ≅ pullback G.objects.hom G.objects.hom :=
    hP_ov_pb.isoIsPullback _ _ (IsPullback.of_hasPullback G.objects.hom G.objects.hom)
  have hUU : B.Contains P_ov.left :=
    (Stacks.AlgebraicGeometry.Scheme.size_congr hP_iso).trans_lt (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt G.objects.hom G.objects.hom hU hU)
  let ts_ov : G.arrows ⟶ P_ov :=
    pullback.lift G.target G.source (Over.OverMorphism.ext (by simp [toS, G.target.w, G.source.w]))
  let ts_B : Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hR ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUU :=
    Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hUU ts_ov
  have hts_eq_left : ts_ov.left ≫ hP_iso.hom =
      pullback.lift G.target.left G.source.left (G.target.w.trans G.source.w.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      have hf : hP_iso.hom ≫ pullback.fst G.objects.hom G.objects.hom =
          (Over.forget S).map (pullback.fst toS toS) :=
        hP_ov_pb.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback G.objects.hom G.objects.hom)
      rw [hf]
      change ts_ov.left ≫ (pullback.fst toS toS).left = _
      rw [← Over.comp_left, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc]
      have hs : hP_iso.hom ≫ pullback.snd G.objects.hom G.objects.hom =
          (Over.forget S).map (pullback.snd toS toS) :=
        hP_ov_pb.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback G.objects.hom G.objects.hom)
      rw [hs]
      change ts_ov.left ≫ (pullback.snd toS toS).left = _
      rw [← Over.comp_left, pullback.lift_snd, pullback.lift_snd]
  have hts_fin : IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ts_B) := by
    have hcomp : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ts_B =
        pullback.lift G.target.left G.source.left (G.target.w.trans G.source.w.symm) ≫ hP_iso.inv := by
      rw [Stacks.Groupoids.GroupoidScheme.toScheme_map_schemeSiteMap, ← hts_eq_left, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [hcomp]
    exact MorphismProperty.comp_mem _ _ _ hfin (inferInstance : IsFinite hP_iso.inv)
  let pr₁_B : Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUU ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU :=
    Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hUU hU (pullback.fst toS toS)
  let pr₂_B : Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUU ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU :=
    Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hUU hU (pullback.snd toS toS)
  have hSite_pb : IsPullback pr₁_B pr₂_B
      (Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU) (Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU) := by
    have hcomm : pr₁_B ≫ Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU =
        pr₂_B ≫ Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU := Over.mkIdTerminal.hom_ext _ _
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk pr₁_B pr₂_B hcomm) fun s => ?_)
    let F := Stacks.AlgebraicGeometry.Space.siteToOver B hS
    have hF : F.map s.fst ≫ toS = F.map s.snd ≫ toS :=
      Over.OverMorphism.ext (by
        change (F.map s.fst).left ≫ G.objects.hom = (F.map s.snd).left ≫ G.objects.hom
        exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom s.fst).trans
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom s.snd).symm)
    let q : F.obj s.pt ⟶ P_ov := pullback.lift (F.map s.fst) (F.map s.snd) hF
    have hex := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS
      (X := s.pt) (Y := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUU) q.left (Over.w q)
    let l := hex.choose
    have hl : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map l = q.left := hex.choose_spec
    refine ⟨l, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
    · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
      rw [Functor.map_comp, hl]
      exact congrArg Over.Hom.left (pullback.lift_fst _ _ _)
    · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
      rw [Functor.map_comp, hl]
      exact congrArg Over.Hom.left (pullback.lift_snd _ _ _)
    · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
      rw [hl]
      apply hP_ov_pb.hom_ext
      · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m ≫ (pullback.fst toS toS).left =
          q.left ≫ (pullback.fst toS toS).left
        have h1 := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map hm₁
        have h2 : q.left ≫ (pullback.fst toS toS).left = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s.fst :=
          congrArg Over.Hom.left (pullback.lift_fst (F.map s.fst) (F.map s.snd) hF)
        exact h1.trans h2.symm
      · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m ≫ (pullback.snd toS toS).left =
          q.left ≫ (pullback.snd toS toS).left
        have h1 := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map hm₂
        have h2 : q.left ≫ (pullback.snd toS toS).left = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s.snd :=
          congrArg Over.Hom.left (pullback.lift_snd (F.map s.fst) (F.map s.snd) hF)
        exact h1.trans h2.symm
  let UU_sp : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
    ⟨yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUU), Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _⟩
  let pr₁_sp : UU_sp ⟶ H.objects := ObjectProperty.homMk (yoneda.map pr₁_B)
  let pr₂_sp : UU_sp ⟶ H.objects := ObjectProperty.homMk (yoneda.map pr₂_B)
  have hUU_pb_sp : IsPullback pr₁_sp pr₂_sp H.objectsToBase H.objectsToBase :=
    IsPullback.of_map (ObjectProperty.ι _)
      (ObjectProperty.hom_ext _ (by
        change yoneda.map pr₁_B ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU) =
          yoneda.map pr₂_B ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMapToBase B hS hU)
        rw [← yoneda.map_comp, ← yoneda.map_comp, hSite_pb.w]))
      (hSite_pb.map yoneda)
  let eUU : UU_sp ≅ Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.objectPairs H :=
    hUU_pb_sp.isoIsPullback _ _
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS H.objectsToBase H.objectsToBase)
  have hts_eq : (ObjectProperty.homMk (yoneda.map ts_B) : H.arrows ⟶ UU_sp) ≫ eUU.hom =
      Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget H := by
    refine (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS H.objectsToBase H.objectsToBase).hom_ext
      ?_ ?_
    · rw [Category.assoc]
      dsimp only [eUU]
      rw [IsPullback.isoIsPullback_hom_fst]
      apply ObjectProperty.hom_ext
      change yoneda.map ts_B ≫ yoneda.map pr₁_B =
        (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget H).hom ≫
          (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.objectPairsTarget H).hom
      rw [← yoneda.map_comp, Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget_target_projection]
      have hts1 : ts_B ≫ pr₁_B = Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.target :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
          rw [Functor.map_comp]
          exact congrArg Over.Hom.left (pullback.lift_fst _ _ _))
      rw [hts1]
      exact (Stacks.Groupoids.GroupoidScheme.realization_target G B hS hU hR hP).symm
    · rw [Category.assoc]
      dsimp only [eUU]
      rw [IsPullback.isoIsPullback_hom_snd]
      apply ObjectProperty.hom_ext
      change yoneda.map ts_B ≫ yoneda.map pr₂_B =
        (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget H).hom ≫
          (Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.objectPairsSource H).hom
      rw [← yoneda.map_comp, Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces.sourceTarget_source_projection]
      have hts2 : ts_B ≫ pr₂_B = Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
          rw [Functor.map_comp]
          exact congrArg Over.Hom.left (pullback.lift_snd _ _ _))
      rw [hts2]
      exact (Stacks.Groupoids.GroupoidScheme.realization_source G B hS hU hR hP).symm
  rw [← hts_eq]
  have hRI : (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS).RespectsIso := by
    let _ : (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS).IsLocalAtTarget
        (Stacks.AlgebraicGeometry.Space.Topology.fpqc.precoverage.{u, u} B S hS) := inferInstance
    exact inferInstance
  exact (@MorphismProperty.cancel_right_of_respectsIso _ _ (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS)
    hRI _ _ _ (ObjectProperty.homMk (yoneda.map ts_B) : H.arrows ⟶ UU_sp) eUU.hom _).2
    (isFinite_yoneda_map_of_isFinite B S hS ts_B hts_fin)

/-- For the small quotient stack `𝒳` of a realized étale groupoid scheme with finite `(t, s)`:
1. its inertia projection `I_𝒳 ⟶ 𝒳` is finite (`AlgebraicStacks.IsFinite`),
2. its structure morphism `𝒳 ⟶ S` is separated (`AlgebraicStacks.IsSeparated`). -/
private lemma smallQuotientStack_isFinite_inertia_and_isSeparated
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (G : Stacks.Groupoids.GroupoidScheme S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP : B.Contains (pullback G.source G.target).left)
    [Etale G.source.left] [Etale G.target.left]
    (hfin : IsFinite (pullback.lift G.target.left G.source.left (G.target.w.trans G.source.w.symm) :
      G.arrows.left ⟶ pullback G.objects.hom G.objects.hom)) :
    let H := G.realization B hS hU hR hP
    let hH := Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
      B hS hU hR hP
    let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
    AlgebraicStacks.IsFinite B S hS (inertiaProjectionAlgebraicStacks B S hS 𝒳) ∧
      AlgebraicStacks.IsSeparated B S hS (structureMorphism B S hS 𝒳) := by
  intro H hH 𝒳
  have hstFin := realization_sourceTarget_isFinite B hS G hU hR hP hfin
  have hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (quotientStack H).p 𝒳.val.val.p) :=
    ⟨smallQuotientStackEquivalenceOver H⟩
  have hΔFin : HasRelativeProperty.{u, u, u + 1, u} B S hS (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS)
      (diagonal.{u, u, u + 1} B S hS 𝒳.val)
      (isRepresentableByAlgebraicSpaces_diagonal_algebraicStack.{u, u} B S hS 𝒳) :=
    (hasRelativeProperty_diagonal_iff_sourceTarget H 𝒳
      (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS) hequiv).2 hstFin
  constructor
  · -- Finite inertia by base-changing `Δ_𝒳` along `Δ_𝒳` (same as `isQuasiCompact_inertiaProjection`).
    refine ⟨isRepresentableByAlgebraicSpaces_inertiaProjection_of_isAlgebraicStack.{u, u, u + 1, u}
      B S hS 𝒳.val 𝒳.property, ?_⟩
    have hG : 𝒳.val.val.p ⋙ 𝟭 (Stacks.AlgebraicGeometry.BigFppfOver B S hS) = 𝒳.val.val.p := Functor.comp_id _
    set P := Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
      (diagonal.{u, u, u + 1} B S hS 𝒳.val) (diagonal.{u, u, u + 1} B S hS 𝒳.val)
    have h1 := relativeProperty_baseChange.{u, u, u + 1} B S hS
      (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS)
      𝒳.val (Stacks.CategoryTheory.CatFiberedInGroupoids.product 𝒳.val 𝒳.val) 𝒳.val
      (diagonal.{u, u, u + 1} B S hS 𝒳.val) (diagonal.{u, u, u + 1} B S hS 𝒳.val) P
      (Stacks.CategoryTheory.CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{u, u, u + 1, u + 1} _ _) hΔFin
    let aFun : (inertia B S hS 𝒳.val).val ⥤ᵇ P.pt.val :=
      ⟨Stacks.CategoryTheory.TwoFibreProductOver.ofRelativeInertia hG,
        Stacks.CategoryTheory.TwoFibreProductOver.ofRelativeInertia_comp_structureFunctor hG⟩
    have heqA : Functor.IsEquivalence aFun.toFunctor :=
      (CategoryTheory.Equivalence.mk (Stacks.CategoryTheory.TwoFibreProductOver.ofRelativeInertia hG)
        (Stacks.CategoryTheory.TwoFibreProductOver.toRelativeInertia hG)
        (eqToIso (Stacks.CategoryTheory.TwoFibreProductOver.ofRelativeInertia_comp_toRelativeInertia hG).symm)
        (Stacks.CategoryTheory.TwoFibreProductOver.unitIso hG).symm).isEquivalence_functor
    have : Functor.IsEquivalence (BasedFunctor.id 𝒳.val.val).toFunctor :=
      inferInstanceAs (Functor.IsEquivalence (𝟭 𝒳.val.val.obj))
    exact relativeProperty_of_equivalences B S hS (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS)
      (inertiaProjectionAlgebraicStacks.{u, u} B S hS 𝒳).hom.hom P.fst.hom aFun
      (BasedFunctor.id 𝒳.val.val) (Iso.refl _) h1
  · -- Separated over `S`: relative diagonal of `structureMorphism` is finite, hence proper.
    have hRelFin := (relativeProperty_diagonal_iff_relativeDiagonal_structureMorphism.{u, u}
      B S hS 𝒳 (Stacks.AlgebraicGeometry.Space.finiteMorphismProperty B S hS)).1 hΔFin
    intro W y hy F hF he
    exact (Stacks.AlgebraicGeometry.Space.isProper_and_isLocallyQuasiFinite_of_isFinite B S hS
      (ObjectProperty.FullSubcategory.property _) (ObjectProperty.FullSubcategory.property _) _
      (hRelFin W y hy F hF he)).1

/-- Build the smooth (in fact étale), surjective scheme chart `U_B ⟶ 𝒳` of the realized small
quotient stack `𝒳`. -/
private lemma exists_realizationChart (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}}
    (hS : B.Contains S) (G : Stacks.Groupoids.GroupoidScheme S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP : B.Contains (pullback G.source G.target).left)
    [Etale G.source.left] [Etale G.target.left] :
    let H := G.realization B hS hU hR hP
    let hH := Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
      B hS hU hR hP
    let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
    let U_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU
    ∃ (a₀ : schemeStack.{u, u} B S hS U_B ⟶ 𝒳)
      (hrep : IsRepresentableByAlgebraicSpaces B S hS a₀.hom.hom),
      AlgebraicStacks.IsSmooth B S hS a₀ ∧
      IsSurjective B S hS a₀ ∧
      HasRelativeProperty.{u, u, u + 1, u} B S hS (Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS) a₀.hom hrep := by
  intro H hH 𝒳 U_B
  let e : Stacks.StacksRepresentableCFG.EquivalenceOver (quotientStack H).p 𝒳.val.val.p :=
    smallQuotientStackEquivalenceOver H
  let p := quotientStackModelProjection.{u, u} B S hS _ H 𝒳 e
  let eU := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U_B
  let k : schemeStack.{u, u} B S hS U_B ⟶
      algebraicSpaceStack.{u, u} B S hS H.objects.obj H.objects.property :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
      (⟨eU.hom.functor, eU.hom.w⟩ : (schemeStack.{u, u} B S hS U_B).val.val ⥤ᵇ
        (algebraicSpaceStack.{u, u} B S hS H.objects.obj H.objects.property).val.val))
  have hk : Functor.IsEquivalence (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k.hom) :=
    eU.isEquivalence_hom_functor
  have hid : Functor.IsEquivalence (BasedFunctor.id 𝒳.val.val).toFunctor :=
    inferInstanceAs (Functor.IsEquivalence (𝟭 𝒳.val.val.obj))
  have hrep_p : IsRepresentableByAlgebraicSpaces B S hS p.hom.hom :=
    isRepresentableByAlgebraicSpaces_quotientStackModelProjection H 𝒳 e
  have hrep_a : IsRepresentableByAlgebraicSpaces B S hS (k ≫ p).hom.hom :=
    (isRepresentableByAlgebraicSpaces_iff_of_equivalences B S hS (k ≫ p).hom.hom p.hom.hom
      k.hom.hom (BasedFunctor.id 𝒳.val.val) (Iso.refl _)).1 hrep_p
  obtain ⟨-, hpsurj, -, -⟩ := quotientModelAtlasFppf H 𝒳 e
    (Stacks.Groupoids.GroupoidScheme.isFlat_realization_source B hS hU hR hP)
    (Stacks.Groupoids.GroupoidScheme.isFlat_realization_target B hS hU hR hP)
    (Stacks.Groupoids.GroupoidScheme.isLocallyOfFinitePresentation_realization_source B hS hU hR hP)
    (Stacks.Groupoids.GroupoidScheme.isLocallyOfFinitePresentation_realization_target B hS hU hR hP)
  have hsurj_a : IsSurjective B S hS (k ≫ p) :=
    isSurjective_comp_of_isEquivalence B S hS k p hk hpsurj
  have hsEt : Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS H.source :=
    (Stacks.AlgebraicGeometry.Space.isEtale_yoneda_map_iff B S hS (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source)).2
      (inferInstanceAs (Etale G.source.left))
  have hsSm : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS H.source :=
    Stacks.AlgebraicGeometry.Space.isSmooth_of_isEtale B S hS H.objects.property hsEt
  have hpEt := hasRelativeProperty_quotientStackModelProjection H 𝒳 e
    (Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS) hsEt
  have hpSm := hasRelativeProperty_quotientStackModelProjection H 𝒳 e
    (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS) hsSm
  have haEt : HasRelativeProperty.{u, u, u + 1, u} B S hS (Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS)
      (k ≫ p).hom hrep_a :=
    relativeProperty_of_equivalences B S hS (Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS)
      (k ≫ p).hom.hom p.hom.hom k.hom.hom (BasedFunctor.id 𝒳.val.val) (Iso.refl _) hpEt
  have haSmRel : HasRelativeProperty.{u, u, u + 1, u} B S hS (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS)
      (k ≫ p).hom hrep_a :=
    relativeProperty_of_equivalences B S hS (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS)
      (k ≫ p).hom.hom p.hom.hom k.hom.hom (BasedFunctor.id 𝒳.val.val) (Iso.refl _) hpSm
  have haSm : AlgebraicStacks.IsSmooth B S hS (k ≫ p) :=
    hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, u, u} B S hS
      (fun _ _ m => Stacks.AlgebraicGeometry.Space.IsSmooth B S hS m) 𝒳.property (k ≫ p).hom hrep_a haSmRel
  exact ⟨k ≫ p, hrep_a, haSm, hsurj_a, haEt⟩

/-- Size bound for any scheme covered by pairwise disjoint open immersions. -/
private lemma schemeSize_le_of_disjoint_openCover {K : Type u} {Y : K → Scheme.{u}}
    {Z : Scheme.{u}} (c : ∀ k, Y k ⟶ Z)
    (hoi : ∀ k, IsOpenImmersion (c k))
    (hdisj : ∀ k k', k ≠ k' → ∀ (y : Y k) (y' : Y k'), c k y ≠ c k' y')
    (hcov : ∀ z : Z, ∃ k, z ∈ Set.range (c k))
    {μ : Cardinal.{u}} (hℵ : ℵ₀ ≤ μ) (hK : #K ≤ μ) (hsize : ∀ k, (Stacks.AlgebraicGeometry.Scheme.size (Y k)) ≤ μ) :
    (Stacks.AlgebraicGeometry.Scheme.size Z) ≤ μ := by
  let f : (∐ Y) ⟶ Z := Limits.Sigma.desc c
  have hcovS : ∀ x : (∐ Y : Scheme.{u}), ∃ (k : K) (y : Y k), Sigma.ι Y k y = x := by
    intro x
    obtain ⟨k, y, hy⟩ := (sigmaOpenCover Y).exists_eq x
    exact ⟨k, y, (congrArg (fun φ : Y k ⟶ ∐ Y => φ y) (sigmaOpenCover_f Y k)).symm.trans hy⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ h
      obtain ⟨k₁, y₁, rfl⟩ := hcovS x₁
      obtain ⟨k₂, y₂, rfl⟩ := hcovS x₂
      have hc : c k₁ y₁ = c k₂ y₂ := by
        simpa [f, ← Scheme.Hom.comp_apply] using h
      have hk : k₁ = k₂ := by
        by_contra hne
        exact hdisj k₁ k₂ hne y₁ y₂ hc
      subst hk
      have hy : y₁ = y₂ := (hoi k₁).base_open.injective hc
      subst hy; rfl
    · intro z
      obtain ⟨k, y, hy⟩ := hcov z
      refine ⟨Sigma.ι Y k y, ?_⟩
      simpa [f, ← Scheme.Hom.comp_apply] using hy
  have hopen : IsOpenMap f := by
    intro U hU
    have hEq : f '' U = ⋃ k : K, c k '' (Sigma.ι Y k ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x, hxU, rfl⟩
        obtain ⟨k, y, rfl⟩ := hcovS x
        refine Set.mem_iUnion.2 ⟨k, y, hxU, ?_⟩
        simp [f, ← Scheme.Hom.comp_apply]
      · rintro ⟨_, ⟨k, rfl⟩, y, hyU, rfl⟩
        refine ⟨Sigma.ι Y k y, hyU, ?_⟩
        simp [f, ← Scheme.Hom.comp_apply]
    rw [hEq]
    refine isOpen_iUnion fun k => (hoi k).base_open.isOpenMap _
      (hU.preimage (Sigma.ι Y k).continuous)
  have hstalk : ∀ x : (∐ Y : Scheme.{u}), IsIso (f.stalkMap x) := by
    intro x
    obtain ⟨k, y, rfl⟩ := hcovS x
    have : IsIso ((Sigma.ι Y k).stalkMap y) := inferInstance
    have hck : IsIso ((c k).stalkMap y) := inferInstance
    have hcomp_iso : IsIso (f.stalkMap (Sigma.ι Y k y) ≫ (Sigma.ι Y k).stalkMap y) := by
      rw [← Scheme.Hom.stalkMap_comp]
      change IsIso ((Sigma.ι Y k ≫ f).stalkMap y)
      rw [Sigma.ι_comp_desc]
      exact hck
    exact IsIso.of_isIso_comp_right (f.stalkMap (Sigma.ι Y k y)) ((Sigma.ι Y k).stalkMap y)
  have hf_open : AlgebraicGeometry.IsOpenImmersion f :=
    AlgebraicGeometry.IsOpenImmersion.of_isIso_stalkMap f
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous hbij.1 hopen)
  have : IsIso f := (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_epi_base f).2
    ⟨hf_open, (TopCat.epi_iff_surjective f.base).2 hbij.2⟩
  exact (Stacks.AlgebraicGeometry.Scheme.size_congr (asIso f).symm).trans_le (Stacks.AlgebraicGeometry.schemeSize_coproduct_le Y μ hℵ hK hsize)

/-- Elementary fppf-sheaf coequalizer universal property on `Scheme.{u}`: if `q : U ⟶ M` is
representable by étale surjective morphisms with kernel pair `(t, s) : R ⇉ U`, then for any
fppf sheaf `F : Scheme.{u}ᵒᵖ ⥤ Type u` and any `ψ : U ⟶ F` with `t ≫ ψ = s ≫ ψ`, there is a
unique `h : M ⟶ F` with `q ≫ h = ψ`. -/
public theorem existsUnique_desc_of_etaleSurj_kernelPair_scheme
    {U R : Scheme.{u}} {s t : R ⟶ U} {M : Scheme.{u}ᵒᵖ ⥤ Type u} {q : yoneda.obj U ⟶ M}
    (hqEt : MorphismProperty.presheaf @Etale.{u} q)
    (hqSurj : MorphismProperty.presheaf @Surjective.{u} q)
    (hqPb : IsPullback (yoneda.map t) (yoneda.map s) q q)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology.{u} F)
    (ψ : yoneda.obj U ⟶ F) (hψ : yoneda.map t ≫ ψ = yoneda.map s ≫ ψ) :
    ∃! h : M ⟶ F, q ≫ h = ψ := by
  have hFtype : Presieve.IsSheaf Scheme.fppfTopology.{u} F :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology.{u} F).1 hF
  -- Uniqueness on any scheme `T` from fppf covering `W ⟶ T`.
  have huniq_app : ∀ (h₁ h₂ : M ⟶ F), q ≫ h₁ = q ≫ h₂ → h₁ = h₂ := by
    intro h₁ h₂ hqeq
    ext T m
    let gm : yoneda.obj T.unop ⟶ M := yonedaEquiv.symm m
    obtain ⟨W, w, u, hpbW⟩ := hqEt.1 gm
    have hEt_w : Etale w := hqEt.2 gm u w hpbW
    have hSurj_w : Surjective w := hqSurj.2 gm u w hpbW
    have hCov : Sieve.generate (Presieve.singleton w) ∈ Scheme.fppfTopology.{u} T.unop :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage w)
    refine (hFtype _ hCov).isSeparatedFor.ext fun Z g hg => ?_
    obtain ⟨_, l, _, ⟨⟩, rfl⟩ := hg
    have h1 : F.map (l ≫ w).op (h₁.app T m) =
        (yoneda.map l ≫ u ≫ q ≫ h₁).app (op Z) (𝟙 Z) := by
      have hgm : (yoneda.map (l ≫ w) ≫ gm ≫ h₁).app (op Z) (𝟙 Z) =
          F.map (l ≫ w).op (h₁.app T m) := by
        simp [gm, yonedaEquiv]
      rw [← hgm]
      have hw : yoneda.map l ≫ u ≫ q = yoneda.map (l ≫ w) ≫ gm := by
        rw [Functor.map_comp, Category.assoc, hpbW.w]
      exact congrArg (fun φ => (φ ≫ h₁).app (op Z) (𝟙 Z)) hw.symm
    have h2 : F.map (l ≫ w).op (h₂.app T m) =
        (yoneda.map l ≫ u ≫ q ≫ h₂).app (op Z) (𝟙 Z) := by
      have hgm : (yoneda.map (l ≫ w) ≫ gm ≫ h₂).app (op Z) (𝟙 Z) =
          F.map (l ≫ w).op (h₂.app T m) := by
        simp [gm, yonedaEquiv]
      rw [← hgm]
      have hw : yoneda.map l ≫ u ≫ q = yoneda.map (l ≫ w) ≫ gm := by
        rw [Functor.map_comp, Category.assoc, hpbW.w]
      exact congrArg (fun φ => (φ ≫ h₂).app (op Z) (𝟙 Z)) hw.symm
    exact h1.trans ((congrArg (fun φ => (yoneda.map l ≫ u ≫ φ).app (op Z) (𝟙 Z)) hqeq).trans
      h2.symm)
  -- Pointwise gluing for each `T : Scheme.{u}` and `m : M.obj (op T)`.
  have hpoint : ∀ (T : Scheme.{u}) (m : M.obj (op T)),
      ∃! y : F.obj (op T),
        ∀ (Z : Scheme.{u}) (g : Z ⟶ T) (u : Z ⟶ U),
          q.app (op Z) u = M.map g.op m → F.map g.op y = ψ.app (op Z) u := by
    intro T m
    let gm : yoneda.obj T ⟶ M := yonedaEquiv.symm m
    obtain ⟨W, w, u, hpbW⟩ := hqEt.1 gm
    have hEt_w : Etale w := hqEt.2 gm u w hpbW
    have hSurj_w : Surjective w := hqSurj.2 gm u w hpbW
    have hCov : Sieve.generate (Presieve.singleton w) ∈ Scheme.fppfTopology.{u} T :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage w)
    have hfac : ∀ {Z : Scheme.{u}} {g : Z ⟶ T},
        (Sieve.generate (Presieve.singleton w)).arrows g → ∃ l : Z ⟶ W, l ≫ w = g := by
      rintro Z g ⟨_, l, _, ⟨⟩, hlw⟩
      exact ⟨l, hlw⟩
    -- Independence of lift `(Z, g, u)` for any `g : Z ⟶ T`.
    have hindep : ∀ {Z : Scheme.{u}} {g : Z ⟶ T} {u₁ u₂ : Z ⟶ U},
        q.app (op Z) u₁ = M.map g.op m → q.app (op Z) u₂ = M.map g.op m →
        ψ.app (op Z) u₁ = ψ.app (op Z) u₂ := by
      intro Z g u₁ u₂ hu₁ hu₂
      have hqeq : yoneda.map u₁ ≫ q = yoneda.map u₂ ≫ q := by
        apply yonedaEquiv.injective
        simpa [yonedaEquiv] using hu₁.trans hu₂.symm
      let r : Z ⟶ R := yoneda.preimage (hqPb.lift (yoneda.map u₁) (yoneda.map u₂) hqeq)
      have hrt : r ≫ t = u₁ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hqPb.lift_fst])
      have hrs : r ≫ s = u₂ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hqPb.lift_snd])
      calc
        ψ.app (op Z) u₁ = (yoneda.map r ≫ yoneda.map t ≫ ψ).app (op Z) (𝟙 Z) := by
          rw [← Functor.map_comp_assoc, hrt]
          simp
        _ = (yoneda.map r ≫ yoneda.map s ≫ ψ).app (op Z) (𝟙 Z) := by rw [hψ]
        _ = ψ.app (op Z) u₂ := by
          rw [← Functor.map_comp_assoc, hrs]
          simp
    let fam : Presieve.FamilyOfElements F (Sieve.generate (Presieve.singleton w)).arrows :=
      fun Z g hg => ψ.app (op Z) (yonedaEquiv (yoneda.map (hfac hg).choose ≫ u))
    have hfam_eq : ∀ {Z : Scheme.{u}} {g : Z ⟶ T}
        (hg : (Sieve.generate (Presieve.singleton w)).arrows g)
        (u' : Z ⟶ U), q.app (op Z) u' = M.map g.op m → fam g hg = ψ.app (op Z) u' := by
      intro Z g hg u' hu'
      let l : Z ⟶ W := (hfac hg).choose
      have hl : l ≫ w = g := (hfac hg).choose_spec
      have hlu : q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l ≫ u ≫ q) =
            q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) := by
          simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl]
          simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      exact hindep hlu hu'
    have hcompat : fam.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Z₁ Z₂ g k hg
      let l₁ : Z₁ ⟶ W := (hfac hg).choose
      have hl₁ : l₁ ≫ w = g := (hfac hg).choose_spec
      have hlu₁ : q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l₁ ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l₁ ≫ u ≫ q) =
            q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u)) := by simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l₁ ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl₁]
          simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      have hlu₂ : q.app (op Z₂) (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) = M.map (k ≫ g).op m := by
        have hnat := congrArg (fun φ => φ (yonedaEquiv (yoneda.map l₁ ≫ u))) (q.naturality k.op)
        have : q.app (op Z₂) (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) =
            M.map k.op (q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u))) := by
          simpa using hnat
        rw [this, hlu₁]
        simp
      rw [hfam_eq ((Sieve.generate (Presieve.singleton w)).downward_closed hg k)
        (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) hlu₂]
      have hnat := congrArg (fun φ => φ (yonedaEquiv (yoneda.map l₁ ≫ u))) (ψ.naturality k.op)
      simpa [fam, l₁] using hnat
    obtain ⟨y, hy, hyuniq⟩ := hFtype _ hCov fam hcompat
    refine ⟨y, fun Z g u' hu' => ?_, fun y' hy' => hyuniq y' fun Z g hg => ?_⟩
    · -- Verify `F.map g.op y = ψ.app (op Z) u'` by pulling back the cover `w` along `g`.
      let P := pullback g w
      let p₁ : P ⟶ Z := pullback.fst g w
      let p₂ : P ⟶ W := pullback.snd g w
      have hEt_p₁ : Etale p₁ := inferInstance
      have hSurj_p₁ : Surjective p₁ := inferInstance
      have hCovZ : Sieve.generate (Presieve.singleton p₁) ∈ Scheme.fppfTopology.{u} Z :=
        Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage p₁)
      refine (hFtype _ hCovZ).isSeparatedFor.ext fun V k hk => ?_
      obtain ⟨_, l, _, ⟨⟩, rfl⟩ := hk
      have hmem : (Sieve.generate (Presieve.singleton w)).arrows ((l ≫ p₁) ≫ g) := by
        refine ⟨W, l ≫ p₂, w, Presieve.singleton.mk, ?_⟩
        rw [Category.assoc]
        dsimp only [p₁, p₂]
        rw [pullback.condition.symm, ← Category.assoc]
      have h1 : F.map (l ≫ p₁).op (F.map g.op y) = F.map ((l ≫ p₁) ≫ g).op y := by simp
      rw [h1, hy _ hmem]
      have hlu : q.app (op V) ((l ≫ p₁) ≫ u') = M.map ((l ≫ p₁) ≫ g).op m := by
        have hnat := congrArg (fun φ => φ u') (q.naturality (l ≫ p₁).op)
        have : q.app (op V) ((l ≫ p₁) ≫ u') = M.map (l ≫ p₁).op (q.app (op Z) u') := by
          simpa using hnat
        rw [this, hu']; simp
      rw [hfam_eq hmem ((l ≫ p₁) ≫ u') hlu]
      have hnat := congrArg (fun φ => φ u') (ψ.naturality (l ≫ p₁).op)
      simpa using hnat
    · let l : Z ⟶ W := (hfac hg).choose
      have hl : l ≫ w = g := (hfac hg).choose_spec
      have hlu : q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l ≫ u ≫ q) =
            q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) := by simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl]
          simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      exact hy' Z g (yonedaEquiv (yoneda.map l ≫ u)) hlu
  let h : M ⟶ F :=
    { app := fun T => TypeCat.ofHom fun m => (hpoint T.unop m).choose
      naturality := fun {T₁ T₂} f => by
        ext m
        change (hpoint T₂.unop (M.map f m)).choose = F.map f ((hpoint T₁.unop m).choose)
        exact ((hpoint T₂.unop (M.map f m)).choose_spec.2 _ fun Z g u hu => by
          have h1 : F.map g.op (F.map f ((hpoint T₁.unop m).choose)) =
              F.map (g ≫ f.unop).op ((hpoint T₁.unop m).choose) := by simp
          rw [h1]
          exact (hpoint T₁.unop m).choose_spec.1 Z (g ≫ f.unop) u (by simpa using hu)).symm }
  have hqh : q ≫ h = ψ := by
    ext T u
    change (hpoint T.unop (q.app T u)).choose = ψ.app T u
    have h1 := (hpoint T.unop (q.app T u)).choose_spec.1 T.unop (𝟙 T.unop) u (by simp)
    simpa using h1
  exact ⟨h, hqh, fun h' hh' => huniq_app h' h (hh'.trans hqh.symm)⟩

/-- Construct a small Keel–Mori cover of the realized quotient stack `𝒳` over `B` using the fixed
chart `U_B`, giving site-independent cardinal bounds on `U hC` and `R hC` plus separatedness over
`S`, local finite type over `S`, categorical-quotient initiality, and universal homeomorphism. -/
public theorem exists_smallKeelMoriCover_of_realization
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (G : Stacks.Groupoids.GroupoidScheme S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP : B.Contains (pullback G.source G.target).left)
    [Etale G.source.left] [Etale G.target.left]
    (hfin : IsFinite (pullback.lift G.target.left G.source.left (G.target.w.trans G.source.w.symm) :
      G.arrows.left ⟶ pullback G.objects.hom G.objects.hom)) :
    let H := G.realization B hS hU hR hP
    let hH := Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
      B hS hU hR hP
    let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
    ∃ (C : KeelMoriCover B S hS 𝒳) (hC : C.IsSmall),
      (Stacks.AlgebraicGeometry.Scheme.size ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (KeelMoriCover.U hC))) ≤
        (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (Stacks.AlgebraicGeometry.Scheme.size G.objects.left) ∧
      (Stacks.AlgebraicGeometry.Scheme.size ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (KeelMoriCover.R hC))) ≤
        (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
          (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (Stacks.AlgebraicGeometry.Scheme.size G.objects.left) ∧
      Stacks.AlgebraicGeometry.Space.IsSeparatedOver B S hS (KeelMoriCover.Mq hC) ∧
      (IsLocallyNoetherian S → LocallyOfFiniteType G.objects.hom →
        LocallyOfFiniteType (B.inclusion.map (KeelMoriCover.U hC).hom)) ∧
      UniversalHomeomorphism B S hS (KeelMoriCover.moduliMap hC) ∧
      IsUniformCategoricalModuliSpace B S hS (KeelMoriCover.Msp' hC)
        (KeelMoriCover.moduliMap hC).hom := by
  classical
  intro H hH 𝒳
  obtain ⟨hI, hSep⟩ := smallQuotientStack_isFinite_inertia_and_isSeparated B hS G hU hR hP hfin
  obtain ⟨a₀, hrep_a, haSm, haSurj, -⟩ := exists_realizationChart B hS G hU hR hP
  obtain ⟨ι, 𝒳ᵢ, g, hcov, hwna, hstab, hrep⟩ := exists_isWellNighAffine_etale_cover B S hS 𝒳 hI
  let U₀ : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU
  let := pointTopology B S hS (schemeFibredCategory B S hS U₀)
  let T₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U₀
  choose idx pt hpt using fun v : T₀ =>
    hcov (AlgebraicStacks.pointsMap B S hS a₀ ((pointsHomeomorphScheme B S hS U₀).symm v))
  let C : KeelMoriCover B S hS 𝒳 :=
    { ι := T₀
      obj := fun v => 𝒳ᵢ (idx v)
      map := fun v => g (idx v)
      wellNighAffine := fun v => hwna (idx v)
      chart := fun v => (nonempty_wellNighAffineChart B S hS _ (hwna (idx v))).some
      cover := fun x => by
        obtain ⟨w, hw⟩ := haSurj x
        refine ⟨pointsHomeomorphScheme B S hS U₀ w, pt _, ?_⟩
        exact (hpt _).trans (by rw [Homeomorph.symm_apply_apply, hw])
      inducesIso := fun v q =>
        inducesIsomorphismAt_of_inertiaPullbackComparison_isEquivalenceOver B S hS _
          (hstab (idx v)).1 q
      rep := fun v => (hrep (idx v)).1
      separated := fun v => (hrep (idx v)).2.1
      etale := fun v => (hrep (idx v)).2.2 }
  let μ : Cardinal.{u} := (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (Stacks.AlgebraicGeometry.Scheme.size G.objects.left)
  have hT₀_eq : T₀ = G.objects.left := rfl
  have hℵμ : ℵ₀ ≤ μ :=
    (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size G.objects.left).trans ((cantor _).le.trans (cantor _).le)
  have hμ_lt : μ < B.cutoff := B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit hU)
  have hmk_ι : #C.ι ≤ μ :=
    (Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size G.objects.left).trans (power_le_power_left two_ne_zero (cantor _).le)
  have hsize_chart : ∀ v : C.ι, (Stacks.AlgebraicGeometry.Scheme.size ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (C.chart v).U)) ≤ μ := by
    intro v
    let K := C.chart v
    have := K.isAffine_U
    exact size_le_of_isLocallyOfFiniteType_of_smooth_surjective B S hS 𝒳 a₀ haSm haSurj
      (K.chart ≫ g (idx v))
      (isLocallyOfFiniteType_chart_comp_of_isEtale B S hS K (g (idx v))
        (hrep (idx v)).1 (hrep (idx v)).2.2)
  have hC : C.IsSmall := ⟨μ, hℵμ, hμ_lt, hmk_ι, hsize_chart⟩
  have hsize_U : (Stacks.AlgebraicGeometry.Scheme.size ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (KeelMoriCover.U hC))) ≤ μ := by
    refine schemeSize_le_of_disjoint_openCover
      (fun v => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (KeelMoriCover.ιU hC v))
      (fun v => KeelMoriCover.isOpenImmersion_ιU hC v)
      (fun v v' hv => KeelMoriCover.disjoint_ιU hC hv)
      (KeelMoriCover.cover_ιU hC) hℵμ hmk_ι
      (fun v => (C.size_M_le v).trans (hsize_chart v))
  let μ₂ : Cardinal.{u} := (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ μ
  have hℵμ₂ : ℵ₀ ≤ μ₂ := hℵμ.trans ((cantor _).le.trans (cantor _).le)
  have hmk_ι2 : #(C.ι × C.ι) ≤ μ₂ := by
    rw [mk_prod, lift_id]
    exact (mul_le_mul' hmk_ι hmk_ι).trans
      ((mul_eq_self hℵμ).le.trans ((cantor _).le.trans (cantor _).le))
  have hsize_R : (Stacks.AlgebraicGeometry.Scheme.size ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj (KeelMoriCover.R hC))) ≤ μ₂ := by
    refine schemeSize_le_of_disjoint_openCover
      (fun p : C.ι × C.ι => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (KeelMoriCover.ιR hC p))
      (fun p => KeelMoriCover.isOpenImmersion_ιR hC p)
      (fun p p' hp => KeelMoriCover.disjoint_ιR hC hp)
      (KeelMoriCover.cover_ιR hC) hℵμ₂ hmk_ι2
      (fun p => C.size_N_le hℵμ ((C.size_M_le p.1).trans (hsize_chart p.1))
        ((C.size_M_le p.2).trans (hsize_chart p.2)))
  let M_B := KeelMoriCover.Msp' hC
  let f_B := KeelMoriCover.moduliMap hC
  have hu_B : IsUniformCategoricalModuliSpace B S hS M_B f_B.hom :=
    KeelMoriCover.isUniformCategoricalModuliSpace_moduliMap hC
  have hUH_B : UniversalHomeomorphism B S hS f_B :=
    KeelMoriCover.universalHomeomorphism_moduliMap hC
  have hUH_can : AlgebraicStacks.UniversalHomeomorphism B S hS f_B :=
    fun 𝒵 k => hUH_B 𝒵 k (twoFibreProductSquareAlgebraicStacks B S hS k f_B)
      (isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS k f_B)
  -- Separated over `S` (no separatedness needed on `S`!).
  have hSep_M : Stacks.AlgebraicGeometry.Space.IsSeparatedOver B S hS (KeelMoriCover.Mq hC) := by
    have hUC := universallyClosed_of_universalHomeomorphism B S hS f_B hUH_can
    have hSurj := isSurjective_of_universalHomeomorphism B S hS f_B hUH_can
    have hΔ𝒳 : AlgebraicStacks.UniversallyClosed B S hS
        (relativeDiagonalAlgebraicStacks B S hS (f_B ≫ structureMorphism B S hS
          (algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property))) := by
      rw [comp_structureMorphism]
      exact AlgebraicStacks.universallyClosed_relativeDiagonalAlgebraicStacks_of_isSeparated
        B S hS (structureMorphism B S hS 𝒳) hSep
    have hΔM := AlgebraicStacks.universallyClosed_relativeDiagonal_of_comp B S hS
      f_B (structureMorphism B S hS (algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property))
      hUC hSurj hΔ𝒳
    exact isSeparatedOver_of_universallyClosed_relativeDiagonal.{u, u} B S hS M_B.property hΔM
  -- Locally of finite type over `S` when `S` is locally Noetherian and `U` is LFT over `S` (0DUX).
  have hLFT_U : IsLocallyNoetherian S → LocallyOfFiniteType G.objects.hom →
      LocallyOfFiniteType (B.inclusion.map (KeelMoriCover.U hC).hom) := by
    intro hLN hU_lft
    let S_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
    let Y_S : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := ⟨yoneda.obj S_obj, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS S_obj⟩
    have hLN_Sobj : IsLocallyNoetherian ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj S_obj) := hLN
    have hY_S : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y_S.obj (fun T => IsLocallyNoetherian T) :=
      Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_yoneda_isLocallyNoetherian B S hS S_obj
    let eS := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver S_obj
    let kS : schemeStack.{u, u} B S hS S_obj ⟶
        algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property :=
      Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
        (⟨eS.hom.functor, eS.hom.w⟩ : (schemeStack.{u, u} B S hS S_obj).val.val ⥤ᵇ
          (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).val.val))
    let p_S : 𝒳 ⟶ algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property :=
      structureMorphism B S hS 𝒳 ≫ kS
    have hstr_lft : AlgebraicStacks.IsLocallyOfFiniteType B S hS (structureMorphism B S hS 𝒳) := by
      have hfg : AlgebraicStacks.IsLocallyOfFiniteType B S hS
          (a₀ ≫ structureMorphism B S hS 𝒳) := by
        rw [comp_structureMorphism]
        exact isLocallyOfFiniteType_structureMorphism_schemeStack B S hS U₀ hU_lft
      exact AlgebraicStacks.isLocallyOfFiniteType_of_comp_of_fppf B S hS a₀ _ hfg hrep_a
        haSurj
        (AlgebraicStacks.isFlat_of_isSmooth B S hS a₀ haSm)
        (AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth B S hS a₀ haSm)
    have hkS_eq : Functor.IsEquivalence (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor kS.hom) :=
      eS.isEquivalence_hom_functor
    have hkS_rep : IsRepresentableByAlgebraicSpaces B S hS kS.hom.hom :=
      isRepresentableByAlgebraicSpaces_of_isAlgebraicStack B S hS
        (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).property
        (isRepresentableByAlgebraicSpace_schemeFibredCategory B S hS S_obj) kS.hom
    have hkS_lft : AlgebraicStacks.IsLocallyOfFiniteType B S hS kS := by
      refine (hasPropertyOnEverySmoothDiagram_iff_some.{u, u} B S hS _
        (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType B S hS)
        (schemeStack.{u, u} B S hS S_obj).property
        (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).property kS.hom).2 <|
        (hasPropertyOnSomeSmoothDiagram_iff_relative.{u, u, u} B S hS _
          (Stacks.AlgebraicGeometry.Space.isSmoothLocalOnSourceAndTarget_locallyOfFiniteType B S hS)
          (schemeStack.{u, u} B S hS S_obj).property
          (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).property kS.hom hkS_rep).2 ?_
      intro V y hy F hF he
      let eV := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V
      have hrep_kS' : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS
          (representingMap B S hS (schemeStack.{u, u} B S hS S_obj).val
            (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).val
            Y_S.obj Y_S.obj eS (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) kS.hom) := by
        have hid : representingMap B S hS (schemeStack.{u, u} B S hS S_obj).val
            (algebraicSpaceStack.{u, u} B S hS Y_S.obj Y_S.property).val
            Y_S.obj Y_S.obj eS (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) kS.hom =
            𝟙 Y_S.obj :=
          (Stacks.AlgebraicGeometry.Space.baseTerminal_yonedaIsTerminal B S hS).hom_ext _ _
        rw [hid]
        exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B S hS (𝟙 S_obj)).2 inferInstance
      exact (hasRelativeProperty_iff_prop_representingMap.{u, u} B S hS
        (spaceProperty B S hS (fun _ _ m => Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS m))
        kS.hom hkS_rep Y_S.obj Y_S.obj Y_S.property Y_S.property eS
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)).2 hrep_kS' V y hy F hF he
    have hp_lft : AlgebraicStacks.IsLocallyOfFiniteType B S hS p_S :=
      AlgebraicStacks.isLocallyOfFiniteType_comp B S hS (structureMorphism B S hS 𝒳) kS hstr_lft
        hkS_lft
    obtain ⟨⟨q_S, hq_S, -⟩, hq_lft⟩ :=
      isLocallyOfFiniteType_of_isCategoricalModuliSpace_of_isFinite_inertia B S hS 𝒳 hI
        Y_S hY_S p_S hp_lft M_B f_B
        (isCategoricalModuliSpace_of_isUniformCategoricalModuliSpace B S hS hu_B)
    have hq_S_lft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS q_S.hom := hq_lft q_S hq_S
    have hπ_lft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS (KeelMoriCover.π hC) :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isEtale' B S hS _
        (Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S hS (KeelMoriCover.π_etale hC))
    have hcomp_lft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS (KeelMoriCover.π hC ≫ q_S.hom) :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_comp B S hS
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (KeelMoriCover.U hC)) M_B.property Y_S.property
        (KeelMoriCover.π hC) q_S.hom hπ_lft hq_S_lft
    let toS_U : KeelMoriCover.U hC ⟶ S_obj := Over.mkIdTerminal.from (KeelMoriCover.U hC)
    have hcomp_eq : KeelMoriCover.π hC ≫ q_S.hom = yoneda.map toS_U :=
      (Stacks.AlgebraicGeometry.Space.baseTerminal_yonedaIsTerminal B S hS).hom_ext _ _
    rw [hcomp_eq] at hcomp_lft
    have hlft_toS : LocallyOfFiniteType ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map toS_U) :=
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B S hS toS_U).1 hcomp_lft
    have htoS_map : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map toS_U =
        B.inclusion.map (KeelMoriCover.U hC).hom := by
      have h := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom toS_U
      simpa [S_obj] using h
    rwa [htoS_map] at hlft_toS
  exact ⟨C, hC, hsize_U, hsize_R, hSep_M, hLFT_U, hUH_B, hu_B⟩

/-- Site-level fppf-sheaf coequalizer universal property on `BigFppfOver B S hS`. -/
public theorem existsUnique_desc_of_etaleSurj_kernelPair_site
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {U R : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {s t : R ⟶ U}
    {M : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {q : yoneda.obj U ⟶ M}
    (hqEt : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))) q)
    (hqSurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))) q)
    (hqPb : IsPullback (yoneda.map t) (yoneda.map s) q q)
    {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) F)
    (ψ : yoneda.obj U ⟶ F) (hψ : yoneda.map t ≫ ψ = yoneda.map s ≫ ψ) :
    ∃! h : M ⟶ F, q ≫ h = ψ := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let J := Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS
  have : ι.IsCocontinuous J Scheme.fppfTopology.{u} :=
    bigFppfOver_toScheme_isCocontinuous_fppf B S hS
  have hFtype : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type J F).1 hF
  have hcov_of_etaleSurj : ∀ {W T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (w : W ⟶ T),
      Etale (ι.map w) → Surjective (ι.map w) →
      Sieve.generate (Presieve.singleton w) ∈ J T := by
    intro W T w hEt hSurj
    have hCov : Sieve.generate (Presieve.singleton (ι.map w)) ∈ Scheme.fppfTopology.{u} (ι.obj T) :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage (ι.map w))
    have hCovB : (Sieve.generate (Presieve.singleton (ι.map w))).functorPullback ι ∈ J T :=
      Functor.IsCocontinuous.cover_lift (G := ι) (J := J) (K := Scheme.fppfTopology.{u}) hCov
    refine J.superset_covering ?_ hCovB
    rintro Z g ⟨_, l, _, ⟨⟩, hlw⟩
    have hcomp : l ≫ B.inclusion.map W.hom = B.inclusion.map Z.hom := by
      calc
        l ≫ B.inclusion.map W.hom = l ≫ ι.map w ≫ B.inclusion.map T.hom := by
          rw [Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom]
        _ = (l ≫ ι.map w) ≫ B.inclusion.map T.hom := by rw [Category.assoc]
        _ = ι.map g ≫ B.inclusion.map T.hom := by rw [hlw]
        _ = B.inclusion.map Z.hom := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom g
    obtain ⟨lB, hlB⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := Z) (Y := W) l hcomp
    refine ⟨W, lB, w, Presieve.singleton.mk, ι.map_injective ?_⟩
    rw [Functor.map_comp, hlB]; exact hlw
  have huniq_app : ∀ (h₁ h₂ : M ⟶ F), q ≫ h₁ = q ≫ h₂ → h₁ = h₂ := by
    intro h₁ h₂ hqeq
    ext T m
    let gm : yoneda.obj T.unop ⟶ M := yonedaEquiv.symm m
    obtain ⟨W, w, u, hpbW⟩ := hqEt.1 gm
    have hEt_w : Etale (ι.map w) := hqEt.2 gm u w hpbW
    have hSurj_w : Surjective (ι.map w) := hqSurj.2 gm u w hpbW
    have hCov := hcov_of_etaleSurj w hEt_w hSurj_w
    refine (hFtype _ hCov).isSeparatedFor.ext fun Z g hg => ?_
    obtain ⟨_, l, _, ⟨⟩, rfl⟩ := hg
    have h1 : F.map (l ≫ w).op (h₁.app T m) =
        (yoneda.map l ≫ u ≫ q ≫ h₁).app (op Z) (𝟙 Z) := by
      have hgm : (yoneda.map (l ≫ w) ≫ gm ≫ h₁).app (op Z) (𝟙 Z) =
          F.map (l ≫ w).op (h₁.app T m) := by
        have hnat := congrArg (fun φ => φ (𝟙 T.unop)) ((gm ≫ h₁).naturality (l ≫ w).op)
        change h₁.app (op Z) (gm.app (op Z) (l ≫ w)) = F.map (l ≫ w).op (h₁.app T m)
        simp [gm, yonedaEquiv]
      rw [← hgm]
      have hw : yoneda.map l ≫ u ≫ q = yoneda.map (l ≫ w) ≫ gm := by
        rw [Functor.map_comp, Category.assoc, hpbW.w]
      exact congrArg (h₁.app (op Z)) (congrArg (fun φ => φ.app (op Z) (𝟙 Z)) hw.symm)
    have h2 : F.map (l ≫ w).op (h₂.app T m) =
        (yoneda.map l ≫ u ≫ q ≫ h₂).app (op Z) (𝟙 Z) := by
      have hgm : (yoneda.map (l ≫ w) ≫ gm ≫ h₂).app (op Z) (𝟙 Z) =
          F.map (l ≫ w).op (h₂.app T m) := by
        have hnat := congrArg (fun φ => φ (𝟙 T.unop)) ((gm ≫ h₂).naturality (l ≫ w).op)
        change h₂.app (op Z) (gm.app (op Z) (l ≫ w)) = F.map (l ≫ w).op (h₂.app T m)
        simp [gm, yonedaEquiv]
      rw [← hgm]
      have hw : yoneda.map l ≫ u ≫ q = yoneda.map (l ≫ w) ≫ gm := by
        rw [Functor.map_comp, Category.assoc, hpbW.w]
      exact congrArg (h₂.app (op Z)) (congrArg (fun φ => φ.app (op Z) (𝟙 Z)) hw.symm)
    exact h1.trans ((congrArg (fun φ => (yoneda.map l ≫ u ≫ φ).app (op Z) (𝟙 Z)) hqeq).trans
      h2.symm)
  have hpoint : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (m : M.obj (op T)),
      ∃! y : F.obj (op T),
        ∀ (Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (g : Z ⟶ T) (u : Z ⟶ U),
          q.app (op Z) u = M.map g.op m → F.map g.op y = ψ.app (op Z) u := by
    intro T m
    let gm : yoneda.obj T ⟶ M := yonedaEquiv.symm m
    obtain ⟨W, w, u, hpbW⟩ := hqEt.1 gm
    have hEt_w : Etale (ι.map w) := hqEt.2 gm u w hpbW
    have hSurj_w : Surjective (ι.map w) := hqSurj.2 gm u w hpbW
    have hCov := hcov_of_etaleSurj w hEt_w hSurj_w
    have hfac : ∀ {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {g : Z ⟶ T},
        (Sieve.generate (Presieve.singleton w)).arrows g → ∃ l : Z ⟶ W, l ≫ w = g := by
      rintro Z g ⟨_, l, _, ⟨⟩, hlw⟩
      exact ⟨l, hlw⟩
    have hindep : ∀ {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {g : Z ⟶ T} {u₁ u₂ : Z ⟶ U},
        q.app (op Z) u₁ = M.map g.op m → q.app (op Z) u₂ = M.map g.op m →
        ψ.app (op Z) u₁ = ψ.app (op Z) u₂ := by
      intro Z g u₁ u₂ hu₁ hu₂
      have hqeq : yoneda.map u₁ ≫ q = yoneda.map u₂ ≫ q := by
        apply yonedaEquiv.injective
        simpa [yonedaEquiv] using hu₁.trans hu₂.symm
      let r : Z ⟶ R := yoneda.preimage (hqPb.lift (yoneda.map u₁) (yoneda.map u₂) hqeq)
      have hrt : r ≫ t = u₁ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hqPb.lift_fst])
      have hrs : r ≫ s = u₂ := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hqPb.lift_snd])
      calc
        ψ.app (op Z) u₁ = (yoneda.map r ≫ yoneda.map t ≫ ψ).app (op Z) (𝟙 Z) := by
          rw [← Functor.map_comp_assoc, hrt]; simp
        _ = (yoneda.map r ≫ yoneda.map s ≫ ψ).app (op Z) (𝟙 Z) := by rw [hψ]
        _ = ψ.app (op Z) u₂ := by
          rw [← Functor.map_comp_assoc, hrs]; simp
    let fam : Presieve.FamilyOfElements F (Sieve.generate (Presieve.singleton w)).arrows :=
      fun Z g hg => ψ.app (op Z) (yonedaEquiv (yoneda.map (hfac hg).choose ≫ u))
    have hfam_eq : ∀ {Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {g : Z ⟶ T}
        (hg : (Sieve.generate (Presieve.singleton w)).arrows g)
        (u' : Z ⟶ U), q.app (op Z) u' = M.map g.op m → fam g hg = ψ.app (op Z) u' := by
      intro Z g hg u' hu'
      let l : Z ⟶ W := (hfac hg).choose
      have hl : l ≫ w = g := (hfac hg).choose_spec
      have hlu : q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l ≫ u ≫ q) =
            q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) := by simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl]; simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      exact hindep hlu hu'
    have hcompat : fam.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Z₁ Z₂ g k hg
      let l₁ : Z₁ ⟶ W := (hfac hg).choose
      have hl₁ : l₁ ≫ w = g := (hfac hg).choose_spec
      have hlu₁ : q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l₁ ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l₁ ≫ u ≫ q) =
            q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u)) := by simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l₁ ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl₁]; simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      have hlu₂ : q.app (op Z₂) (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) = M.map (k ≫ g).op m := by
        have hnat := congrArg (fun φ => φ (yonedaEquiv (yoneda.map l₁ ≫ u))) (q.naturality k.op)
        have : q.app (op Z₂) (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) =
            M.map k.op (q.app (op Z₁) (yonedaEquiv (yoneda.map l₁ ≫ u))) := by simpa using hnat
        rw [this, hlu₁]; simp
      rw [hfam_eq ((Sieve.generate (Presieve.singleton w)).downward_closed hg k)
        (k ≫ yonedaEquiv (yoneda.map l₁ ≫ u)) hlu₂]
      have hnat := congrArg (fun φ => φ (yonedaEquiv (yoneda.map l₁ ≫ u))) (ψ.naturality k.op)
      simpa [fam, l₁] using hnat
    obtain ⟨y, hy, hyuniq⟩ := hFtype _ hCov fam hcompat
    refine ⟨y, fun Z g u' hu' => ?_, fun y' hy' => hyuniq y' fun Z g hg => ?_⟩
    · -- Pull back `w` along `g` in `Scheme.{u}` and place in `BigFppfOver B S hS`.
      let P_sch := pullback (ι.map g) (ι.map w)
      have hP_sch : B.Contains P_sch :=
        Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (ι.map g) (ι.map w) Z.left.property W.left.property
      let P_ov : Over S := Over.mk (pullback.fst (ι.map g) (ι.map w) ≫ B.inclusion.map Z.hom)
      let P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := P_ov) hP_sch
      obtain ⟨p₁, hp₁⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := Z)
        (pullback.fst (ι.map g) (ι.map w)) rfl
      obtain ⟨p₂, hp₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := W)
        (pullback.snd (ι.map g) (ι.map w)) (by
          change pullback.snd (ι.map g) (ι.map w) ≫ B.inclusion.map W.hom =
            pullback.fst (ι.map g) (ι.map w) ≫ B.inclusion.map Z.hom
          rw [← Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom w, ← Category.assoc, ← pullback.condition,
            Category.assoc, Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom g])
      have hEt_p₁ : Etale (ι.map p₁) := by
        rw [show ι.map p₁ = pullback.fst (ι.map g) (ι.map w) from hp₁]
        exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback (ι.map g) (ι.map w)).flip hEt_w
      have hSurj_p₁ : Surjective (ι.map p₁) := by
        rw [show ι.map p₁ = pullback.fst (ι.map g) (ι.map w) from hp₁]
        exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback (ι.map g) (ι.map w)).flip hSurj_w
      have hCovZ := hcov_of_etaleSurj p₁ hEt_p₁ hSurj_p₁
      refine (hFtype _ hCovZ).isSeparatedFor.ext fun V k hk => ?_
      obtain ⟨_, l, _, ⟨⟩, rfl⟩ := hk
      have hmem : (Sieve.generate (Presieve.singleton w)).arrows ((l ≫ p₁) ≫ g) := by
        refine ⟨W, l ≫ p₂, w, Presieve.singleton.mk, ι.map_injective ?_⟩
        simp only [Functor.map_comp, Category.assoc]
        let l_sch : ι.obj V ⟶ P_sch := ι.map l
        have hp₁' : (ι.map p₁ : P_sch ⟶ ι.obj Z) = pullback.fst (ι.map g) (ι.map w) := hp₁
        have hp₂' : (ι.map p₂ : P_sch ⟶ ι.obj W) = pullback.snd (ι.map g) (ι.map w) := hp₂
        have h1 : l_sch ≫ (ι.map p₂ : P_sch ⟶ ι.obj W) ≫ ι.map w =
            l_sch ≫ pullback.snd (ι.map g) (ι.map w) ≫ ι.map w := by rw [hp₂']
        have h2 : l_sch ≫ (ι.map p₁ : P_sch ⟶ ι.obj Z) ≫ ι.map g =
            l_sch ≫ pullback.fst (ι.map g) (ι.map w) ≫ ι.map g := by rw [hp₁']
        exact h1.trans ((congrArg (l_sch ≫ ·) pullback.condition.symm).trans h2.symm)
      have h1 : F.map (l ≫ p₁).op (F.map g.op y) = F.map ((l ≫ p₁) ≫ g).op y := by simp
      rw [h1, hy _ hmem]
      have hlu : q.app (op V) ((l ≫ p₁) ≫ u') = M.map ((l ≫ p₁) ≫ g).op m := by
        have hnat := congrArg (fun φ => φ u') (q.naturality (l ≫ p₁).op)
        have : q.app (op V) ((l ≫ p₁) ≫ u') = M.map (l ≫ p₁).op (q.app (op Z) u') := by
          simpa using hnat
        rw [this, hu']; simp
      rw [hfam_eq hmem ((l ≫ p₁) ≫ u') hlu]
      have hnat := congrArg (fun φ => φ u') (ψ.naturality (l ≫ p₁).op)
      simpa using hnat
    · let l : Z ⟶ W := (hfac hg).choose
      have hl : l ≫ w = g := (hfac hg).choose_spec
      have hlu : q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) = M.map g.op m := by
        have hw := congrArg (fun φ => yonedaEquiv (yoneda.map l ≫ φ)) hpbW.w
        have h1 : yonedaEquiv (yoneda.map l ≫ u ≫ q) =
            q.app (op Z) (yonedaEquiv (yoneda.map l ≫ u)) := by simp [yonedaEquiv]
        have h2 : yonedaEquiv (yoneda.map l ≫ yoneda.map w ≫ gm) = M.map g.op m := by
          rw [← Functor.map_comp_assoc, hl]; simp [gm, yonedaEquiv]
        exact h1.symm.trans (hw.trans h2)
      exact hy' Z g (yonedaEquiv (yoneda.map l ≫ u)) hlu
  let h : M ⟶ F :=
    { app := fun T => TypeCat.ofHom fun m => (hpoint T.unop m).choose
      naturality := fun {T₁ T₂} f => by
        ext m
        change (hpoint T₂.unop (M.map f m)).choose = F.map f ((hpoint T₁.unop m).choose)
        exact ((hpoint T₂.unop (M.map f m)).choose_spec.2 _ fun Z g u hu => by
          have h1 : F.map g.op (F.map f ((hpoint T₁.unop m).choose)) =
              F.map (g ≫ f.unop).op ((hpoint T₁.unop m).choose) := by simp
          rw [h1]
          exact (hpoint T₁.unop m).choose_spec.1 Z (g ≫ f.unop) u (by simpa using hu)).symm }
  have hqh : q ≫ h = ψ := by
    ext T u
    change (hpoint T.unop (q.app T u)).choose = ψ.app T u
    have h1 := (hpoint T.unop (q.app T u)).choose_spec.1 T.unop (𝟙 T.unop) u (by simp)
    simpa using h1
  exact ⟨h, hqh, fun h' hh' => huniq_app h' h (hh'.trans hqh.symm)⟩

/-- Restricting a global algebraic space `A : Scheme.{u}ᵒᵖ ⥤ Type u` to `BigFppfOver B S hS`
yields an `IsAlgebraicSpace B S hS` whenever `B` contains its étale atlas `U_A` and `U_A ⨯ S`. -/
public theorem isAlgebraicSpace_restrict_of_schemeAlgSpace
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (A : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hA_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} A)
    (hA_diag : yoneda.relativelyRepresentable (diag A))
    (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_A)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_A)
    (hUA : B.Contains U_A)
    (hUS : B.Contains (U_A ⨯ S)) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op ⋙ A) := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let J := Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS
  have : ι.IsContinuous J Scheme.fppfTopology.{u} :=
    bigFppfOver_toScheme_isContinuous_fppf B S hS
  have hsh : Presheaf.IsSheaf J (ι.op ⋙ A) :=
    ι.op_comp_isSheaf_of_isSheaf J Scheme.fppfTopology.{u} A hA_sh
  have hdiag : yoneda.relativelyRepresentable (diag (ι.op ⋙ A)) := by
    intro T g
    let g₁ : yoneda.obj (ι.obj T) ⟶ A := yonedaEquiv.symm ((g ≫ prod.fst).app (op T) (𝟙 T))
    let g₂ : yoneda.obj (ι.obj T) ⟶ A := yonedaEquiv.symm ((g ≫ prod.snd).app (op T) (𝟙 T))
    obtain ⟨D, d, a, hpbD⟩ := hA_diag (prod.lift g₁ g₂)
    have hd_mono : Mono d := by
      have : Mono (yoneda.map d) := ⟨fun {X} f₁ f₂ hf =>
        hpbD.hom_ext
          (by rw [← cancel_mono (diag A), Category.assoc, Category.assoc, hpbD.w,
            ← Category.assoc, hf, Category.assoc])
          hf⟩
      exact Functor.mono_of_mono_map yoneda inferInstance
    have hD_size : B.Contains D := by
      have hle := Stacks.AlgebraicGeometry.Scheme.size_le_of_mono d
      exact hle.trans_lt (max_lt
        (B.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size (ι.obj T)).trans_lt
            (B.cutoff_isStrongPrelimit T.left.property)))
        T.left.property)
    let D_ov : Over S := Over.mk (d ≫ B.inclusion.map T.hom)
    let D_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := D_ov) hD_size
    obtain ⟨d_B, hd_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := D_B) (Y := T) d rfl
    let a_B : yoneda.obj D_B ⟶ ι.op ⋙ A := yonedaEquiv.symm (a.app (op D) (𝟙 D))
    have hcomm : a_B ≫ diag (ι.op ⋙ A) = yoneda.map d_B ≫ g := by
      apply prod.hom_ext
      · apply yonedaEquiv.injective
        have hw1 := congrArg (fun φ => yonedaEquiv (φ ≫ prod.fst)) hpbD.w
        simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id] at hw1 ⊢
        have hw1' : a.app (op D) (𝟙 D) = A.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)) := by
          simpa [g₁, yonedaEquiv] using hw1
        have h1 : yonedaEquiv a_B = A.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)) := by
          rw [show yonedaEquiv a_B = a.app (op D) (𝟙 D) from Equiv.apply_symm_apply yonedaEquiv _]
          exact hw1'
        have h2 : yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.fst) =
            A.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)) := by
          have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.fst).naturality d_B.op)
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          have h2a : yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.fst) =
              A.map (ι.map d_B : D ⟶ ι.obj T).op ((g ≫ prod.fst).app (op T) (𝟙 T)) := by
            simpa [yonedaEquiv] using hnat
          rwa [hd'] at h2a
        exact h1.trans h2.symm
      · apply yonedaEquiv.injective
        have hw2 := congrArg (fun φ => yonedaEquiv (φ ≫ prod.snd)) hpbD.w
        simp only [Category.assoc, diag, prod.lift_snd, Category.comp_id] at hw2 ⊢
        have hw2' : a.app (op D) (𝟙 D) = A.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)) := by
          simpa [g₂, yonedaEquiv] using hw2
        have h1 : yonedaEquiv a_B = A.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)) := by
          rw [show yonedaEquiv a_B = a.app (op D) (𝟙 D) from Equiv.apply_symm_apply yonedaEquiv _]
          exact hw2'
        have h2 : yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.snd) =
            A.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)) := by
          have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.snd).naturality d_B.op)
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          have h2a : yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.snd) =
              A.map (ι.map d_B : D ⟶ ι.obj T).op ((g ≫ prod.snd).app (op T) (𝟙 T)) := by
            simpa [yonedaEquiv] using hnat
          rwa [hd'] at h2a
        exact h1.trans h2.symm
    refine ⟨D_B, d_B, a_B, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk a_B (yoneda.map d_B) hcomm) fun s => ?_)⟩
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ D_B, l ≫ d_B = s.snd.app (op W) x ∧
          a_B.app (op W) l = s.fst.app (op W) x := by
      intro W x
      let k : W ⟶ T := s.snd.app (op W) x
      let y₀ : A.obj (op (ι.obj W)) := s.fst.app (op W) x
      have hcond : yonedaEquiv.symm y₀ ≫ diag A = yoneda.map (ι.map k) ≫ prod.lift g₁ g₂ := by
        apply prod.hom_ext
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ (ι.op ⋙ A) ⨯ (ι.op ⋙ A) =>
            (φ ≫ prod.fst).app (op W) x) s.condition
          have h2 := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.fst).naturality k.op)
          have h1' : y₀ = (g ≫ prod.fst).app (op W) k := by
            simpa [diag, k, y₀] using h1
          have h2' : (g ≫ prod.fst).app (op W) k =
              A.map (ι.map k).op ((g ≫ prod.fst).app (op T) (𝟙 T)) := by
            simpa using h2
          simpa [yonedaEquiv, g₁] using h1'.trans h2'
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ (ι.op ⋙ A) ⨯ (ι.op ⋙ A) =>
            (φ ≫ prod.snd).app (op W) x) s.condition
          have h2 := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.snd).naturality k.op)
          have h1' : y₀ = (g ≫ prod.snd).app (op W) k := by
            simpa [diag, k, y₀] using h1
          have h2' : (g ≫ prod.snd).app (op W) k =
              A.map (ι.map k).op ((g ≫ prod.snd).app (op T) (𝟙 T)) := by
            simpa using h2
          simpa [yonedaEquiv, g₂] using h1'.trans h2'
      let l_sch : ι.obj W ⟶ D :=
        yoneda.preimage (hpbD.lift (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond)
      have hl_d : l_sch ≫ d = ι.map k := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpbD.lift_snd])
      obtain ⟨l_B, hl_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := W) (Y := D_B) l_sch (by
        change l_sch ≫ d ≫ B.inclusion.map T.hom = B.inclusion.map W.hom
        rw [← Category.assoc, hl_d]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom k)
      refine ⟨l_B, ⟨ι.map_injective (by rw [Functor.map_comp, hl_B, hd_B]; exact hl_d), ?_⟩, ?_⟩
      · have hf := congrArg yonedaEquiv (hpbD.lift_fst (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond)
        have ha1 : yonedaEquiv (yoneda.map l_sch ≫ a) = A.map l_sch.op (a.app (op D) (𝟙 D)) := by
          have := congrArg (fun φ => φ (𝟙 D)) (a.naturality l_sch.op)
          simpa [yonedaEquiv] using this
        have hl' : (ι.map l_B : ι.obj W ⟶ D) = l_sch := hl_B
        change A.map (ι.map l_B : ι.obj W ⟶ D).op (a.app (op D) (𝟙 D)) = y₀
        rw [hl']
        exact ha1.symm.trans (by
          rw [show yoneda.map l_sch = hpbD.lift (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond from
            yoneda.map_preimage _]
          exact hf.trans (Equiv.apply_symm_apply yonedaEquiv y₀))
      · rintro l' ⟨hl'd, -⟩
        apply ι.map_injective
        let l'_sch : ι.obj W ⟶ D := ι.map l'
        have hl_eq : l'_sch = l_sch := by
          rw [← cancel_mono d, hl_d]
          have h := congrArg ι.map hl'd
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          rw [Functor.map_comp] at h
          change l'_sch ≫ (ι.map d_B : D ⟶ ι.obj T) = ι.map k at h
          rwa [hd'] at h
        exact hl_eq.trans hl_B.symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2 (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.snd.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.fst.naturality f)
        refine ⟨by rw [Category.assoc, h1.1]; exact hn1.symm, ?_⟩
        have ha_nat := congrArg (fun φ => φ (hl_ex W₁.unop x).choose) (a_B.naturality f)
        change a_B.app W₂ (f.unop ≫ (hl_ex W₁.unop x).choose) = _
        have ha' : a_B.app W₂ (f.unop ≫ (hl_ex W₁.unop x).choose) =
            (ι.op ⋙ A).map f (a_B.app W₁ (hl_ex W₁.unop x).choose) := by simpa using ha_nat
        rw [ha', h1.2]
        exact hn2.symm }, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₂, congrArg (fun φ => φ.app W x) hm₁⟩
  -- Étale surjective atlas `U_A ⨯ S ⟶ ι.op ⋙ A`.
  let US_ov : Over S := Over.mk (prod.snd : U_A ⨯ S ⟶ S)
  let US_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := US_ov) hUS
  let q_B : yoneda.obj US_B ⟶ ι.op ⋙ A :=
    yonedaEquiv.symm (q_A.app (op (U_A ⨯ S)) (prod.fst : U_A ⨯ S ⟶ U_A))
  have hqB_pb : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (g : yoneda.obj T ⟶ ι.op ⋙ A),
      ∃ (P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (pT : P_B ⟶ T) (pU : yoneda.obj P_B ⟶ yoneda.obj US_B),
        IsPullback pU (yoneda.map pT) q_B g ∧ Etale (ι.map pT) ∧ Surjective (ι.map pT) := by
    intro T g
    let g_sch : yoneda.obj (ι.obj T) ⟶ A := yonedaEquiv.symm (g.app (op T) (𝟙 T))
    obtain ⟨P, pT_sch, pU_y, hpbP⟩ := hq_et.1 g_sch
    have hEt_pT : Etale pT_sch := hq_et.2 g_sch pU_y pT_sch hpbP
    have hSurj_pT : Surjective pT_sch := hq_surj.2 g_sch pU_y pT_sch hpbP
    let pU_sch : P ⟶ U_A := yoneda.preimage pU_y
    have hpU_y : yoneda.map pU_sch = pU_y := yoneda.map_preimage pU_y
    let m : P ⟶ pullback (terminal.from U_A) (terminal.from (ι.obj T)) :=
      pullback.lift pU_sch pT_sch (terminal.hom_ext _ _)
    have hm_mono : Mono m := ⟨fun {Z} f₁ f₂ hf => by
      apply yoneda.map_injective
      refine hpbP.hom_ext ?_ ?_
      · rw [← hpU_y, ← yoneda.map_comp, ← yoneda.map_comp]
        congr 1
        have := congrArg (· ≫ pullback.fst _ _) hf
        simpa [m, Category.assoc] using this
      · rw [← yoneda.map_comp, ← yoneda.map_comp]
        congr 1
        have := congrArg (· ≫ pullback.snd _ _) hf
        simpa [m, Category.assoc] using this⟩
    have hUT_lt : (Stacks.AlgebraicGeometry.Scheme.size (pullback (terminal.from U_A) (terminal.from (ι.obj T)))) < B.cutoff :=
      Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hUA T.left.property
    have hP_size : B.Contains P :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono m).trans_lt (max_lt
        (B.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size _).trans_lt (B.cutoff_isStrongPrelimit hUT_lt)))
        hUT_lt)
    let P_ov : Over S := Over.mk (pT_sch ≫ B.inclusion.map T.hom)
    let P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := P_ov) hP_size
    obtain ⟨pT, hpT⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := T) pT_sch rfl
    let pUS_sch : P ⟶ U_A ⨯ S := prod.lift pU_sch (pT_sch ≫ B.inclusion.map T.hom)
    obtain ⟨pUS, hpUS⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := US_B) pUS_sch
      (prod.lift_snd pU_sch (pT_sch ≫ B.inclusion.map T.hom))
    have hcomm : yoneda.map pUS ≫ q_B = yoneda.map pT ≫ g := by
      apply yonedaEquiv.injective
      have hw := congrArg yonedaEquiv hpbP.w
      have h1 : yonedaEquiv (yoneda.map pUS ≫ q_B) = q_A.app (op P) pU_sch := by
        have hnat := congrArg (fun φ => φ (prod.fst : U_A ⨯ S ⟶ U_A)) (q_A.naturality pUS_sch.op)
        have hcomp : pUS_sch ≫ prod.fst = pU_sch := prod.lift_fst _ _
        have hpUS' : (ι.map pUS : P ⟶ U_A ⨯ S) = pUS_sch := hpUS
        have hnat' : A.map pUS_sch.op (q_A.app (op (U_A ⨯ S)) prod.fst) = q_A.app (op P) pU_sch := by
          rw [← hcomp]; exact hnat.symm
        change A.map (ι.map pUS : P ⟶ U_A ⨯ S).op (q_A.app (op (U_A ⨯ S)) prod.fst) = _
        rw [hpUS']
        exact hnat'
      have h2 : yonedaEquiv (yoneda.map pT ≫ g) = A.map pT_sch.op (g.app (op T) (𝟙 T)) := by
        have hnat := congrArg (fun φ => φ (𝟙 T)) (g.naturality pT.op)
        have hpT' : (ι.map pT : P ⟶ ι.obj T) = pT_sch := hpT
        have h2a : yonedaEquiv (yoneda.map pT ≫ g) =
            A.map (ι.map pT : P ⟶ ι.obj T).op (g.app (op T) (𝟙 T)) := by
          simpa [yonedaEquiv] using hnat
        rwa [hpT'] at h2a
      have h3 : q_A.app (op P) pU_sch = A.map pT_sch.op (g.app (op T) (𝟙 T)) := by
        rw [← hpU_y] at hw
        simpa [g_sch, yonedaEquiv] using hw
      exact h1.trans (h3.trans h2.symm)
    refine ⟨P_B, pT, yoneda.map pUS, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pUS) (yoneda.map pT) hcomm) fun s => ?_),
      by rw [show ι.map pT = pT_sch from hpT]; exact hEt_pT,
      by rw [show ι.map pT = pT_sch from hpT]; exact hSurj_pT⟩
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ P_B, l ≫ pUS = s.fst.app (op W) x ∧ l ≫ pT = s.snd.app (op W) x := by
      intro W x
      let a : W ⟶ US_B := s.fst.app (op W) x
      let b : W ⟶ T := s.snd.app (op W) x
      let aU : ι.obj W ⟶ U_A := (ι.map a : ι.obj W ⟶ U_A ⨯ S) ≫ prod.fst
      have hcond : yoneda.map aU ≫ q_A = yoneda.map (ι.map b) ≫ g_sch := by
        apply yonedaEquiv.injective
        have h1 := congrArg (fun φ => φ.app (op W) x) s.condition
        have hL : yonedaEquiv (yoneda.map aU ≫ q_A) = (s.fst ≫ q_B).app (op W) x := by
          have hnat := congrArg (fun φ => φ (prod.fst : U_A ⨯ S ⟶ U_A))
            (q_A.naturality (ι.map a : ι.obj W ⟶ U_A ⨯ S).op)
          change q_A.app (op (ι.obj W)) ((ι.map a : ι.obj W ⟶ U_A ⨯ S) ≫ prod.fst) =
            A.map (ι.map a : ι.obj W ⟶ U_A ⨯ S).op (q_A.app (op (U_A ⨯ S)) prod.fst)
          exact hnat
        have hR : yonedaEquiv (yoneda.map (ι.map b) ≫ g_sch) = (s.snd ≫ g).app (op W) x := by
          have hnat := congrArg (fun φ => φ (𝟙 T)) (g.naturality b.op)
          simpa [g_sch, yonedaEquiv, b] using hnat.symm
        exact hL.trans (h1.trans hR.symm)
      let l_sch : ι.obj W ⟶ P := yoneda.preimage (hpbP.lift (yoneda.map aU) (yoneda.map (ι.map b)) hcond)
      have hl_pT : l_sch ≫ pT_sch = ι.map b := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpbP.lift_snd])
      have hl_pU : l_sch ≫ pU_sch = aU := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpU_y, hpbP.lift_fst])
      obtain ⟨l_B, hl_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := W) (Y := P_B) l_sch (by
        change l_sch ≫ pT_sch ≫ B.inclusion.map T.hom = B.inclusion.map W.hom
        rw [← Category.assoc, hl_pT]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom b)
      refine ⟨l_B, ⟨ι.map_injective ?_, ι.map_injective ?_⟩, ?_⟩
      · have hl' : (ι.map l_B : ι.obj W ⟶ P) = l_sch := hl_B
        have hpUS' : (ι.map pUS : P ⟶ U_A ⨯ S) = pUS_sch := hpUS
        have hcomp_eq : l_sch ≫ pUS_sch = (ι.map a : ι.obj W ⟶ U_A ⨯ S) := by
          apply prod.hom_ext
          · rw [Category.assoc, show pUS_sch ≫ prod.fst = pU_sch from prod.lift_fst _ _, hl_pU]
            rfl
          · rw [Category.assoc, show pUS_sch ≫ prod.snd = pT_sch ≫ B.inclusion.map T.hom from
              prod.lift_snd _ _, ← Category.assoc, hl_pT]
            exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom b).trans
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom a).symm
        rw [Functor.map_comp]
        change (ι.map l_B : ι.obj W ⟶ P) ≫ (ι.map pUS : P ⟶ U_A ⨯ S) = (ι.map a : ι.obj W ⟶ U_A ⨯ S)
        rw [hl', hpUS']
        exact hcomp_eq
      · rw [Functor.map_comp, show (ι.map l_B : ι.obj W ⟶ P) = l_sch from hl_B,
          show (ι.map pT : P ⟶ ι.obj T) = pT_sch from hpT]
        exact hl_pT
      · rintro l' ⟨hl'1, hl'2⟩
        apply ι.map_injective
        let l'_sch : ι.obj W ⟶ P := ι.map l'
        have hl_eq : l'_sch = l_sch := by
          rw [← cancel_mono m]
          apply pullback.hom_ext
          · simp only [Category.assoc, m, pullback.lift_fst, hl_pU, aU]
            have h1 : l'_sch ≫ pUS_sch = ι.map a := by
              have h0 := congrArg ι.map hl'1
              have hpUS' : (ι.map pUS : P ⟶ U_A ⨯ S) = pUS_sch := hpUS
              rw [Functor.map_comp] at h0
              change l'_sch ≫ (ι.map pUS : P ⟶ U_A ⨯ S) = ι.map a at h0
              rwa [hpUS'] at h0
            calc l'_sch ≫ pU_sch = l'_sch ≫ (pUS_sch ≫ prod.fst) := by rw [prod.lift_fst]
              _ = (l'_sch ≫ pUS_sch) ≫ prod.fst := (Category.assoc _ _ _).symm
              _ = ι.map a ≫ prod.fst := congrArg (· ≫ prod.fst) h1
          · simp only [Category.assoc, m, pullback.lift_snd, hl_pT]
            have h := congrArg ι.map hl'2
            have hpT' : (ι.map pT : P ⟶ ι.obj T) = pT_sch := hpT
            rw [Functor.map_comp] at h
            change l'_sch ≫ (ι.map pT : P ⟶ ι.obj T) = _ at h
            rwa [hpT'] at h
        exact hl_eq.trans hl_B.symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2 (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.fst.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.snd.naturality f)
        exact ⟨by rw [Category.assoc, h1.1]; exact hn1.symm,
          by rw [Category.assoc, h1.2]; exact hn2.symm⟩ }, ?_, ?_, fun {m'} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m'.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₁, congrArg (fun φ => φ.app W x) hm₂⟩
  refine ⟨hsh, hdiag, US_B, q_B, ?_, ?_⟩
  · refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P_B, pT, pU, hpb, -, -⟩ := hqB_pb T g
      exact ⟨P_B, pT, pU, hpb⟩
    · obtain ⟨P_B, pT, pU, hpb', -, hSurj⟩ := hqB_pb T g
      let e : P ≅ P_B := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]
        dsimp [e]
        rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Surjective (ι.map snd)
      rw [← hcomp, Functor.map_comp]
      have : Surjective (ι.map e.hom) := inferInstance
      have : Surjective (ι.map pT) := hSurj
      infer_instance
  · refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P_B, pT, pU, hpb, -, -⟩ := hqB_pb T g
      exact ⟨P_B, pT, pU, hpb⟩
    · obtain ⟨P_B, pT, pU, hpb', hEt, -⟩ := hqB_pb T g
      let e : P ≅ P_B := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]
        dsimp [e]
        rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Etale (ι.map snd)
      rw [← hcomp, Functor.map_comp]
      exact MorphismProperty.comp_mem _ _ _ (inferInstance : Etale (ι.map e.hom)) hEt

/-- Associativity of `BasedFunctor.comp` kept opaque so `isDefEq` never unfolds the functors. -/
private lemma basedFunctor_comp_assoc {S : Type*} [Category S]
    {A B C D : BasedCategory S}
    (F : A ⥤ᵇ B) (G : B ⥤ᵇ C) (K : C ⥤ᵇ D) :
    BasedFunctor.comp F (BasedFunctor.comp G K) = BasedFunctor.comp (BasedFunctor.comp F G) K :=
  rfl

/-- Transfer `IsBasedCategoricalModuliSpace` across `smallQuotientStackEquivalence H`. -/
private lemma keelMori_isBasedCategoricalModuliSpace_of_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS (Stacks.AlgebraicGeometry.Space.terminalSpace B S hS))
    (hH : IsAlgebraicStack B S hS (quotientStack H))
    (M_B : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (f_B : smallAlgebraicQuotientStack.{u, u} H hH ⟶
      algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property)
    (hu : IsUniformCategoricalModuliSpace B S hS M_B f_B.hom) :
    IsBasedCategoricalModuliSpace M_B
      (BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom) := by
  let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
  let e_H := smallQuotientStackEquivalence H
  let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
    BasedFunctor.comp e_H.inverse f_B.hom.hom
  have hf_base : IsBasedCategoricalModuliSpace M_B f_B.hom.hom :=
    (isCategoricalModuliSpace_iff_forall_basedFunctor M_B f_B.hom).1
      (isCategoricalModuliSpace_of_isUniformCategoricalModuliSpace B S hS hu)
  intro W g
  let g_s : 𝒳.val.val ⥤ᵇ (fibredCategory B S hS W.obj).val :=
    BasedFunctor.comp e_H.functor g
  obtain ⟨h, hh, huniq⟩ := hf_base W g_s
  have hiff : ∀ h' : M_B ⟶ W,
      BasedFunctor.comp f_q (associatedMap B S hS h'.hom).val.hom = g ↔
      BasedFunctor.comp f_B.hom.hom (associatedMap B S hS h'.hom).val.hom = g_s := by
    intro h'
    constructor
    · intro h1
      have h2 := congrArg (BasedFunctor.comp e_H.functor) h1
      have hc : BasedFunctor.comp e_H.functor
          (BasedFunctor.comp f_q (associatedMap B S hS h'.hom).val.hom) =
          BasedFunctor.comp (BasedFunctor.comp e_H.functor e_H.inverse)
            (BasedFunctor.comp f_B.hom.hom (associatedMap B S hS h'.hom).val.hom) := by
        rw [← basedFunctor_comp_assoc e_H.inverse f_B.hom.hom (associatedMap B S hS h'.hom).val.hom,
          basedFunctor_comp_assoc e_H.functor e_H.inverse _]
      rw [hc] at h2
      have hunit := comp_eq_of_basedNatTrans e_H.unitIso.hom
        (BasedFunctor.comp f_B.hom.hom (associatedMap B S hS h'.hom).val.hom)
      exact hunit.symm.trans h2
    · intro h1
      have h2 := congrArg (BasedFunctor.comp e_H.inverse) h1
      have hc : BasedFunctor.comp e_H.inverse
          (BasedFunctor.comp f_B.hom.hom (associatedMap B S hS h'.hom).val.hom) =
          BasedFunctor.comp f_q (associatedMap B S hS h'.hom).val.hom :=
        basedFunctor_comp_assoc e_H.inverse f_B.hom.hom (associatedMap B S hS h'.hom).val.hom
      rw [hc] at h2
      have hc2 : BasedFunctor.comp e_H.inverse g_s =
          BasedFunctor.comp (BasedFunctor.comp e_H.inverse e_H.functor) g :=
        basedFunctor_comp_assoc e_H.inverse e_H.functor g
      rw [hc2] at h2
      have hcounit := comp_eq_of_basedNatTrans e_H.counitIso.hom g
      exact h2.trans hcounit
  exact ⟨h, (hiff h).2 hh, fun h' hh' => huniq h' ((hiff h').1 hh')⟩

/-- Invariance and categorical-quotient initiality for an opaque based functor
`f_q : quotientStack H ⥤ᵇ fibredCategory M_B` (directly via `exists_restrictedMorphism_eq`,
`restrictedMorphism_comp_associatedMap`, and `restrictedMorphism_injective`, avoiding
`Over (terminalSpace)` binary products). -/
private lemma keelMori_quotient_init_of_basedModuli
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS (Stacks.AlgebraicGeometry.Space.terminalSpace B S hS))
    (M_B : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val)
    (hf_q : IsBasedCategoricalModuliSpace M_B f_q) :
    let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
    H.target.hom ≫ φ = H.source.hom ≫ φ ∧
      (∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (ψ : H.objects.obj ⟶ W.obj),
        H.target.hom ≫ ψ = H.source.hom ≫ ψ →
        ∃! χ : M_B.obj ⟶ W.obj, φ ≫ χ = ψ) := by
  intro φ
  have hφ_inv : H.target.hom ≫ φ = H.source.hom ≫ φ := by
    have hinv := (isInvariant_iff (G := H) (φ := restrictedMorphism H f_q)).1
      (restrictedMorphism_isInvariant H f_q)
    exact congrArg (fun f : H.arrows ⟶ M_B => f.hom) hinv
  refine ⟨hφ_inv, fun W ψ hψ => ?_⟩
  let ψ_sp : H.objects ⟶ W := ObjectProperty.homMk ψ
  have hψ_inv : Stacks.AlgebraicGeometry.Space.IsInvariant (Stacks.AlgebraicGeometry.Space.groupoidPreRelation H) ψ_sp.hom :=
    (isInvariant_iff (G := H) (φ := ψ_sp)).2 (ObjectProperty.hom_ext _ hψ)
  obtain ⟨g, hg⟩ := exists_restrictedMorphism_eq H ψ_sp hψ_inv
  obtain ⟨χ_sp, hχ_sp, hχ_uniq⟩ := hf_q W g
  have hχ_eq : φ ≫ χ_sp.hom = ψ := by
    have h1 := congrArg (restrictedMorphism H) hχ_sp
    rw [restrictedMorphism_comp_associatedMap, hg] at h1
    exact congrArg (fun f : H.objects ⟶ W => f.hom) h1
  refine ⟨χ_sp.hom, hχ_eq, fun χ' hχ' => ?_⟩
  let χ'_sp : M_B ⟶ W := ObjectProperty.homMk χ'
  have h1 : BasedFunctor.comp f_q (associatedMap B S hS χ'_sp.hom).val.hom = g :=
    restrictedMorphism_injective H _ _ (by
      rw [restrictedMorphism_comp_associatedMap, hg]
      exact ObjectProperty.hom_ext _ hχ')
  exact congrArg (fun f : M_B ⟶ W => f.hom) (hχ_uniq χ'_sp h1)

/-- Invariance and categorical-quotient initiality for an arbitrary groupoid in algebraic spaces `H`
and an opaque moduli space `(M_B, f_B)` (keeping `H, M_B, f_B` opaque prevents `whnf` from
unfolding `GroupoidScheme.realization` or `KeelMoriCover`). -/
public theorem keelMori_quotient_init_of_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS (Stacks.AlgebraicGeometry.Space.terminalSpace B S hS))
    (hH : IsAlgebraicStack B S hS (quotientStack H))
    (M_B : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (f_B : smallAlgebraicQuotientStack.{u, u} H hH ⟶
      algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property)
    (hu : IsUniformCategoricalModuliSpace B S hS M_B f_B.hom) :
    let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
      BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom
    let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
    H.target.hom ≫ φ = H.source.hom ≫ φ ∧
      (∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (ψ : H.objects.obj ⟶ W.obj),
        H.target.hom ≫ ψ = H.source.hom ≫ ψ →
        ∃! χ : M_B.obj ⟶ W.obj, φ ≫ χ = ψ) :=
  keelMori_quotient_init_of_basedModuli B hS H M_B _
    (keelMori_isBasedCategoricalModuliSpace_of_groupoid B hS H hH M_B f_B hu)

/-- Geometric-point surjectivity and orbit characterization for an arbitrary groupoid in algebraic
spaces `H` and an opaque universal-homeomorphism moduli map `(M_B, f_B)`. -/
private lemma keelMori_quotient_pts_of_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS (Stacks.AlgebraicGeometry.Space.terminalSpace B S hS))
    (hH : IsAlgebraicStack B S hS (quotientStack H))
    (M_B : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (f_B : smallAlgebraicQuotientStack.{u, u} H hH ⟶
      algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property)
    (hUH : UniversalHomeomorphism B S hS f_B) :
    let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
      BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom
    let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (_eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V ≅ Spec (.of k)),
      (∀ m : M_B.obj.obj (op V),
        ∃ u : H.objects.obj.obj (op V), φ.app (op V) u = m) ∧
      (∀ u₁ u₂ : H.objects.obj.obj (op V),
        φ.app (op V) u₁ = φ.app (op V) u₂ →
        ∃ r : H.arrows.obj.obj (op V),
          H.source.hom.app (op V) r = u₁ ∧ H.target.hom.app (op V) r = u₂) := by
  intro f_q φ k _ _ V eV
  let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
  let e_H := smallQuotientStackEquivalence H
  have hfq_obj : ∀ u : H.objects.obj.obj (op V),
      f_q.obj ((pointwiseToQuotientStack H).obj ⟨V, u⟩) =
        (⟨V, Discrete.mk (φ.app (op V) u)⟩ : (fibredCategory B S hS M_B.obj).val.obj) := by
    intro u
    have hspec := congrArg (fun L : (fibredCategory B S hS H.objects.obj).val ⥤ᵇ
        (fibredCategory B S hS M_B.obj).val => L.obj ⟨V, Discrete.mk u⟩)
      (restrictedMorphism_spec H f_q)
    exact hspec.trans (associatedMap_obj B S hS φ ⟨V, Discrete.mk u⟩)
  constructor
  · intro m
    obtain ⟨x, hx, hfx⟩ := exists_obj_of_universalHomeomorphism_algebraicSpace f_B hUH k V eV m
    let xq : (quotientStack H).obj := e_H.functor.obj x
    have hxq : (quotientStack H).p.obj xq = V := (Functor.congr_obj e_H.functor.w x).trans hx
    obtain ⟨u, ⟨ιu⟩⟩ := exists_presented_of_isAlgClosed H k V eV ⟨xq, hxq⟩
    refine ⟨u, ?_⟩
    have h1 : f_q.obj ((pointwiseToQuotientStack H).obj ⟨V, u⟩) = f_q.obj xq := by
      have : (quotientStack H).p.IsHomLift (𝟙 V) (Functor.Fiber.fiberInclusion.map ιu.hom) :=
        ιu.hom.property
      have hlift : (fibredCategory B S hS M_B.obj).val.p.IsHomLift (𝟙 V)
          (f_q.toFunctor.map (Functor.Fiber.fiberInclusion.map ιu.hom)) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq f_q.w (𝟙 V) _
      exact fibredCategory_obj_eq_of_isHomLift_id B S hS
        (Functor.congr_obj f_q.w _) ((Functor.congr_obj f_q.w xq).trans hxq)
        (f_q.toFunctor.map (Functor.Fiber.fiberInclusion.map ιu.hom)) hlift
    have h2 : f_q.obj xq = f_B.hom.hom.obj x := by
      have hlift : (fibredCategory B S hS M_B.obj).val.p.IsHomLift (𝟙 V)
          (f_B.hom.hom.toFunctor.map (e_H.unitIso.inv.toNatTrans.app x)) := by
        have hu_lift : 𝒳.val.val.p.IsHomLift (𝟙 (𝒳.val.val.p.obj x))
            (e_H.unitIso.inv.toNatTrans.app x) := e_H.unitIso.inv.isHomLift' x
        rw [hx] at hu_lift
        exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq f_B.hom.hom.w (𝟙 V) _
      exact fibredCategory_obj_eq_of_isHomLift_id B S hS
        ((Functor.congr_obj f_q.w xq).trans hxq) ((Functor.congr_obj f_B.hom.hom.w x).trans hx)
        (f_B.hom.hom.toFunctor.map (e_H.unitIso.inv.toNatTrans.app x)) hlift
    have h3 : (⟨V, Discrete.mk (φ.app (op V) u)⟩ : (fibredCategory B S hS M_B.obj).val.obj) =
        ⟨V, Discrete.mk m⟩ :=
      (hfq_obj u).symm.trans (h1.trans (h2.trans hfx))
    cases h3; rfl
  · intro u₁ u₂ hu
    let y₁ := (pointwiseToQuotientStack H).obj ⟨V, u₁⟩
    let y₂ := (pointwiseToQuotientStack H).obj ⟨V, u₂⟩
    let x₁ : 𝒳.val.val.obj := e_H.inverse.obj y₁
    let x₂ : 𝒳.val.val.obj := e_H.inverse.obj y₂
    have hx₁ : 𝒳.val.val.p.obj x₁ = V := Functor.congr_obj e_H.inverse.w y₁
    have hx₂ : 𝒳.val.val.p.obj x₂ = V := Functor.congr_obj e_H.inverse.w y₂
    have hfx : f_B.hom.hom.obj x₁ = f_B.hom.hom.obj x₂ := by
      change f_q.obj y₁ = f_q.obj y₂
      rw [hfq_obj u₁, hfq_obj u₂, hu]
    obtain ⟨α, hα⟩ := exists_isHomLift_id_of_universalHomeomorphism_algebraicSpace f_B hUH k V eV
      x₁ x₂ hx₁ hx₂ hfx
    let m : y₁ ⟶ y₂ :=
      e_H.counitIso.inv.toNatTrans.app y₁ ≫ e_H.functor.toFunctor.map α ≫
        e_H.counitIso.hom.toNatTrans.app y₂
    have hm : (quotientStack H).p.IsHomLift (𝟙 V) m := by
      have : 𝒳.val.val.p.IsHomLift (𝟙 V) α := hα
      have h1 : (quotientStack H).p.IsHomLift (𝟙 V) (e_H.counitIso.inv.toNatTrans.app y₁) :=
        e_H.counitIso.inv.isHomLift rfl
      have h2 : (quotientStack H).p.IsHomLift (𝟙 V) (e_H.functor.toFunctor.map α) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq e_H.functor.w (𝟙 V) α
      have h3 : (quotientStack H).p.IsHomLift (𝟙 V) (e_H.counitIso.hom.toNatTrans.app y₂) :=
        e_H.counitIso.hom.isHomLift rfl
      have h23 : (quotientStack H).p.IsHomLift (𝟙 V ≫ 𝟙 V)
          (e_H.functor.toFunctor.map α ≫ e_H.counitIso.hom.toNatTrans.app y₂) :=
        @IsHomLift.comp _ _ _ _ (quotientStack H).p _ _ _ _ _ _ (𝟙 V) (𝟙 V) _ _ h2 h3
      rw [Category.id_comp] at h23
      have h123 : (quotientStack H).p.IsHomLift (𝟙 V ≫ 𝟙 V) m :=
        @IsHomLift.comp _ _ _ _ (quotientStack H).p _ _ _ _ _ _ (𝟙 V) (𝟙 V) _ _ h1 h23
      rwa [Category.id_comp] at h123
    obtain ⟨arr, -⟩ := exists_evaluationArrow H V u₁ u₂ m hm
    let pg := (H.pointwiseGroupoid (op V)).some
    let r_sub := (pg.arrowEquiv u₁ u₂) arr
    exact ⟨r_sub.val, r_sub.property.1, r_sub.property.2⟩

/-- Specialize `keelMori_quotient_init_of_groupoid` + `keelMori_quotient_pts_of_groupoid` to
`G.realization B hS hU hR hP` (avoiding unfolding `G.realization` during `isDefEq`). -/
public theorem keelMori_quotient_of_realization
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (G : Stacks.Groupoids.GroupoidScheme S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP : B.Contains (pullback G.source G.target).left)
    [Etale G.source.left] [Etale G.target.left]
    {C : KeelMoriCover B S hS
      (smallAlgebraicQuotientStack.{u, u} (G.realization B hS hU hR hP)
        (Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
          B hS hU hR hP))}
    (hC : C.IsSmall)
    (hUH : UniversalHomeomorphism B S hS (KeelMoriCover.moduliMap hC))
    (hu : IsUniformCategoricalModuliSpace B S hS (KeelMoriCover.Msp' hC)
      (KeelMoriCover.moduliMap hC).hom) :
    let U_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU
    let R_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hR
    let s_B : R_B ⟶ U_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source
    let t_B : R_B ⟶ U_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.target
    ∃ φ : yoneda.obj U_B ⟶ KeelMoriCover.Mq hC,
      yoneda.map t_B ≫ φ = yoneda.map s_B ≫ φ ∧
      (∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (ψ : yoneda.obj U_B ⟶ W.obj),
        yoneda.map t_B ≫ ψ = yoneda.map s_B ≫ ψ →
        ∃! χ : KeelMoriCover.Mq hC ⟶ W.obj, φ ≫ χ = ψ) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
        (_eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V ≅ Spec (.of k)),
        (∀ m : (KeelMoriCover.Mq hC).obj (op V), ∃ u : V ⟶ U_B, φ.app (op V) u = m) ∧
        (∀ u₁ u₂ : V ⟶ U_B, φ.app (op V) u₁ = φ.app (op V) u₂ →
          ∃ r : V ⟶ R_B, r ≫ t_B = u₁ ∧ r ≫ s_B = u₂)) := by
  intro U_B R_B s_B t_B
  let H := G.realization B hS hU hR hP
  let hH := Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
    B hS hU hR hP
  let M_B := KeelMoriCover.Msp' hC
  let f_B := KeelMoriCover.moduliMap hC
  let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
    BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom
  let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
  obtain ⟨hinv, hinit⟩ := keelMori_quotient_init_of_groupoid B hS H hH M_B f_B hu
  have hpts := keelMori_quotient_pts_of_groupoid B hS H hH M_B f_B hUH
  have ht : H.target.hom = yoneda.map t_B :=
    Stacks.Groupoids.GroupoidScheme.realization_target G B hS hU hR hP
  have hs : H.source.hom = yoneda.map s_B :=
    Stacks.Groupoids.GroupoidScheme.realization_source G B hS hU hR hP
  refine ⟨φ, by rw [← ht, ← hs]; exact hinv,
    fun W ψ hψ => hinit W ψ (by rw [ht, hs]; exact hψ),
    fun k _ _ V eV => ?_⟩
  obtain ⟨hsurj, horb⟩ := hpts k V eV
  refine ⟨hsurj, fun u₁ u₂ hu => ?_⟩
  obtain ⟨r_inv, hr_s, hr_t⟩ := horb u₁ u₂ hu
  let r_inv' : V ⟶ R_B := r_inv
  have hr_s' : r_inv' ≫ s_B = u₁ := by
    rw [hs] at hr_s; exact hr_s
  have hr_t' : r_inv' ≫ t_B = u₂ := by
    rw [ht] at hr_t; exact hr_t
  let inv_B : R_B ⟶ R_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hR G.inverse
  refine ⟨r_inv' ≫ inv_B, ?_, ?_⟩
  · have hinv_t : inv_B ≫ t_B = s_B := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
      rw [Functor.map_comp]
      exact congrArg Over.Hom.left G.target_inverse)
    rw [Category.assoc, hinv_t, hr_s']
  · have hinv_s : inv_B ≫ s_B = t_B := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
      rw [Functor.map_comp]
      exact congrArg Over.Hom.left G.source_inverse)
    rw [Category.assoc, hinv_s, hr_t']


end HodgeAtoms.Stack.StacksKeelMoriBridge
