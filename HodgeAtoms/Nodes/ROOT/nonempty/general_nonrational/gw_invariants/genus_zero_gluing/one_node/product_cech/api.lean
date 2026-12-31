module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.cechDerivedPullbackToDm
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
/-- The pullback to `X` through the Čech nerve of `B` is the direct image of the pullback on Čech nerves, and
descending the first map of the cotangent sequence is taking its direct image. -/
theorem exists_cechDerivedPullbackToDm_iso {X B : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (P : RelativeDmCotangentPresentation g)
    {V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}} (f : representedSmoothCech B hB P.base ⟶ V) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
    ∃ u : (unboundedTotalDirectImage ε).obj
          ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB P))).obj
            (ringedToposCotangentComplex.{1} (Ringed f))) ≅
        (cechDerivedPullbackToDm hX hB P).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed f).structureMap)),
      u.hom ≫ descendFromCechPullback hX hB P (cechCompositeCotangentMap f (presentationCechMap hX hB P)) =
        (unboundedTotalDirectImage ε).map
          (cechCompositeCotangentMap f (presentationCechMap hX hB P)) :=
  ⟨Iso.refl _, Category.id_comp _⟩

/-- Auxiliary: the two Čech source maps from `G.source` to `A.source` agree when the
underlying scheme maps agree. -/
@[blueprint "HodgeAtoms.Stack.productCechSourceMaps_agree"]
theorem productCechSourceMaps_agree {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))}
    {π : StackInGroupoids.Hom B D} {v : StackInGroupoids.Hom B (schemeStack Y)}
    {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (_ : T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m) :
    presentationCechMap hX hB G ≫
        smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em =
      (relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
          (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).symm)
          F.source G.source T.chartComparison.sourceMap T.chartComparison.sourceComm) ≫
        (relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
          t t ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t).symm)
          A.source F.source I.sourceMap I.sourceComm) := by
    let s1 : SchemeMap (G.chartMap ≫ m) ≅ SchemeMap G.chartMap ≫ SchemeMap m :=
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom (yoneda.map_comp G.chartMap m)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map G.chartMap) (yoneda.map m)
    let r₁ : SchemeMap (G.chartMap ≫ m) ≫ A.source.map ≅ G.source.map ≫ (p ≫ v) :=
      (((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s1 A.source.map).trans
        (Bicategory.associator (B := SchPseudofunctor.{0}) (SchemeMap G.chartMap)
          (SchemeMap m) A.source.map)).trans
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (SchemeMap G.chartMap)
          em)).trans
        (Bicategory.associator (B := SchPseudofunctor.{0}) (SchemeMap G.chartMap)
          G.base.map v).symm).trans
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) G.chartComm v)).trans
        (Bicategory.associator (B := SchPseudofunctor.{0}) G.source.map p v)
    set S1 := relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
      (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
      (p ≫ v) (p ≫ v)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p ≫ v)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p ≫ v)).symm)
      A.source G.source (G.chartMap ≫ m) r₁ with hS1def
    have hpaste1 : presentationCechMap hX hB G ≫
        smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em = S1 :=
      (relativeCechAtlasSource_paste (SDM Y).isAlgebraicStack hB hX.isAlgebraicStack
        v p A.source G.base G.source em G.chartComm r₁ s1 rfl).symm
    let s2 : SchemeMap (T.chartComparison.sourceMap ≫ I.sourceMap) ≅
        SchemeMap T.chartComparison.sourceMap ≫ SchemeMap I.sourceMap :=
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map_comp T.chartComparison.sourceMap I.sourceMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map T.chartComparison.sourceMap) (yoneda.map I.sourceMap)
    let r₂ : SchemeMap (T.chartComparison.sourceMap ≫ I.sourceMap) ≫ A.source.map ≅
        G.source.map ≫ ((𝟙 X.toSchPseudofunctor) ≫ t) :=
      (((((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s2 A.source.map).trans
        (Bicategory.associator (B := SchPseudofunctor.{0})
          (SchemeMap T.chartComparison.sourceMap)
          (SchemeMap I.sourceMap) A.source.map)).trans
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          (SchemeMap T.chartComparison.sourceMap)
          I.sourceComm)).trans
        (Bicategory.associator (B := SchPseudofunctor.{0})
          (SchemeMap T.chartComparison.sourceMap) F.source.map
          t).symm).trans
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          T.chartComparison.sourceComm t)).trans
        (Bicategory.associator (B := SchPseudofunctor.{0}) G.source.map
          (𝟙 X.toSchPseudofunctor) t)
    set S2 := relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
      (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
      ((𝟙 X.toSchPseudofunctor) ≫ t) ((𝟙 X.toSchPseudofunctor) ≫ t)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0})
          ((𝟙 X.toSchPseudofunctor) ≫ t)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0})
          ((𝟙 X.toSchPseudofunctor) ≫ t)).symm)
      A.source G.source (T.chartComparison.sourceMap ≫ I.sourceMap) r₂ with hS2def
    set Jmap := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).symm)
      F.source G.source T.chartComparison.sourceMap T.chartComparison.sourceComm with hJmapdef
    set Imap := relativeCechSquareSourceMap (SDM Y).isAlgebraicStack hX.isAlgebraicStack
      (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
      t t ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t).symm)
      A.source F.source I.sourceMap I.sourceComm with hImapdef
    have hpaste2 : Jmap ≫ Imap = S2 :=
      (relativeCechAtlasSource_paste (SDM Y).isAlgebraicStack hX.isAlgebraicStack
        hX.isAlgebraicStack
        t (𝟙 X.toSchPseudofunctor) A.source F.source G.source I.sourceComm
        T.chartComparison.sourceComm r₂ s2 rfl).symm
    have hmid : S1 = S2 := by
      have hSeq : T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m := by
        assumption
      let cell₁ : (p ≫ v) ≫ 𝟙 (schemeStack Y).toSchPseudofunctor ≅
          𝟙 X.toSchPseudofunctor ≫ (p ≫ v) :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p ≫ v)).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p ≫ v)).symm
      let cell₂ : ((𝟙 X.toSchPseudofunctor) ≫ t) ≫ 𝟙 (schemeStack Y).toSchPseudofunctor ≅
          𝟙 X.toSchPseudofunctor ≫ ((𝟙 X.toSchPseudofunctor) ≫ t) :=
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
            ((𝟙 X.toSchPseudofunctor) ≫ t)).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{0})
            ((𝟙 X.toSchPseudofunctor) ≫ t)).symm
      obtain ⟨_, v1⟩ :=
        relativeCechSquareSourceMap_hasPoints (SDM Y).isAlgebraicStack hX.isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
          (p ≫ v) (p ≫ v) cell₁ A.source G.source (G.chartMap ≫ m) r₁
      obtain ⟨_, v2⟩ :=
        relativeCechSquareSourceMap_hasPoints (SDM Y).isAlgebraicStack hX.isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) (stackIdentity_isRepresentable X)
          ((𝟙 X.toSchPseudofunctor) ≫ t) ((𝟙 X.toSchPseudofunctor) ≫ t) cell₂
          A.source G.source (T.chartComparison.sourceMap ≫ I.sourceMap) r₂
      rw [relativeCechSquareHasPoints_iff] at v1 v2
      apply NatTrans.ext
      funext n
      apply ObjectProperty.hom_ext
      ext W x
      let MA := (relativeCechAlgebraicSpaceModels (SDM Y).isAlgebraicStack
        (𝟙 (schemeStack Y).toSchPseudofunctor)
        (stackIdentity_isRepresentable (schemeStack Y)) A.source n).1.2
      let MG := (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) G.source n).1.2
      let J := Fin (n.unop.len + 1)
      let z := (MG.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
      let x1 := (S1.app n).hom.app W x
      let x2 := (S2.app n).hom.app W x
      have h1Iso : (MA.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x1⟩⟩ ≅
          relativeCechSquarePoint.{1, 0, 0, 1} cell₁ r₁ J ⟨W⟩ z := ((v1 n W).1 x).some
      have h2Iso : (MA.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x2⟩⟩ ≅
          relativeCechSquarePoint.{1, 0, 0, 1} cell₂ r₂ J ⟨W⟩ z := ((v2 n W).1 x).some
      have hsnd : ∀ i, ((SchemeMap (G.chartMap ≫ m)).app ⟨W⟩).toFunctor.obj (z.snd i) ≅
          ((SchemeMap (T.chartComparison.sourceMap ≫ I.sourceMap)).app ⟨W⟩).toFunctor.obj
            (z.snd i) :=
        fun i => eqToIso (congrArg
          (fun k => ((SchemeMap k).app ⟨W⟩).toFunctor.obj (z.snd i)) hSeq.symm)
      have hpt : relativeCechSquarePoint.{1, 0, 0, 1} cell₁ r₁ J ⟨W⟩ z ≅
          relativeCechSquarePoint.{1, 0, 0, 1} cell₂ r₂ J ⟨W⟩ z := by
        simp only [relativeCechSquarePoint_eq]
        let i0 : J := ⟨0, Nat.succ_pos _⟩
        have heb1 : ∀ i, ((p ≫ v : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor).app ⟨W⟩).toFunctor.obj z.fst ≅
            (A.source.map.app ⟨W⟩).toFunctor.obj
              (((SchemeMap (G.chartMap ≫ m)).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
          fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₁ ⟨W⟩)).app z.fst ≪≫
            ((p ≫ v : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor).app ⟨W⟩).toFunctor.mapIso
              ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
                congrFun z.iso.inv_hom_id i⟩ ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r₁ ⟨W⟩)).app (z.snd i)).symm
        have heb2 : ∀ i, (((𝟙 X.toSchPseudofunctor) ≫ t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor).app ⟨W⟩).toFunctor.obj z.fst ≅
            (A.source.map.app ⟨W⟩).toFunctor.obj
              (((SchemeMap (T.chartComparison.sourceMap ≫ I.sourceMap)).app ⟨W⟩).toFunctor.obj (z.snd i)) :=
          fun i => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell₂ ⟨W⟩)).app z.fst ≪≫
            (((𝟙 X.toSchPseudofunctor) ≫ t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor).app ⟨W⟩).toFunctor.mapIso
              ⟨z.iso.hom i, z.iso.inv i, congrFun z.iso.hom_inv_id i,
                congrFun z.iso.inv_hom_id i⟩ ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r₂ ⟨W⟩)).app (z.snd i)).symm
        refine CategoricalPullback.mkIso
          (heb1 i0 ≪≫ (A.source.map.app ⟨W⟩).toFunctor.mapIso (hsnd i0) ≪≫ (heb2 i0).symm)
          ⟨fun i => (hsnd i).hom, fun i => (hsnd i).inv,
           funext fun i => (hsnd i).hom_inv_id, funext fun i => (hsnd i).inv_hom_id⟩ ?_
        funext i
        exact HodgeAtoms.schemeStack_hom_subsingleton _ _ _
      let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp MA.counit ⟨W⟩)
      exact hom_eq (relativeCechAlgebraicSpaceModels (SDM Y).isAlgebraicStack
          (𝟙 (schemeStack Y).toSchPseudofunctor)
          (stackIdentity_isRepresentable (schemeStack Y)) A.source n).1.1.obj
        (T := W.unop)
        (((counit.app ⟨⟨x1⟩⟩).symm ≪≫
          (MA.hom.app ⟨W⟩).toFunctor.mapIso (h1Iso ≪≫ hpt ≪≫ h2Iso.symm) ≪≫
          counit.app ⟨⟨x2⟩⟩).hom)
    exact hpaste1.trans (hmid.trans hpaste2.symm)



/-- Auxiliary: the composite Čech cotangent map of the chart comparison is the identity
comparison followed by its descended cotangent map. -/
@[blueprint "HodgeAtoms.Stack.productCechDmCotangent_descended"]
theorem productCechDmCotangent_descended {X B D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {π : StackInGroupoids.Hom B D} {p : StackInGroupoids.Hom X B}
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F) :
    dmCotangentToCechComposite hX hB hD G F T.chartComparison =
      (dmDerivedPullbackIdentityIso X hX).inv.app (F.cotangentObject hX hD) ≫
        ringedToposCotangentDescendedMap
          (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) F.source hX)
          (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) G.source hX)
          (inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX)
          (Ringed (relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
            (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 X.toSchPseudofunctor)).symm)
            F.source G.source T.chartComparison.sourceMap T.chartComparison.sourceComm))
          (RingedToposMorphism.id _)
          (Ringed (presentationCechMap hX hD F))
          ((Ringed (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap
              T.chartComparison.baseComm)).comp (Ringed (presentationCechMap hX hB G)))
          (T.chartComparison.totalSquares hX hX hD hB).2.choose_spec.choose_spec.choose
          ((T.chartComparison.totalSquares hX hX hD hB).1.choose_spec.choose.trans
            (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) := by
  unfold dmCotangentToCechComposite
  congr 1




end HodgeAtoms.Stack
