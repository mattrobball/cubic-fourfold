module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_kunneth_global
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_proj_space
public import TauCeti.Topology.Category.TopCat.Trivialization
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.ProjectiveBundleLocalTrivial
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- Lifting a complex point of `X` whose underlying point lies in an open subscheme `U ⊆ X`
to a complex point of `U`. -/
private def openPointLift (X : Over (Spec (CommRingCat.of ℂ))) (U : X.left.Opens)
    (y : ComplexPoint X) (hy : y.underlying ∈ U) :
    ComplexPoint (ComplexPoint.openScheme X U) := by
  have : IsOpenImmersion U.ι := AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι U
  have hrange : Set.range y.left.base ⊆ Set.range U.ι.base := fun w hw => by
    obtain ⟨pt, rfl⟩ := hw
    have hpt : pt = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := Spec ↧ℂ) _ _
    subst hpt
    rw [Scheme.Opens.range_ι]
    exact hy
  exact Over.homMk (IsOpenImmersion.lift U.ι y.left hrange) (by
    change IsOpenImmersion.lift U.ι y.left hrange ≫ U.ι ≫ X.hom = (Over.mk (𝟙 (Spec ↧ℂ))).hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w y])

/-- Pushing `openPointLift` forward along the open inclusion recovers the original point. -/
private theorem openPointLift_map (X : Over (Spec (CommRingCat.of ℂ))) (U : X.left.Opens)
    (y : ComplexPoint X) (hy : y.underlying ∈ U) :
    Point.map (ComplexPoint.openInclusion X U) (openPointLift X U y hy) = y := by
  have : IsOpenImmersion U.ι := AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι U
  exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Local topological trivialization of the complex-points projective bundle
`ℙ(E)(ℂ) → X(ℂ)` around any point `x ∈ X(ℂ)`, with fibre inclusions realized algebraically
as morphisms `ℙ^r_ℂ ⟶ ℙ(E)` pulling back `𝒪_{ℙ(E)}(1)` to `𝒪_{ℙ^r}(1)`. -/
theorem bettiBundleTrivializationAt (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (E : X.obj.left.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank E (r + 1)]
    (x : bettiSpace X) :
    have := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (r + 1)
    let P := SmoothProjectiveScheme.bundle X E r
    let π : P ⟶ X := SmoothProjectiveScheme.bundleProj X E r
    let pTop : bettiSpace P ⟶ bettiSpace X := bettiMap π
    let Pr := Stacks.WeilDeRham.projectiveSpace ℂ r
    let hTw_ag := Stacks.Chow.isInvertible_bundleTwist E
    ∃ t : Bundle.Trivialization (bettiSpace Pr) pTop, x ∈ t.baseSet ∧
      ∀ y (hy : y ∈ t.baseSet),
        ∃ fy : Pr ⟶ P,
          t.fiberInclusion hy = bettiMap fy ∧
          Stacks.SheafOfModules.pullbackPicardHom fy.hom.left
            (Stacks.WeilCohomology.picardClassOf P.obj.left (Stacks.Chow.bundleTwist E) hTw_ag) =
          Stacks.WeilCohomology.picardClassOf Pr.obj.left
            (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r)
            (Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r) := by
  classical
  have := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (r + 1)
  let P := SmoothProjectiveScheme.bundle X E r
  let π : P ⟶ X := SmoothProjectiveScheme.bundleProj X E r
  let pTop : bettiSpace P ⟶ bettiSpace X := bettiMap π
  let Pr := Stacks.WeilDeRham.projectiveSpace ℂ r
  let F : TopCat.{0} := bettiSpace Pr
  obtain ⟨U, hxU, hU⟩ := Stacks.ProjectiveBundle.exists_restrict_free E (r + 1) x.underlying
  obtain ⟨pr₁, hpb, htwist⟩ :=
    Stacks.HodgeWeil.exists_isPullback_bundleProj_restrict X.obj.hom E r U hU U le_rfl
  let PU := (Stacks.Chow.bundleProj E ⁻¹ᵁ U).toScheme
  let PUOver : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk ((Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom)
  let UOver : Over (Spec (CommRingCat.of ℂ)) := ComplexPoint.openScheme X.obj U
  let pr₁Over : PUOver ⟶ Pr.obj := Over.homMk pr₁ (by
    change pr₁ ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r =
      (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E ≫ X.obj.hom
    rw [hpb.w, morphismRestrict_ι_assoc])
  let πUOver : PUOver ⟶ UOver := Over.homMk (Stacks.Chow.bundleProj E ∣_ U) (by
    change (Stacks.Chow.bundleProj E ∣_ U) ≫ U.ι ≫ X.obj.hom =
      (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E ≫ X.obj.hom
    exact morphismRestrict_ι_assoc (Stacks.Chow.bundleProj E) U X.obj.hom)
  let ιU : PUOver ⟶ P.obj := Over.homMk (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι rfl
  let liftPairLeft : ComplexPoint UOver → ComplexPoint Pr.obj → (Spec ↧ℂ ⟶ PU) :=
    fun y z => hpb.lift z.left y.left ((Over.w z).trans (Over.w y).symm)
  have hliftPairLeft_fst : ∀ y z, liftPairLeft y z ≫ pr₁ = z.left :=
    fun y z => hpb.lift_fst _ _ _
  have hliftPairLeft_snd : ∀ y z, liftPairLeft y z ≫ (Stacks.Chow.bundleProj E ∣_ U) = y.left :=
    fun y z => hpb.lift_snd _ _ _
  let liftPair : ComplexPoint UOver × ComplexPoint Pr.obj → ComplexPoint PUOver :=
    fun p => Over.homMk (liftPairLeft p.1 p.2) (by
      change liftPairLeft p.1 p.2 ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom =
        (Over.mk (𝟙 (Spec ↧ℂ))).hom
      have h1 : (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom =
          (Stacks.Chow.bundleProj E ∣_ U) ≫ U.ι ≫ X.obj.hom :=
        (morphismRestrict_ι_assoc (Stacks.Chow.bundleProj E) U X.obj.hom).symm
      rw [h1, ← Category.assoc, hliftPairLeft_snd p.1 p.2]
      exact Over.w p.1)
  let toPair : ComplexPoint PUOver → ComplexPoint UOver × ComplexPoint Pr.obj :=
    fun w => (Point.map πUOver w, Point.map pr₁Over w)
  have htoPair_inv : Function.LeftInverse liftPair toPair := fun w => by
    apply Over.OverMorphism.ext
    apply hpb.hom_ext
    · change hpb.lift (w.left ≫ pr₁) (w.left ≫ (Stacks.Chow.bundleProj E ∣_ U)) _ ≫ pr₁ =
        w.left ≫ pr₁
      exact hpb.lift_fst _ _ _
    · change hpb.lift (w.left ≫ pr₁) (w.left ≫ (Stacks.Chow.bundleProj E ∣_ U)) _ ≫
        (Stacks.Chow.bundleProj E ∣_ U) = w.left ≫ (Stacks.Chow.bundleProj E ∣_ U)
      exact hpb.lift_snd _ _ _
  have hliftPair_inv : Function.RightInverse liftPair toPair := fun ⟨y, z⟩ => by
    refine Prod.ext (Over.OverMorphism.ext ?_) (Over.OverMorphism.ext ?_)
    · change hpb.lift z.left y.left _ ≫ (Stacks.Chow.bundleProj E ∣_ U) = y.left
      exact hpb.lift_snd _ _ _
    · change hpb.lift z.left y.left _ ≫ pr₁ = z.left
      exact hpb.lift_fst _ _ _
  have htoPair_cont : Continuous toPair :=
    (Point.continuous_map πUOver).prodMk (Point.continuous_map pr₁Over)
  have hliftPair_cont : Continuous liftPair := by
    obtain ⟨eProd, hfstP, hsndP⟩ := bettiProdHomeo Pr X
    let V : (Limits.pullback Pr.obj.hom X.obj.hom).Opens := pullback.snd Pr.obj.hom X.obj.hom ⁻¹ᵁ U
    let ProdSch : Over (Spec (CommRingCat.of ℂ)) := (SmoothProjectiveScheme.prod Pr X).obj
    let VOver : Over (Spec (CommRingCat.of ℂ)) := ComplexPoint.openScheme ProdSch V
    have hOpenV : Topology.IsOpenEmbedding (Point.map (ComplexPoint.openInclusion ProdSch V)) :=
      ComplexPoint.isOpenEmbedding_map_open ProdSch V
    let fromV : V.toScheme ⟶ PU :=
      hpb.lift (V.ι ≫ pullback.fst Pr.obj.hom X.obj.hom)
        (pullback.snd Pr.obj.hom X.obj.hom ∣_ U) (by
          change (V.ι ≫ pullback.fst Pr.obj.hom X.obj.hom) ≫ Pr.obj.hom =
            (pullback.snd Pr.obj.hom X.obj.hom ∣_ U) ≫ U.ι ≫ X.obj.hom
          rw [Category.assoc, pullback.condition,
            ← morphismRestrict_ι_assoc (pullback.snd Pr.obj.hom X.obj.hom) U X.obj.hom])
    let fromVOver : VOver ⟶ PUOver := Over.homMk fromV (by
      change fromV ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom = V.ι ≫ ProdSch.hom
      have h1 : (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom = pr₁ ≫ Pr.obj.hom := by
        change (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E ≫ X.obj.hom =
          pr₁ ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r
        rw [hpb.w, morphismRestrict_ι_assoc]
      have hfrom_fst : fromV ≫ pr₁ = V.ι ≫ pullback.fst Pr.obj.hom X.obj.hom :=
        hpb.lift_fst _ _ _
      rw [h1, show fromV ≫ pr₁ ≫ Pr.obj.hom = (fromV ≫ pr₁) ≫ Pr.obj.hom from
        (Category.assoc _ _ _).symm, hfrom_fst]
      exact Category.assoc _ _ _)
    let liftV : ComplexPoint UOver × ComplexPoint Pr.obj → ComplexPoint VOver := fun p =>
      let q := eProd.symm (p.2, Point.map (ComplexPoint.openInclusion X.obj U) p.1)
      have hq : q.underlying ∈ V := by
        change (pullback.snd Pr.obj.hom X.obj.hom).base q.underlying ∈ U
        have hq2 : Point.map (SmoothProjectiveScheme.snd Pr X).hom q =
            Point.map (ComplexPoint.openInclusion X.obj U) p.1 := by
          have := congrArg Prod.snd (eProd.apply_symm_apply
            (p.2, Point.map (ComplexPoint.openInclusion X.obj U) p.1))
          rwa [hsndP] at this
        have hu := congrArg Point.underlying hq2
        change (pullback.snd Pr.obj.hom X.obj.hom).base q.underlying = U.ι.base p.1.underlying at hu
        rw [hu]
        show U.ι.base p.1.underlying ∈ (U : Set _)
        rw [← Scheme.Opens.range_ι]
        exact ⟨p.1.underlying, rfl⟩
      openPointLift ProdSch V q hq
    have hliftV_cont : Continuous liftV := by
      rw [hOpenV.isEmbedding.continuous_iff]
      have hcomp : Point.map (ComplexPoint.openInclusion ProdSch V) ∘ liftV =
          fun p => eProd.symm (p.2, Point.map (ComplexPoint.openInclusion X.obj U) p.1) := by
        funext p
        exact openPointLift_map ProdSch V _ _
      rw [hcomp]
      exact eProd.symm.continuous.comp
        (continuous_snd.prodMk ((Point.continuous_map _).comp continuous_fst))
    have hfac : liftPair = Point.map fromVOver ∘ liftV := by
      funext ⟨y, z⟩
      apply Over.OverMorphism.ext
      apply hpb.hom_ext
      · change liftPairLeft y z ≫ pr₁ = ((liftV (y, z)).left ≫ fromV) ≫ pr₁
        rw [hliftPairLeft_fst,
          show ((liftV (y, z)).left ≫ fromV) ≫ pr₁ = (liftV (y, z)).left ≫ (fromV ≫ pr₁) from
            Category.assoc _ _ _,
          show (liftV (y, z)).left ≫ (fromV ≫ pr₁) =
            (liftV (y, z)).left ≫ (V.ι ≫ pullback.fst Pr.obj.hom X.obj.hom) from
            congrArg ((liftV (y, z)).left ≫ ·) (hpb.lift_fst _ _ _)]
        have h1 : (liftV (y, z)).left ≫ V.ι =
            (eProd.symm (z, Point.map (ComplexPoint.openInclusion X.obj U) y)).left :=
          congrArg Over.Hom.left (openPointLift_map ProdSch V _ _)
        rw [show (liftV (y, z)).left ≫ V.ι ≫ pullback.fst Pr.obj.hom X.obj.hom =
            ((liftV (y, z)).left ≫ V.ι) ≫ pullback.fst Pr.obj.hom X.obj.hom from
            (Category.assoc _ _ _).symm, h1]
        have hq1 : Point.map (SmoothProjectiveScheme.fst Pr X).hom
            (eProd.symm (z, Point.map (ComplexPoint.openInclusion X.obj U) y)) = z := by
          have := congrArg Prod.fst (eProd.apply_symm_apply
            (z, Point.map (ComplexPoint.openInclusion X.obj U) y))
          rwa [hfstP] at this
        exact (congrArg Over.Hom.left hq1).symm
      · change liftPairLeft y z ≫ (Stacks.Chow.bundleProj E ∣_ U) =
          ((liftV (y, z)).left ≫ fromV) ≫ (Stacks.Chow.bundleProj E ∣_ U)
        rw [hliftPairLeft_snd,
          show ((liftV (y, z)).left ≫ fromV) ≫ (Stacks.Chow.bundleProj E ∣_ U) =
            (liftV (y, z)).left ≫ (fromV ≫ (Stacks.Chow.bundleProj E ∣_ U)) from
            Category.assoc _ _ _,
          show (liftV (y, z)).left ≫ (fromV ≫ (Stacks.Chow.bundleProj E ∣_ U)) =
            (liftV (y, z)).left ≫ (pullback.snd Pr.obj.hom X.obj.hom ∣_ U) from
            congrArg ((liftV (y, z)).left ≫ ·) (hpb.lift_snd _ _ _)]
        have : IsOpenImmersion U.ι := AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι U
        apply (cancel_mono U.ι).1
        rw [show ((liftV (y, z)).left ≫ (pullback.snd Pr.obj.hom X.obj.hom ∣_ U)) ≫ U.ι =
            (liftV (y, z)).left ≫ ((pullback.snd Pr.obj.hom X.obj.hom ∣_ U) ≫ U.ι) from
            Category.assoc _ _ _,
          show (liftV (y, z)).left ≫ ((pullback.snd Pr.obj.hom X.obj.hom ∣_ U) ≫ U.ι) =
            (liftV (y, z)).left ≫ (V.ι ≫ pullback.snd Pr.obj.hom X.obj.hom) from
            congrArg ((liftV (y, z)).left ≫ ·)
              (morphismRestrict_ι (pullback.snd Pr.obj.hom X.obj.hom) U)]
        have h1 : (liftV (y, z)).left ≫ V.ι =
            (eProd.symm (z, Point.map (ComplexPoint.openInclusion X.obj U) y)).left :=
          congrArg Over.Hom.left (openPointLift_map ProdSch V _ _)
        rw [show (liftV (y, z)).left ≫ V.ι ≫ pullback.snd Pr.obj.hom X.obj.hom =
            ((liftV (y, z)).left ≫ V.ι) ≫ pullback.snd Pr.obj.hom X.obj.hom from
            (Category.assoc _ _ _).symm, h1]
        have hq2 : Point.map (SmoothProjectiveScheme.snd Pr X).hom
            (eProd.symm (z, Point.map (ComplexPoint.openInclusion X.obj U) y)) =
            Point.map (ComplexPoint.openInclusion X.obj U) y := by
          have := congrArg Prod.snd (eProd.apply_symm_apply
            (z, Point.map (ComplexPoint.openInclusion X.obj U) y))
          rwa [hsndP] at this
        exact (congrArg Over.Hom.left hq2).symm
    rw [hfac]
    exact (Point.continuous_map fromVOver).comp hliftV_cont
  let W : P.obj.left.Opens := Stacks.Chow.bundleProj E ⁻¹ᵁ U
  let hOpenU := ComplexPoint.isOpenEmbedding_map_open X.obj U
  let hOpenPU := ComplexPoint.isOpenEmbedding_map_open P.obj W
  have hOpenSetU : IsOpen (Point.overOpen (X := X.obj) U) :=
    U.isOpen.preimage (ComplexPoint.continuous_underlying_to_zariski X.obj)
  have hOpenSetPU : IsOpen (Point.overOpen (X := P.obj) W) :=
    W.isOpen.preimage (ComplexPoint.continuous_underlying_to_zariski P.obj)
  let liftU : ComplexPoint X.obj → ComplexPoint UOver := fun y =>
    if hy : y ∈ Point.overOpen U then openPointLift X.obj U y hy
    else openPointLift X.obj U x hxU
  let cpBase : TauCeti.ComplexProjectiveSpace r :=
    TauCeti.ComplexProjectiveSpace.mk r ⟨EuclideanSpace.single (0 : Fin (r + 1)) (1 : ℂ), by simp⟩
  let liftPU : ComplexPoint P.obj → ComplexPoint PUOver := fun w =>
    if hw : w ∈ Point.overOpen (X := P.obj) W then openPointLift P.obj W w hw
    else liftPair (liftU x, (projectiveSpace_homeo_CP r).some.symm cpBase)
  have hliftU_map : ∀ y (hy : y ∈ Point.overOpen U),
      Point.map (ComplexPoint.openInclusion X.obj U) (liftU y) = y := fun y hy => by
    dsimp only [liftU]
    rw [dite_eq_left_of_eq_true (eq_true hy)]
    exact openPointLift_map X.obj U y hy
  have hliftPU_map : ∀ w (hw : w ∈ Point.overOpen (X := P.obj) W),
      Point.map ιU (liftPU w) = w := fun w hw => by
    have hval : liftPU w = openPointLift P.obj W w hw := by
      dsimp only [liftPU]
      exact dite_eq_left hw
    rw [hval]
    exact openPointLift_map P.obj W w hw
  have hmap_liftPU : ∀ w : ComplexPoint PUOver,
      liftPU (Point.map ιU w) = w := fun w => by
    have hw : Point.map ιU w ∈ Point.overOpen (X := P.obj) W := by
      show W.ι.base w.underlying ∈ (W : Set _)
      rw [← Scheme.Opens.range_ι]
      exact ⟨w.underlying, rfl⟩
    apply hOpenPU.injective
    exact hliftPU_map _ hw
  have hliftU_cont : ContinuousOn liftU (Point.overOpen U) := by
    have heq : Set.EqOn (Point.map (ComplexPoint.openInclusion X.obj U) ∘ liftU) id
        (Point.overOpen U) := fun y hy => hliftU_map y hy
    exact hOpenU.isEmbedding.continuousOn_iff.2 (continuousOn_id.congr heq)
  have hliftPU_cont : ContinuousOn liftPU (Point.overOpen (X := P.obj) W) := by
    have heq : Set.EqOn (Point.map ιU ∘ liftPU) id
        (Point.overOpen (X := P.obj) W) := fun w hw => hliftPU_map w hw
    exact hOpenPU.isEmbedding.continuousOn_iff.2 (continuousOn_id.congr heq)
  let t : Bundle.Trivialization F pTop :=
    { toFun := fun w => (pTop w, (toPair (liftPU w)).2)
      invFun := fun p => Point.map ιU (liftPair (liftU p.1, p.2))
      source := pTop ⁻¹' Point.overOpen U
      target := Point.overOpen U ×ˢ Set.univ
      map_source' := fun w hw => ⟨hw, trivial⟩
      map_target' := fun ⟨y, z⟩ ⟨hy, _⟩ => by
        show pTop (Point.map ιU (liftPair (liftU y, z))) ∈ Point.overOpen U
        have : pTop (Point.map ιU (liftPair (liftU y, z))) = y := by
          have h1 : pTop (Point.map ιU (liftPair (liftU y, z))) =
              Point.map (ComplexPoint.openInclusion X.obj U)
                (Point.map πUOver (liftPair (liftU y, z))) := by
            apply Over.OverMorphism.ext
            change (liftPair (liftU y, z)).left ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫
                Stacks.Chow.bundleProj E =
              (liftPair (liftU y, z)).left ≫ (Stacks.Chow.bundleProj E ∣_ U) ≫ U.ι
            rw [morphismRestrict_ι]
          rw [h1]
          have h2 : Point.map πUOver (liftPair (liftU y, z)) = liftU y :=
            congrArg Prod.fst (hliftPair_inv (liftU y, z))
          rw [h2, hliftU_map y hy]
        rw [this]; exact hy
      left_inv' := fun w hw => by
        have h1 : liftU (pTop w) = Point.map πUOver (liftPU w) := by
          apply hOpenU.injective
          rw [hliftU_map (pTop w) hw]
          have h2 : Point.map (ComplexPoint.openInclusion X.obj U) (Point.map πUOver (liftPU w)) =
              pTop (Point.map ιU (liftPU w)) := by
            apply Over.OverMorphism.ext
            change (liftPU w).left ≫ (Stacks.Chow.bundleProj E ∣_ U) ≫ U.ι =
              (liftPU w).left ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E
            rw [morphismRestrict_ι]
          rw [h2, hliftPU_map w hw]
        rw [h1]
        change Point.map ιU (liftPair (toPair (liftPU w))) = w
        rw [htoPair_inv (liftPU w), hliftPU_map w hw]
      right_inv' := fun ⟨y, z⟩ ⟨hy, _⟩ => by
        have h1 : pTop (Point.map ιU (liftPair (liftU y, z))) = y := by
          have ha : pTop (Point.map ιU (liftPair (liftU y, z))) =
              Point.map (ComplexPoint.openInclusion X.obj U)
                (Point.map πUOver (liftPair (liftU y, z))) := by
            apply Over.OverMorphism.ext
            change _ ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E =
              _ ≫ (Stacks.Chow.bundleProj E ∣_ U) ≫ U.ι
            rw [morphismRestrict_ι]
          rw [ha, show Point.map πUOver (liftPair (liftU y, z)) = liftU y from
            congrArg Prod.fst (hliftPair_inv (liftU y, z)), hliftU_map y hy]
        exact Prod.ext h1 (by
          change (toPair (liftPU (Point.map ιU (liftPair (liftU y, z))))).2 = z
          rw [hmap_liftPU]
          exact congrArg Prod.snd (hliftPair_inv (liftU y, z)))
      open_source := hOpenSetPU
      open_target := hOpenSetU.prod isOpen_univ
      continuousOn_toFun :=
        pTop.hom.continuous.continuousOn.prodMk
          ((continuous_snd.comp htoPair_cont).comp_continuousOn hliftPU_cont)
      continuousOn_invFun :=
        (Point.continuous_map ιU).comp_continuousOn
          (hliftPair_cont.comp_continuousOn
            ((hliftU_cont.comp continuous_fst.continuousOn
              (fun (p : ComplexPoint X.obj × F) (hp : p ∈ Point.overOpen (X := X.obj) U ×ˢ Set.univ) => hp.1)).prodMk
              continuous_snd.continuousOn))
      baseSet := Point.overOpen U
      open_baseSet := hOpenSetU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨t, hxU, fun y hy => ?_⟩
  let sLift : Stacks.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace ℂ r ⟶ PU :=
    hpb.lift (𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace ℂ r))
      (Pr.obj.hom ≫ (liftU y).left) (by
        have h1 : 𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace ℂ r) ≫
            Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r =
            Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r := Category.id_comp _
        have h2 : (Pr.obj.hom ≫ (liftU y).left) ≫ U.ι ≫ X.obj.hom =
            Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r := by
          have hw : (liftU y).left ≫ U.ι ≫ X.obj.hom = 𝟙 (Spec ↧ℂ) := Over.w (liftU y)
          exact (Category.assoc _ _ _).trans
            ((congrArg (Pr.obj.hom ≫ ·) hw).trans (Category.comp_id _))
        exact h1.trans h2.symm)
  have hsLift_fst : sLift ≫ pr₁ =
      𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace ℂ r) :=
    hpb.lift_fst _ _ _
  let fyLeft : Pr.obj.left ⟶ P.obj.left := sLift ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι
  let fy : Pr ⟶ P := SmoothProjectiveScheme.homMk fyLeft (by
    change sLift ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom = Pr.obj.hom
    have h1 : (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ P.obj.hom = pr₁ ≫ Pr.obj.hom := by
      change (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι ≫ Stacks.Chow.bundleProj E ≫ X.obj.hom =
        pr₁ ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r
      rw [hpb.w, morphismRestrict_ι_assoc]
    rw [h1,
      show sLift ≫ pr₁ ≫ Pr.obj.hom = (sLift ≫ pr₁) ≫ Pr.obj.hom from
        (Category.assoc _ _ _).symm, hsLift_fst]
    exact Category.id_comp _)
  refine ⟨fy, ?_, ?_⟩
  · ext z
    rw [Bundle.Trivialization.fiberInclusion_apply]
    change (liftPair (liftU y, z)).left ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι =
      z.left ≫ sLift ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι
    rw [show z.left ≫ sLift ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι =
        (z.left ≫ sLift) ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι from (Category.assoc _ _ _).symm]
    congr 1
    apply hpb.hom_ext
    · change liftPairLeft (liftU y) z ≫ pr₁ = (z.left ≫ sLift) ≫ pr₁
      rw [hliftPairLeft_fst]
      exact (Category.comp_id z.left).symm.trans
        ((congrArg (z.left ≫ ·) hsLift_fst.symm).trans (Category.assoc _ _ _).symm)
    · change liftPairLeft (liftU y) z ≫ (Stacks.Chow.bundleProj E ∣_ U) =
        (z.left ≫ sLift) ≫ (Stacks.Chow.bundleProj E ∣_ U)
      rw [hliftPairLeft_snd]
      have hsLift_snd : sLift ≫ (Stacks.Chow.bundleProj E ∣_ U) = Pr.obj.hom ≫ (liftU y).left :=
        hpb.lift_snd _ _ _
      exact (Category.id_comp (liftU y).left).symm.trans
        ((congrArg (· ≫ (liftU y).left) (Over.w z).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (z.left ≫ ·) hsLift_snd.symm).trans (Category.assoc _ _ _).symm)))
  · change Stacks.SheafOfModules.pullbackPicardHom (sLift ≫ (Stacks.Chow.bundleProj E ⁻¹ᵁ U).ι)
      (Stacks.WeilCohomology.picardClassOf (Stacks.Chow.bundle E) (Stacks.Chow.bundleTwist E)
        (Stacks.Chow.isInvertible_bundleTwist E)) = _
    rw [Stacks.SheafOfModules.pullbackPicardHom_comp_apply, ← htwist,
      ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hsLift_fst,
      Stacks.SheafOfModules.pullbackPicardHom_id]
    rfl

end HodgeAtoms.BettiWeil
