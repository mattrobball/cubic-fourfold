module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentableProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.CancelEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.descent_cover_square_a_snd_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.TorsorTotalSpaceAlgebraic
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyContraction

/-!
# Smoothness and surjectivity of the restricted second projection in the cover square

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square`:
the restricted projection `a` from the restriction of `W = R.space ×_{h_U'} C.space` to the
restriction of `C.space` over the point's scheme is representable by algebraic spaces and
smooth and surjective on representing algebraic spaces.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Chart of a restriction from an étale presentation whose scheme lies in the site, with
the section equal to the presentation map: every property of scheme morphisms respecting
isomorphisms which holds of the presentation map after every base change holds of the
chart map after every base change by a site object. -/
private theorem coverSquare_chart_key {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} (π : EtalePresentation F)
    (hπ : B.Contains π.U) :
    ∃ x : (StacksBridge.spaceRestriction B S hS F q).toFunctor.obj
        (op (Stacks.AlgebraicGeometry.siteObject B S hS hπ (yonedaEquiv (π.a ≫ q)))),
      x.1 = yonedaEquiv π.a ∧
      ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso], MorphismProperty.presheaf P π.a →
        MorphismProperty.presheaf (P.inverseImage (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))
          (yonedaEquiv.symm x) := by
  let U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hπ (yonedaEquiv (π.a ≫ q))
  let x₀ : (StacksBridge.spaceRestriction B S hS F q).toFunctor.obj (op U') :=
    ⟨(yonedaEquiv (F := F) π.a : F.obj (op π.U)),
      (StacksBridge.mem_spaceRestriction_iff B S hS F q (op U') _).2 rfl⟩
  refine ⟨x₀, rfl, ?_⟩
  intro P _ hP
  refine MorphismProperty.relative.of_exists (fun T g => ?_)
  obtain ⟨W, p₂, fstT, hpb⟩ := hP.rep (yonedaEquiv.symm (yonedaEquiv g).1)
  have hP2 := hP.property _ fstT p₂ hpb
  rw [← yoneda.map_preimage fstT] at hpb
  have hpb' : IsPullback (yoneda.map (yoneda.preimage fstT)) (yoneda.map p₂)
      (yonedaEquiv.symm x₀.1) (yonedaEquiv.symm (yonedaEquiv g).1) := by
    simpa [x₀] using hpb
  obtain ⟨-, W', fst, snd, -, -, -, hP', h⟩ :=
    StacksBridge.restrict_isPullback x₀ (yonedaEquiv g) _ p₂ hpb'
  exact ⟨W', yoneda.map fst, snd, by simpa using h, hP' P hP2⟩

/-- The second projection of the cover square, restricted to the big fppf site of the point's
scheme, is representable by algebraic spaces and smooth and surjective on representing
algebraic spaces. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square_a_properties"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare_aProperties
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (πR : EtalePresentation R.space) (hπR : B0.Contains πR.U)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
    (τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (C : SpaceRep a0 τ)
    (πC : EtalePresentation C.space) (hπC : B.Contains πC.U)
    (hWsm : ∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Smooth e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource)
    (hWsurj : ∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Surjective e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource) :
    ∃ haRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B U.left.obj U.left.property
        (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl),
      Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B U.left.obj U.left.property)
        (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl) haRep ∧
      Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B U.left.obj U.left.property)
        (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl) haRep := by
  set Wpre : SchemePresheaf.{u} := pullback R.toSource C.toSource with hWpre
  have hπRB : B.Contains πR.U := Stacks.AlgebraicGeometry.largerContains hB0B hπR
  have hWalg : Spaces.IsAlgebraicSpace Wpre :=
    isAlgebraicSpace_pullback R.toSource C.toSource R.isAlgebraicSpace
      C.isAlgebraicSpace (Spaces.IsAlgebraicSpace.yoneda_obj U')
  let rMap : πR.U ⟶ U' := yonedaEquiv (πR.a ≫ R.toSource)
  let cMap : πC.U ⟶ U' := yonedaEquiv (πC.a ≫ C.toSource)
  have hrMap : yoneda.map rMap = πR.a ≫ R.toSource := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  have hcMap : yoneda.map cMap = πC.a ≫ C.toSource := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  let Psch : Scheme.{u} := pullback rMap cMap
  have hpbY : IsPullback (yoneda.map (pullback.fst rMap cMap))
      (yoneda.map (pullback.snd rMap cMap)) (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) := by
    rw [← hrMap, ← hcMap]
    exact (⟨⟨pullback.condition⟩, ⟨pullbackIsPullback rMap cMap⟩⟩ :
      IsPullback (pullback.fst rMap cMap) (pullback.snd rMap cMap) rMap cMap).map yoneda
  let aP : yoneda.obj Psch ⟶ Wpre :=
    hpbY.isoPullback.hom ≫ pullback.map (πR.a ≫ R.toSource) (πC.a ≫ C.toSource)
      R.toSource C.toSource πR.a πC.a (𝟙 _) (by simp) (by simp)
  have haP_snd : aP ≫ pullback.snd R.toSource C.toSource =
      yoneda.map (pullback.snd rMap cMap) ≫ πC.a := by
    calc aP ≫ pullback.snd R.toSource C.toSource
        = hpbY.isoPullback.hom ≫ (pullback.map (πR.a ≫ R.toSource) (πC.a ≫ C.toSource)
            R.toSource C.toSource πR.a πC.a (𝟙 _) (by simp) (by simp) ≫
            pullback.snd R.toSource C.toSource) := Category.assoc _ _ _
      _ = hpbY.isoPullback.hom ≫ (pullback.snd (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) ≫
            πC.a) := by rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
      _ = (hpbY.isoPullback.hom ≫ pullback.snd (πR.a ≫ R.toSource) (πC.a ≫ C.toSource)) ≫
            πC.a := (Category.assoc _ _ _).symm
      _ = yoneda.map (pullback.snd rMap cMap) ≫ πC.a := by rw [hpbY.isoPullback_hom_snd]
  have haP_fst : aP ≫ pullback.fst R.toSource C.toSource =
      yoneda.map (pullback.fst rMap cMap) ≫ πR.a := by
    calc aP ≫ pullback.fst R.toSource C.toSource
        = hpbY.isoPullback.hom ≫ (pullback.map (πR.a ≫ R.toSource) (πC.a ≫ C.toSource)
            R.toSource C.toSource πR.a πC.a (𝟙 _) (by simp) (by simp) ≫
            pullback.fst R.toSource C.toSource) := Category.assoc _ _ _
      _ = hpbY.isoPullback.hom ≫ (pullback.fst (πR.a ≫ R.toSource) (πC.a ≫ C.toSource) ≫
            πR.a) := by rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
      _ = (hpbY.isoPullback.hom ≫ pullback.fst (πR.a ≫ R.toSource) (πC.a ≫ C.toSource)) ≫
            πR.a := (Category.assoc _ _ _).symm
      _ = yoneda.map (pullback.fst rMap cMap) ≫ πR.a := by rw [hpbY.isoPullback_hom_fst]
  have haP : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aP := by
    have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
        [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q πR.a →
        MorphismProperty.presheaf Q πC.a → MorphismProperty.presheaf Q aP := by
      intro Q _ _ hQa hQb
      have hbc : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange Q
      rw [(MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
      exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb rfl rfl
    have hcompEt : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hcompSurj : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact ⟨key @Etale πR.isEtaleAtlas.etale πC.isEtaleAtlas.etale,
      key @Surjective πR.isEtaleAtlas.surjective πC.isEtaleAtlas.surjective⟩
  let πWpull : EtalePresentation Wpre := ⟨Psch, aP, haP⟩
  have hπWpullB : B.Contains πWpull.U :=
    Stacks.AlgebraicGeometry.CurveFamily.contains_pullback rMap cMap hπRB hπC
  have hCrestr : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space C.toBase).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B U.left.obj U.left.property C.space
      C.isAlgebraicSpace C.toBase πC hπC
  have hWrestr : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (StacksBridge.spaceRestriction B U.left.obj U.left.property Wpre
        (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B U.left.obj U.left.property Wpre
      hWalg _ πWpull hπWpullB
  set f : (StacksBridge.spaceRestriction B U.left.obj U.left.property Wpre
        (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor ⟶
      (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space C.toBase).toFunctor :=
    StacksBridge.spaceRestrictionMap (pullback.snd R.toSource C.toSource) rfl with hfdef
  have haRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B U.left.obj U.left.property f :=
    Stacks.AlgebraicGeometry.Space.isRepresentableByAlgebraicSpaces_of_isAlgebraicSpace B U.left.obj U.left.property
      hWrestr hCrestr f
  let VW : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hπWpullB
      (yonedaEquiv (πWpull.a ≫ (pullback.snd R.toSource C.toSource ≫ C.toBase)))
  let VC : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hπC (yonedaEquiv (πC.a ≫ C.toBase))
  obtain ⟨xW, hxW1, keyW⟩ := coverSquare_chart_key (B := B) (S := U.left.obj)
    (hS := U.left.property) (F := Wpre)
    (q := pullback.snd R.toSource C.toSource ≫ C.toBase) πWpull hπWpullB
  obtain ⟨xC, hxC1, keyC⟩ := coverSquare_chart_key (B := B) (S := U.left.obj)
    (hS := U.left.property) (F := C.space) (q := C.toBase) πC hπC
  let aSite : VW ⟶ VC :=
    Over.homMk (ObjectProperty.homMk (pullback.snd rMap cMap)) (by
      apply B.inclusion.map_injective
      rw [Functor.map_comp]
      change pullback.snd rMap cMap ≫ yonedaEquiv (πC.a ≫ C.toBase) =
        yonedaEquiv (aP ≫ pullback.snd R.toSource C.toSource ≫ C.toBase)
      apply yoneda.map_injective
      rw [yoneda.map_comp]
      have key : ∀ {X Y : Scheme.{u}} (g : yoneda.obj X ⟶ yoneda.obj Y),
          yoneda.map (yonedaEquiv g) = g := fun g =>
        yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
      rw [key, key, ← Category.assoc, ← haP_snd, Category.assoc])
  have haSite : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map aSite =
      pullback.snd rMap cMap := rfl
  have hchart : yonedaEquiv.symm xW ≫ f = yoneda.map aSite ≫ yonedaEquiv.symm xC := by
    have e2 : yonedaEquiv (yoneda.map aSite ≫ yonedaEquiv.symm xC) =
        (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space C.toBase).toFunctor.map
          aSite.op xC := by
      rw [yonedaEquiv_symm_naturality_left]
      simp
    have e3 : C.space.map (pullback.snd rMap cMap).op (yonedaEquiv πC.a) =
        yonedaEquiv (yoneda.map (pullback.snd rMap cMap) ≫ πC.a) := by
      have h := yonedaEquiv_symm_naturality_left (pullback.snd rMap cMap) C.space
        (yonedaEquiv πC.a)
      rw [Equiv.symm_apply_apply] at h
      have h2 := congrArg yonedaEquiv h
      simp only [Equiv.apply_symm_apply] at h2
      exact h2.symm
    apply yonedaEquiv.injective
    apply Subtype.ext
    rw [yonedaEquiv_comp (yonedaEquiv.symm xW) f, e2]
    simp only [Equiv.apply_symm_apply]
    change _ = C.space.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map aSite).op xC.1
    rw [hfdef, StacksBridge.spaceRestrictionMap_app, hxW1, hxC1, haSite]
    change (pullback.snd R.toSource C.toSource).app _ (yonedaEquiv aP) = _
    rw [← yonedaEquiv_comp, haP_snd, e3]
  have hsmooth_snd : Smooth (pullback.snd rMap cMap) := by
    obtain ⟨πWf, ef, hef, heq⟩ := hWsm
    obtain ⟨Qsch, qf, fstQ, hpbQ⟩ := haP.etale.rep πWf.a
    have hqfEt : Etale qf := haP.etale.property _ fstQ qf hpbQ
    rw [← yoneda.map_preimage fstQ] at hpbQ
    let qP : Qsch ⟶ Psch := yoneda.preimage fstQ
    have hqPEt : Etale qP := πWf.isEtaleAtlas.etale.property _ (yoneda.map qf) qP hpbQ.flip
    have hqPSurj : Surjective qP :=
      πWf.isEtaleAtlas.surjective.property _ (yoneda.map qf) qP hpbQ.flip
    obtain ⟨Dsch, d₂, fstD, hpbD⟩ := πC.isEtaleAtlas.etale.rep πC.a
    have hd₂Et : Etale d₂ := πC.isEtaleAtlas.etale.property _ fstD d₂ hpbD
    rw [← yoneda.map_preimage fstD] at hpbD
    let d₁ : Dsch ⟶ πC.U := yoneda.preimage fstD
    have hd₁Et : Etale d₁ := πC.isEtaleAtlas.etale.property _ (yoneda.map d₂) d₁ hpbD.flip
    have hcompat : yoneda.map (qf ≫ ef) ≫ πC.a =
        yoneda.map (qP ≫ pullback.snd rMap cMap) ≫ πC.a := by
      calc yoneda.map (qf ≫ ef) ≫ πC.a
          = yoneda.map qf ≫ πWf.a ≫ pullback.snd R.toSource C.toSource := by
            rw [yoneda.map_comp, Category.assoc, heq]
        _ = yoneda.map qP ≫ aP ≫ pullback.snd R.toSource C.toSource := by
            change yoneda.map qf ≫ πWf.a ≫ pullback.snd R.toSource C.toSource =
              yoneda.map (yoneda.preimage fstQ) ≫ aP ≫ pullback.snd R.toSource C.toSource
            rw [← Category.assoc, ← hpbQ.w, Category.assoc]
        _ = yoneda.map (qP ≫ pullback.snd rMap cMap) ≫ πC.a := by
            rw [yoneda.map_comp, haP_snd,
              ← Category.assoc (yoneda.map qP) (yoneda.map (pullback.snd rMap cMap)) πC.a]
    let θ : Qsch ⟶ Dsch :=
      yoneda.preimage (hpbD.lift (yoneda.map (qf ≫ ef))
        (yoneda.map (qP ≫ pullback.snd rMap cMap)) hcompat)
    have hθmap : yoneda.map θ = hpbD.lift (yoneda.map (qf ≫ ef))
        (yoneda.map (qP ≫ pullback.snd rMap cMap)) hcompat := yoneda.map_preimage _
    have hθd₁ : θ ≫ d₁ = qf ≫ ef := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hθmap, hpbD.lift_fst, yoneda.map_comp]
    have hθd₂ : θ ≫ d₂ = qP ≫ pullback.snd rMap cMap := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hθmap, hpbD.lift_snd, yoneda.map_comp]
    haveI : Etale qf := hqfEt
    haveI : Smooth ef := hef
    haveI : Smooth (θ ≫ d₁) := by rw [hθd₁]; infer_instance
    haveI : Etale d₁ := hd₁Et
    haveI : Smooth θ := Stacks.AlgebraicGeometry.Smooth.of_comp_of_etale θ d₁
    haveI : Etale d₂ := hd₂Et
    have hcomp_sm : Smooth (qP ≫ pullback.snd rMap cMap) := by
      rw [← hθd₂]; infer_instance
    haveI : Etale qP := hqPEt
    haveI : Surjective qP := hqPSurj
    haveI : Smooth (qP ≫ pullback.snd rMap cMap) := hcomp_sm
    haveI : LocallyOfFinitePresentation (qP ≫ pullback.snd rMap cMap) := by infer_instance
    haveI : LocallyOfFinitePresentation (pullback.snd rMap cMap) :=
      AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective qP _
    exact AlgebraicGeometry.Smooth.of_comp_surjective qP _
  have hsurj_snd : Surjective (pullback.snd rMap cMap) := by
    obtain ⟨πWf, ef, hef, heq⟩ := hWsurj
    exact descentCoverSquare_a_snd_surjective R.toSource C.toSource πR πC aP haP haP_fst
      haP_snd πWf ef hef heq
  have hsm : Stacks.AlgebraicGeometry.Space.IsSmooth B U.left.obj U.left.property f := by
    apply Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_of_surjectiveChart B U.left.obj U.left.property
      (@Smooth.{u}) Stacks.AlgebraicGeometry.smooth_isEtaleLocalOnSourceAndTarget
    refine ⟨VW, VC, yonedaEquiv.symm xW, yonedaEquiv.symm xC, aSite, ?_, ?_, ?_, ?_, ?_⟩
    · exact keyW _ πWpull.isEtaleAtlas.etale
    · exact keyC _ πC.isEtaleAtlas.etale
    · exact keyW _ πWpull.isEtaleAtlas.surjective
    · exact hchart.symm
    · rw [haSite]
      exact hsmooth_snd
  have hsurj : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property f := by
    have hcomp : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property
        (yonedaEquiv.symm xW ≫ f) := by
      rw [hchart]
      apply Stacks.AlgebraicGeometry.Space.isSurjective_comp
      · apply Stacks.AlgebraicGeometry.Space.isSurjective_yoneda_map
        rw [haSite]
        exact hsurj_snd
      · exact Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective _ _ _ _
          (keyC _ πC.isEtaleAtlas.surjective)
    apply Function.Surjective.of_comp
      (g := Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _ (yonedaEquiv.symm xW))
    rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp]
    exact hcomp
  refine ⟨haRep, ?_, ?_⟩
  · exact Stacks.AlgebraicGeometry.Space.hasProperty_of_space_hom' _ hWrestr hCrestr f hsm
  · exact Stacks.AlgebraicGeometry.Space.hasProperty_of_space_hom' _ hWrestr hCrestr f hsurj

end HodgeAtoms.Stack
