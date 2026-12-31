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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_equivalence_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_flat_lfp_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.descent_cover_square_a_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.descent_cover_square_h_square
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupSpaces.TorsorTotalSpaceAlgebraic
import StacksFrontier.AlgebraicGeometry.Spaces.SectionSpaceEtaleChange
import StacksFrontier.AlgebraicGeometry.Spaces.StalkBaseChangeNormalCompletion
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRelocalize
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import StacksFrontier.AlgebraicGeometry.Spaces.SitePullbackContainment
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyContraction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize

/-!
# The cover square on `B` from cover data

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover`:
given the cover data on `B` (a point transformation `τ`, a representing space `C` for
`a0 × τ` with flat, locally finitely presented, surjective projection, a presentation `πC`
of `C.space` in `B`, smooth and surjective presentations of
`W = R.space ×_{h_U'} C.space` factoring through `πC`, and the vertical isomorphism `θ`
from `y` transported to the total category of `𝒳` to the point functor of `τ`, which is
what identifies `τ` with the given point `y`), build the cartesian square of
presheaves on the big fppf site of the point's scheme: `F` is the restriction of `C.space`
to `B`, `E` is the restriction of `W`, `H` is the presheaf of points of the fibre product
of `pOver` with `τ` restricted to `B`, and `g`, `b` are the structural maps to `h_U`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The cover square on `B` from cover data: presheaves `E, F, H` on the big fppf site of
the point's scheme with a cartesian square whose right-hand column is the restricted cover
`C_B → U` (representable by algebraic spaces, surjective, flat, locally finitely presented),
whose top row is the restricted projection `W_B → C_B` (representable by algebraic spaces,
smooth and surjective on representing algebraic spaces), whose bottom row is the fibre
product of `pOver` with the point, and such that the 2-fibre product over the site is
equivalent to the category of elements of the pullback of the bottom row along the identity. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (πR : EtalePresentation R.space) (hπR : B0.Contains πR.U)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map U.hom)
    (τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
    (C : SpaceRep a0 τ)
    (hCflat : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) C.toBase)
    (hCsurj : HoldsViaSome @Surjective C.toBase)
    (πC : EtalePresentation C.space) (hπC : B.Contains πC.U)
    (hWsm : ∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Smooth e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource)
    (hWsurj : ∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
      Surjective e ∧ yoneda.map e ≫ πC.a =
        πW.a ≫ pullback.snd R.toSource C.toSource)
    (θ : (y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ≅
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 U.left.property U.hom.hom τ hτ)
    (hθ : ∀ a, (StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒳).IsHomLift
      (𝟙 ((Over.map U.hom).obj a)) (θ.hom.app a)) :
    ∃ (E F H : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
      (a : E ⟶ F) (f : E ⟶ H)
      (g : F ⟶ yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))
      (b : H ⟶ yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))),
      IsPullback a f g b ∧
      Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property) H ∧
      (∃ hgRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B U.left.obj U.left.property g,
        Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B U.left.obj U.left.property) g hgRep ∧
        Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Space.flatProperty B U.left.obj U.left.property) g hgRep ∧
        Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B U.left.obj U.left.property) g hgRep ∧
        ∃ haRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B U.left.obj U.left.property a,
          Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
            (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B U.left.obj U.left.property) a haRep ∧
          Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
            (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B U.left.obj U.left.property) a haRep ∧
          Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
              (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
            (Stacks.CategoryTheory.presheafOfCategories
              ((pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)
                ⋙ typeToCat)).p)) := by
  classical
  -- Step 1: `F` is the restriction of `C.space` to the site over `U`, `g` its structure map.
  let Fpres : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
    (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space C.toBase).toFunctor
  have hFalg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property Fpres :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B _ _ _ C.isAlgebraicSpace C.toBase πC hπC
  let gmap : Fpres ⟶ yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))) :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property Fpres
  have hgRep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B U.left.obj U.left.property gmap :=
    Stacks.AlgebraicGeometry.Space.isRepresentableByAlgebraicSpaces_of_isAlgebraicSpace B _ _ hFalg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ _ _) gmap
  have hgSurj : Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B U.left.obj U.left.property) gmap hgRep := by
    have hsurjS := StacksBridge.surjectiveMorphismProperty_spaceRestriction B _ hSB U
      C.space C.isAlgebraicSpace C.toBase hCsurj πC hπC hFalg
    have hrel : Stacks.AlgebraicGeometry.Space.IsSurjective B (⊤_ Scheme.{u}) hSB
        (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom Fpres) :=
      (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B _ hSB
        (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B _ hSB) U Fpres hFalg).1 hsurjS
    have hmapSurj : Stacks.AlgebraicGeometry.Space.IsSurjective B (⊤_ Scheme.{u}) hSB
        ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map gmap) := by
      have heq := Stacks.AlgebraicGeometry.relocalizeToYoneda_eq_map_toYonedaId
        B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB U.hom Fpres
      rw [← heq] at hrel
      have hcomp : Function.Surjective (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hSB _
          ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map gmap ≫
            Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
              (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))))) := hrel
      rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp] at hcomp
      have hinj : Function.Injective (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hSB _
          (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
            (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))))) := by
        have hiso := Stacks.AlgebraicGeometry.isIso_relocalizeToYoneda_yonedaId
          B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB U.hom
        have hleft : Function.LeftInverse
            (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hSB _
              (CategoryTheory.inv (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
                (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))))))
            (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hSB _
              (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
                (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))))) :=
          fun z => by
            have h1 := congrFun (Stacks.AlgebraicGeometry.Space.pointsMap_comp B (⊤_ Scheme.{u}) hSB _
              (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
                (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))))
              (CategoryTheory.inv (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
                (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))))) z
            simp only [Function.comp_apply] at h1
            rw [← h1, CategoryTheory.IsIso.hom_inv_id, Stacks.AlgebraicGeometry.Space.pointsMap_id]
            rfl
        exact hleft.injective
      intro y
      obtain ⟨x, hx⟩ := hcomp (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hSB _
        (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
          (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) y)
      exact ⟨x, hinj hx⟩
    have hsurj0 : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property gmap :=
      Stacks.AlgebraicGeometry.Space.isSurjective_of_isSurjective_relocalizeMap B _ _ _ _ U.hom gmap hmapSurj
    exact Stacks.AlgebraicGeometry.Space.hasProperty_of_space_hom'
      (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B U.left.obj U.left.property) hFalg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ _ _) gmap hsurj0
  have hgFlat : Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Space.flatProperty B U.left.obj U.left.property) gmap hgRep := by
    have hflatS := (finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_flatLfpRestriction
      B _ hSB U C.space C.isAlgebraicSpace C.toBase hCflat πC hπC hFalg).1
    have hflat0 : Stacks.AlgebraicGeometry.Space.IsFlat B U.left.obj U.left.property gmap :=
      (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
        (@Flat.{u}) U Fpres hFalg).1 hflatS
    exact Stacks.AlgebraicGeometry.Space.hasProperty_of_space_hom'
      (Stacks.AlgebraicGeometry.Space.flatProperty B U.left.obj U.left.property) hFalg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ _ _) gmap hflat0
  have hgLfp : Stacks.AlgebraicGeometry.Space.HasProperty B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B U.left.obj U.left.property) gmap hgRep := by
    have hlfpS := (finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_flatLfpRestriction
      B _ hSB U C.space C.isAlgebraicSpace C.toBase hCflat πC hπC hFalg).2
    have hlfp0 : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B U.left.obj U.left.property gmap :=
      (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
        (@LocallyOfFinitePresentation.{u}) U Fpres hFalg).1 hlfpS
    exact Stacks.AlgebraicGeometry.Space.hasProperty_of_space_hom'
      (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B U.left.obj U.left.property) hFalg
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ _ _) gmap hlfp0
  -- Steps 2 and 3 are the two child lemmas: smoothness/surjectivity of the restricted
  -- second projection, and the `H` side of the square with its equivalence.
  let Epres : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
    (StacksBridge.spaceRestriction B U.left.obj U.left.property
      (pullback R.toSource C.toSource)
      (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor
  let amap : Epres ⟶ Fpres :=
    StacksBridge.spaceRestrictionMap (pullback.snd R.toSource C.toSource) rfl
  obtain ⟨haRep, haSmooth, haSurj⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare_aProperties
      U' Ua B0 𝒳 a0 pOver R πR hπR B hSB hB0B U τ C πC hπC hWsm hWsurj
  obtain ⟨Hpres, fmap, bmap, hPull, hHsheaf, hEquiv⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare_hSquare
      U' Ua 𝒳 a0 pOver R B hSB U y hy τ hτ C θ hθ
  exact ⟨Epres, Fpres, Hpres, amap, fmap, gmap, bmap, hPull, hHsheaf, hgRep, hgSurj,
    hgFlat, hgLfp, haRep, haSmooth, haSurj, hEquiv⟩

end HodgeAtoms.Stack
