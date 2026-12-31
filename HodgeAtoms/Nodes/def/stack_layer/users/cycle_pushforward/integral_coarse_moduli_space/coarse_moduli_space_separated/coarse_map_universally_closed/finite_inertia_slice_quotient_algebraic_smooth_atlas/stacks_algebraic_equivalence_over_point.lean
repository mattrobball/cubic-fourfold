module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import StacksFrontier.CategoryTheory.FibredOneMorphism
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
import StacksFrontier.CategoryTheory.TwoFibreProductOverRetarget
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_point_vertical_data

/-!
# The fibre product with a site point is the restricted representing space

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic` (Stacks Project,
Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): for a morphism `p` of stacks over
`S` representable by algebraic spaces with flat, locally finitely presented and surjective
projections on some etale presentation, and a scheme-valued point `y` of the target on a big
fppf site, the 2-fibre product of the restricted `p` with `y` is equivalent over the base site
to the category of elements of the restriction of a representing algebraic space for the
corresponding point transformation on all schemes. This is the point-functor equivalence of
`def.stack_layer.stacks_bridge.morphism_representable`, transported from the point functor of
the point transformation to the arbitrary site-valued point `y` along the vertical isomorphism
at the identity object.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `p : 𝒳 ⟶ 𝒴` of stacks over `S` representable by algebraic spaces with flat,
locally finitely presented projections and with surjective projections (each read on some etale
presentation, in the project sense), a big fppf site `B`, an object `V` of the site over `S` and
a scheme-valued point `y` of the restriction of `𝒴` over `V`, there is a point transformation
`τ : h_V ⟶ 𝒴` on all schemes whose structure maps are respected, and a representing algebraic
space `R` for `p ×_𝒴 τ` on all schemes whose projection is flat and locally of finite
presentation on some etale presentation and surjective on some etale presentation, such that
the first projection of the 2-fibre product of the restriction of `p` with `y` is equivalent
over the site of `V` to the category of elements of the restriction of `R` to that site. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_equivalence_over_point"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_equivalenceOverPoint
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴)
    (hpflat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) p.left)
    (hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property ⥤
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.p = Over.map V.hom) :
    ∃ (τ : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (_hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj),
        𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
      (R : SpaceRep p.left τ),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase ∧
      HoldsViaSome @Surjective R.toBase ∧
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
          (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
          (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.p y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B S hS p)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B V.left.obj V.left.property
            R.space R.toBase).toFunctor ⋙ typeToCat)).p) := by
  classical
  let Gt𝒴 := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒴
  let Gt𝒳 := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒳
  have hGp𝒴 : Gt𝒴 ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 =
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒴
  have hGp𝒳 : Gt𝒳 ⋙ StacksBridge.toBigFppfProj B S hS 𝒳 =
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
  have hp𝒴t := StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  have hp𝒳t := StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS 𝒳
  have hp𝒳val : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p) := by
    rw [StacksBridge.toCatFiberedInGroupoids_val]
    exact hp𝒳t
  -- The point data (`τ`, `R` and the vertical isomorphism `θ`) come from the companion lemma.
  obtain ⟨τ, hτ, R, hRflat, hRsurj, θ, hθ⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_pointVerticalData
      B S hS p hpflat hpsurj V y hy
  let y' := y ⋙ Gt𝒴
  have hy' : y' ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 = Over.map V.hom := by
    show (y ⋙ Gt𝒴) ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 = Over.map V.hom
    rw [Functor.assoc, hGp𝒴, hy]
  -- Transport the point-functor equivalence to `y`.
  obtain ⟨Ecore⟩ := StacksBridge.mrNonemptyEquivalenceOver_mixed (B := B) (S := S) (hS := hS)
    (𝒳 := 𝒳) (𝒴 := 𝒴) (p := p) (U := V) (τ := τ) (R := R) hτ
  have hFtract : (Gt𝒳 ⋙ StacksBridge.toBigFppfFunctor B S hS p) ⋙
        StacksBridge.toBigFppfProj B S hS 𝒴 =
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p := by
    rw [Functor.assoc, StacksBridge.toBigFppfFunctor_comp_proj, hGp𝒳]
  have hf1 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
        (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (Gt𝒳 ⋙ StacksBridge.toBigFppfFunctor B S hS p))) :=
    Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _
      hp𝒳val hp𝒴t hy' hFtract
  have hf2 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toBigFppfProj B S hS 𝒳) (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (StacksBridge.toBigFppfFunctor B S hS p))) :=
    Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap V.hom _ _ y' _
      hp𝒳t hp𝒴t hy' (StacksBridge.toBigFppfFunctor_comp_proj B S hS p)
  haveI : Gt𝒳.IsEquivalence := inferInstance
  have hsrc : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
        (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (Gt𝒳 ⋙ StacksBridge.toBigFppfFunctor B S hS p))
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toBigFppfProj B S hS 𝒳) (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (StacksBridge.toBigFppfFunctor B S hS p)) :=
    Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hf1 hf2
      (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd y' (StacksBridge.toBigFppfFunctor B S hS p) Gt𝒳 hGp𝒳)
      (Stacks.CategoryTheory.TwoFibreProductOver.precomposeSnd_comp_fst y' _ Gt𝒳 hGp𝒳)
      (Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeSnd
        (Stacks.AlgebraicGeometry.Stack.overMap_isFiberedInGroupoids V.hom) hp𝒳val hp𝒳t hGp𝒳
        (StacksBridge.toBigFppfFunctor_comp_proj B S hS p))
  have hFG : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S hS p) ⋙ Gt𝒴) =
      Gt𝒳 ⋙ StacksBridge.toBigFppfFunctor B S hS p :=
    StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B S hS p
  have hmid : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
        (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B S hS p) ⋙ Gt𝒴))
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
        (StacksBridge.toCatFiberedInGroupoids B S hS 𝒳).val.p
        (StacksBridge.toBigFppfProj B S hS 𝒴) y'
        (Gt𝒳 ⋙ StacksBridge.toBigFppfFunctor B S hS p)) := by
    rw [hFG]
    exact Stacks.StacksRepresentableCFG.EquivalenceOver.refl _
  refine ⟨τ, hτ, R, hRflat, hRsurj, ⟨?_⟩⟩
  exact (Stacks.CategoryTheory.TwoFibreProductOver.mapBaseFstEquivalenceOver (G := y)
      (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S hS p)) hGp𝒴).trans
    (hmid.trans (hsrc.trans ((Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver θ hθ).trans Ecore)))

end HodgeAtoms.Stack
