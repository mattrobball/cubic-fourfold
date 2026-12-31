module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0_restriction_eq_over
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceBaseChangeComposite

/-!
# The comparison on the fixed site `B0` over a test scheme

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: given the
representing space `F0` over `U'` on `B0` from
`..._presentation_transport_point` and a representation `S` of `a0 x_W0 t` on all schemes
with a `B0`-small étale presentation of `S.space` whose chart and self-fibre product lie in
`B0` and whose composite to `T` is locally of finite presentation, the restriction of
`S.space` to `B0` over the test scheme `T` through `S.toBase` is isomorphic to an algebraic
space `G0` over `T` on `B0` locally of finite presentation over `T`, and given compatibility
data identifying `a𝒳` with `a0` and `t` with `pOver.left` along `T ≅ Ua`, the restriction of
`S.space` to `B0` over `U'` through `S.toSource` is isomorphic to `F0`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison on `B0`: given an étale presentation of `S.space` whose chart scheme and
self-fibre product both lie in `B0` and whose composite with `S.toBase` is locally of finite
presentation, the restriction of `S.space` to `B0` over the test scheme `T` (through
`S.toBase`) is an algebraic space locally of finite presentation over `T`. Moreover, given
compatibility data identifying `a𝒳` with `a0` by a specified 2-isomorphism and `t` with
`pOver.left` along a specified isomorphism `T ≅ Ua` of schemes by a specified isomorphism at
the identity point `id_T` in the fibre over `T`, the restriction of `S.space` to `B0` over
`U'` (through `S.toSource`) is the representing space `F0` at the `a0` point. Without the
`B0`-small presentation the first conclusion fails by cardinality; without the compatibility
data the second need not hold. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0
    (U' Ua T : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (hUa0 : B0.Contains Ua) (hT0 : B0.Contains T)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (a𝒳 : (schemeStack U').toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ha𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ U'),
      𝒳.str ((a𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U')
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (S : SpaceRep a0 t)
    (hSflat : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) S.toBase)
    (πS : EtalePresentation S.space)
    (hπS : B0.Contains πS.U)
    (hπSR : B0.Contains (πS.isEtaleAtlas.etale.rep.pullback πS.a))
    (hπSlfp : LocallyOfFinitePresentation (yoneda.preimage (πS.a ≫ S.toBase)))
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
    (_hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (_hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a𝒳 ha𝒳).obj W)
    (F0 : (Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU')ᵒᵖ ⥤ Type u)
    (hF0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 U' hU' F0)
    (eq0 : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
          (Limits.terminal.from U')).hom)
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (F0 ⋙ typeToCat)).p))
    (_hsmooth0 : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
          ⟨F0, hF0⟩)))
    (_hsurj0 : Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
          ⟨F0, hF0⟩))) :
    ∃ (G0 : (Stacks.AlgebraicGeometry.BigFppfOver B0 T hT0)ᵒᵖ ⥤ Type u)
      (hG0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 T hT0 G0),
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B0 T hT0 (Stacks.AlgebraicGeometry.Space.toYonedaId B0 T hT0 G0) ∧
      Nonempty (G0 ≅ (StacksBridge.spaceRestriction B0 T hT0 S.space S.toBase).toFunctor) ∧
      ∀ (eT : T ≅ Ua)
        (αa : @Iso _ Pseudofunctor.StrongTrans.homCategory a𝒳 a0)
        (αt : (t.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
          (pOver.left.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ Ua)) from ⟨⟨eT.hom⟩⟩)),
        Nonempty (F0 ≅ (StacksBridge.spaceRestriction B0 U' hU' S.space S.toSource).toFunctor) := by
  -- The self-fibre-product hypothesis is the classical size condition (Stacks 04T5);
  -- the project bridge lemmas use the chart in B0 alone.
  let _ := hπSR
  let G0 := (StacksBridge.spaceRestriction B0 T hT0 S.space S.toBase).toFunctor
  have hG0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 T hT0 G0 :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B0 T hT0 S.space S.isAlgebraicSpace
      S.toBase πS hπS
  refine ⟨G0, hG0, ?_, ⟨Iso.refl _⟩, fun eT αa αt => ?_⟩
  · exact (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B0 T hT0
        S.space S.toBase πS hπS hG0).mpr hπSlfp
  · -- 2-Yoneda extension of the identity-point isomorphism (child).
    have hβ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_yoneda
        T Ua 𝒳 pOver t ht𝒳 eT αt
    -- EquivalenceOver for the B0-restriction of S.space through toSource (child).
    obtain ⟨eRes⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver
        U' Ua T B0 hS0 hU' hUa0 hT0 𝒳 a0 a𝒳 ha𝒳 pOver t ht𝒳 S πS hπS
        y _hy _hylink eT αa αt
    -- Uniqueness of algebraic spaces representing the same CFG fibre product.
    obtain ⟨e0⟩ := eq0
    let _ := hβ
    exact ⟨Stacks.CategoryTheory.PresheafOfCategories.isoOfEquivalenceOver e0 eRes⟩

end HodgeAtoms.Stack
