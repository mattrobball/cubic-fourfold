module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api

/-!
# The representing space at the `a0` point on the fixed site

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: unpack the
hypothesis that the restriction of `pOver` to the fixed big fppf site `B0` is representable
by algebraic spaces, surjective and smooth, at the point of `𝒳` over `U'` given by `aX`,
through the point functor `StacksBridge.mrPointFunctor`. This gives a representing algebraic
space `F0` over `U'` on `B0`, with the equivalence over the big fppf site of `U'` and the
smoothness and surjectivity of its structural morphism read over the terminal scheme.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Unpacking the presentation on the fixed site `B0` at the point over `U'`: the point
functor of `aX` over `U'` has a representing algebraic space `F0` on `B0`, equivalent to the
2-fibre product of the restriction of `pOver` with that point, smooth and surjective over
`U'` as a morphism of algebraic spaces over the terminal scheme. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_point"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_point
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a𝒳 : (schemeStack U').toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ha𝒳 : ∀ (T : Scheme.{u}) (h : T ⟶ U'),
      𝒳.str ((a𝒳.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U')
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hrep0 : ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B0 (⊤_ Scheme.{u}) hS0
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep) :
    ∃ (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
      (_hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
      (_hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
          (y.obj W) =
        (StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
          (Limits.terminal.from U') a𝒳 ha𝒳).obj W)
      (F0 : (Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU')ᵒᵖ ⥤ Type u)
      (hF0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 U' hU' F0),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
            (Limits.terminal.from U')).hom)
          (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p
          y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)))
        (Stacks.CategoryTheory.presheafOfCategories (F0 ⋙ typeToCat)).p) ∧
      Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
            (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
            ⟨F0, hF0⟩)) ∧
      Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
            (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
            ⟨F0, hF0⟩)) := by
  obtain ⟨hrep, hsurj, hsmooth⟩ := hrep0
  let UU' : Stacks.AlgebraicGeometry.BigFppfOver B0 (⊤_ Scheme.{u}) hS0 :=
    Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')
  let P := StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
    (Limits.terminal.from U') a𝒳 ha𝒳
  obtain ⟨y, hyP, hylink, _hyEq⟩ :=
    StacksBridge.exists_toCatFiberedInGroupoidsFunctor_obj_eq B0 (⊤_ Scheme.{u}) hS0 𝒳 P
  have hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
      Over.map UU'.hom :=
    hyP.trans (StacksBridge.mrPointFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
      (Limits.terminal.from U') a𝒳 ha𝒳)
  obtain ⟨F0, hF0, ⟨eq0⟩⟩ := hrep UU' y hy
  have hsurj0 := hsurj UU' y hy F0 hF0 ⟨eq0⟩
  have hsmooth0 := hsmooth UU' y hy F0 hF0 ⟨eq0⟩
  refine ⟨y, hy, hylink, F0, hF0, ⟨eq0⟩, hsmooth0, hsurj0⟩

end HodgeAtoms.Stack
