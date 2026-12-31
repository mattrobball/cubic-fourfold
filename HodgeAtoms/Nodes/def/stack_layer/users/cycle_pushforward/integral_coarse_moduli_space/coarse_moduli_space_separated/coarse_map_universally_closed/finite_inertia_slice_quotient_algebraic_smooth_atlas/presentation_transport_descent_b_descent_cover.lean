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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_descent_cover_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_descent_cover_square

/-!
# The cover square on `B` for one scheme-valued point

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent`:
for one scheme-valued point of the target stack on `B`, build the cartesian square of
presheaves on the big fppf site of the point's scheme obtained by restricting the cover
`C` (a representation of `a0 × τ` for the point `τ` extracted from the given point) and the
pullback `W = R.space ×_{h_U'} C.space` to `B`, identify its bottom row with the fibre
product of `pOver` with the point, and check that the cover is representable, surjective,
flat and locally finitely presented and that `W → C` is representable, smooth and
surjective on representing algebraic spaces.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The cover square on `B` for one scheme-valued point: presheaves `E, F, H` on the big
fppf site of the point's scheme with a cartesian square whose right-hand column is the
restricted cover `C_B → V` (representable by algebraic spaces, surjective, flat, locally
finitely presented), whose top row is the restricted projection `W_B → C_B` (representable
by algebraic spaces, smooth and surjective on representing algebraic spaces), whose bottom
row is the fibre product of `pOver` with the point, and such that the 2-fibre product over
the site is equivalent to the category of elements of the pullback of the bottom row along
the identity. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCover
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (πR : EtalePresentation R.space) (hπR : B0.Contains πR.U)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (hcover : ∀ (V : Scheme.{u}) (hV : B.Contains V)
      (τ : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
      (C : SpaceRep a0 τ),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) C.toBase →
      HoldsViaSome @Surjective C.toBase →
      ∃ πC : EtalePresentation C.space, B.Contains πC.U ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Smooth e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource) ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Surjective e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource))
    (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map U.hom) :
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
  obtain ⟨τ, hτ, C, hCflat, hCsurj, ⟨θ, hθ⟩, πC, hπC, hWsm, hWsurj⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverData
      U' Ua B0 hU' 𝒳 a0 ha0 ha0surj pOver R πR hπR B hSB hUa hB0B hcover U y hy
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare
    U' Ua B0 hU' 𝒳 a0 pOver R πR hπR B hSB hUa hB0B U y hy τ hτ C hCflat hCsurj πC hπC
    hWsm hWsurj θ hθ

end HodgeAtoms.Stack
