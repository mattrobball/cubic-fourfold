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
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_point_vertical_data

/-!
# Cover data on `B` for one scheme-valued point

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover`:
extract, from a scheme-valued point `y` of the target stack on `B`, the point transformation
`τ` on all schemes (at the identity object, via `pointTrans`, inside
`stacks_algebraic_point_vertical_data` applied to `a0` viewed over the terminal scheme), a
representing space `C` for `a0 × τ` whose projection to the point's scheme is flat and
locally of finite presentation and surjective on some etale presentation (the two
representability hypotheses on `a0` merged by uniqueness of representations), and the vertical
isomorphism `θ` from `y` transported to the total category of the target stack to the point
functor of `τ` (this comparison identifies `τ` with `y`), then apply the
cover hypothesis `hcover` to get an etale presentation `πC` of `C.space` by a scheme of `B`
through which smooth and surjective etale presentations of
`W = R.space ×_{h_U'} C.space` over `C.space` factor.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Cover data on `B` for one scheme-valued point: a point transformation `τ` extracted from
the point, a representing space `C` for `a0 × τ` with flat, locally finitely presented and
surjective projection (on some etale presentation), the vertical isomorphism `θ` from `y`
transported to the total category of the target stack to the point functor of `τ`, an etale
presentation `πC` of `C.space` by a scheme of `B`, and smooth and surjective etale presentations
of `R.space ×_{h_U'} C.space` factoring through `πC`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_data"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverData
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
    ∃ (τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
      (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
        𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
      (C : SpaceRep a0 τ),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) C.toBase ∧
      HoldsViaSome @Surjective C.toBase ∧
      (∃ θ : (y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ≅
          StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 U.left.property U.hom.hom τ hτ,
        ∀ a, (StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒳).IsHomLift
          (𝟙 ((Over.map U.hom).obj a)) (θ.hom.app a)) ∧
      ∃ πC : EtalePresentation C.space, B.Contains πC.U ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Smooth e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource) ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Surjective e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource) := by
  classical
  let a0Over : StackOver.Hom (schemeOverStack (Over.mk (terminal.from U'))) 𝒳 :=
    StackOver.Hom.mk' a0 (fun T x => terminal.hom_ext _ _)
  obtain ⟨τ, hτ, C, hCflat, hCsurj, θ, hθ⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_pointVerticalData
      B (⊤_ Scheme.{u}) hSB a0Over ha0 ha0surj U y hy
  obtain ⟨πC, hπC, hWsm, hWsurj⟩ :=
    hcover U.left.obj U.left.property τ C hCflat hCsurj
  exact ⟨τ, hτ, C, hCflat, hCsurj, ⟨θ, hθ⟩, πC, hπC, hWsm, hWsurj⟩

end HodgeAtoms.Stack
