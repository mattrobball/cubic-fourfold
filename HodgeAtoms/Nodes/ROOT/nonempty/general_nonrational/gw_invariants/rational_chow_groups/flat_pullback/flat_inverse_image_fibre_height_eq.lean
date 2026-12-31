module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_component_fibre_height_ge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_height_ge_transfer
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeStalkDiagram
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.KrullDimension.Basic

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Fibre height of a maximal point in the closed preimage `A`: given the atlas
restriction data of `flat_inverse_image_fibre_atlas_restriction`, a point `a` of `A`
maximal in its `ψ`-fibre has height `n` in the scheme-theoretic fibre of `ψ` at `a`. -/
@[blueprint "flat_inverse_image_fibre_height_eq"]
theorem flat_inverse_image_fibre_height_eq
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (Ws As : Scheme.{u}) (i : As ⟶ Ws) (φ : Ws ⟶ U_V) (ψ : As ⟶ U_V)
    (qA : StackInGroupoids.Hom (schemeStack As)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))
    (_hi : AlgebraicGeometry.IsClosedImmersion i) (_hcomm : i ≫ φ = ψ)
    (_hφpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ)
    (_hφLFT : LocallyOfFiniteType φ) (_hψLFT : LocallyOfFiniteType ψ)
    (_hqAE : IsRepresentableWith (HoldsViaSome @Etale) qA)
    (_hqAS : IsRepresentableWith (HoldsViaSome @Surjective) qA)
    (_hqAsnd : Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
            w.property)).left
        p_V ≅ schemeStackMap ψ)) :
    (∀ a : As, (∀ a' : As, ψ a' = ψ a → a' ⤳ a → a' = a) →
      Order.height (ψ.asFiber a) = (n : ℕ∞)) := by
  intro a ha
  haveI : AlgebraicGeometry.IsClosedImmersion i := _hi
  haveI : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ := _hφpure
  -- The map of scheme-theoretic fibres induced by `i` is a closed immersion.
  have hfiber_closed : ∀ t : U_V, AlgebraicGeometry.IsClosedImmersion
      (Stacks.Flatness.fiberHom i φ t) := by
    intro t
    exact Stacks.Cohomology.ClosedImmersionBaseChange.isClosedImmersion_of_isPullback
      (Stacks.Flatness.isPullback_fiberHom i φ t)
  have hfiber_asFiber : ∀ (a : As), Stacks.Flatness.fiberHom i φ ((i ≫ φ) a)
        ((i ≫ φ).asFiber a) = φ.asFiber (i a) := by
    intro a
    apply (φ.fiberι _).isEmbedding.injective
    have h2 := congrArg (fun u : (i ≫ φ).fiber ((i ≫ φ) a) ⟶ Ws =>
      u ((i ≫ φ).asFiber a)) (Stacks.Flatness.fiberHom_fiberι i φ ((i ≫ φ) a))
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber] at h2
    exact h2.trans (Scheme.Hom.fiberι_asFiber φ (i a)).symm
  -- Upper bound: pure relative dimension of `φ`, transported along the closed
  -- immersion `i` (which preserves fibre heights).
  have hheight_eq : Order.height (ψ.asFiber a) = Order.height (φ.asFiber (i a)) := by
    haveI := hfiber_closed ((i ≫ φ) a)
    have h2 : Order.height ((i ≫ φ).asFiber a) =
        Order.height (Stacks.Flatness.fiberHom i φ ((i ≫ φ) a) ((i ≫ φ).asFiber a)) :=
      (Scheme.Hom.height_apply_eq_height _ _).symm
    rw [← _hcomm]
    exact h2.trans (congrArg Order.height (hfiber_asFiber a))
  have hleW : (Order.height (φ.asFiber (i a)) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    (TauCeti.height_le_topologicalKrullDim _).trans
      (RelativeDimensionLE.topologicalKrullDim_fiber_le (f := φ) (φ (i a)))
  have hle : Order.height (ψ.asFiber a) ≤ (n : ℕ∞) := by
    rw [hheight_eq]
    exact_mod_cast hleW
  -- Lower bound: transfer along `qA` to a maximal point of `Z` over `V`, then the
  -- component fibre height lower bound.
  obtain ⟨z, hz, hzmax, hzheight⟩ :=
    flat_inverse_image_fibre_height_ge_transfer K hX hY f hf n hn k V hV hk Z hZ
      U_V p_V sV Ws As i φ ψ qA _hi _hcomm _hφpure _hφLFT _hψLFT _hqAE _hqAS _hqAsnd a ha
  let φZV : StackInGroupoids.Hom Z.W.toStack Y.X :=
    (Z.W.inclusionOver X).left.vcomp f.left
  have hφmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T ((φZV.app T).toFunctor.obj w) :=
    fun T w => isContainedInInverseImage_apply hZ.1 T w.obj w.property
  have hlift : (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj
          w.property)).left ≫ (V.W.inclusionOver Y).left =
      (Z.W.inclusionOver X).left ≫ f.left :=
    V.W.lift_comp_inclusion φZV hφmem
  have hge := flatInverseImageComponent_fibre_height_ge K hX hY f hf n hn k V hV hk Z hZ
    _ hlift _ z hz hzmax
  have hge' : (n : ℕ∞) ≤ Order.height (ψ.asFiber a) := by
    rw [hzheight]
    exact hge
  exact le_antisymm hle hge'

end HodgeAtoms.Stack
