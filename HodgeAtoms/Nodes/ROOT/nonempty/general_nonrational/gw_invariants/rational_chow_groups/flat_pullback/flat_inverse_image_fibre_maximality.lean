module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_height_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_dim_closed_height_generization

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Maximality transfer for the closed preimage `A` in a fibre-product atlas: given
the atlas restriction data of `flat_inverse_image_fibre_atlas_restriction`, every
point of `W` generizing `i a` in its `φ`-fibre lies in the range of `i` whenever `a`
is maximal in its `ψ`-fibre. -/
@[blueprint "flat_inverse_image_fibre_maximality"]
theorem flat_inverse_image_fibre_maximality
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
      ∀ w : Ws, φ w = φ (i a) → w ⤳ i a → w ∈ Set.range i) := by
  intro a ha w hwφ hspec
  haveI : AlgebraicGeometry.IsClosedImmersion i := _hi
  haveI : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ := _hφpure
  haveI : LocallyOfFiniteType φ := _hφLFT
  have hheightψ : Order.height (ψ.asFiber a) = (n : ℕ∞) :=
    flat_inverse_image_fibre_height_eq K hX hY f hf n hn k V hV hk Z hZ
      U_V p_V sV Ws As i φ ψ qA _hi _hcomm _hφpure _hφLFT _hψLFT _hqAE _hqAS _hqAsnd a ha
  have hheight : Order.height ((i ≫ φ).asFiber a) = (n : ℕ∞) := by
    rw [_hcomm]
    exact hheightψ
  exact closedHeightGenerization_mem_range i φ n a hheight w hwφ hspec

end HodgeAtoms.Stack
