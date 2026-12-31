module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_qa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_inverse_image_fibre_maximality

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Atlas restriction step for `dm_stack_flat_inverse_image_fibre_flat_pure`: an étale
surjective atlas `W` of `X ×_Y U_V` with pure-relative-dimension projection `φ : W ⟶ U_V`,
together with the closed subscheme `A` obtained by pulling back the component `Z`, an
étale surjective atlas `qA : A ⟶ Z ×_V U_V`, and the maximality transfer for points of `A`
generized inside a fibre of `φ`. -/
@[blueprint "flat_inverse_image_fibre_atlas_restriction"]
theorem flat_inverse_image_fibre_atlas_restriction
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
    (sV : U_V ⟶ Spec (CommRingCat.of K)) :
    ∃ (W A : Scheme.{u}) (i : A ⟶ W) (φ : W ⟶ U_V) (ψ : A ⟶ U_V)
      (qA : StackInGroupoids.Hom (schemeStack A)
        (twoFibreProductStack
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V)),
      AlgebraicGeometry.IsClosedImmersion i ∧ i ≫ φ = ψ ∧
      TauCeti.AlgebraicGeometry.PureRelativeDimension n φ ∧
      LocallyOfFiniteType φ ∧ LocallyOfFiniteType ψ ∧
      IsRepresentableWith (HoldsViaSome @Etale) qA ∧
      IsRepresentableWith (HoldsViaSome @Surjective) qA ∧
      Nonempty (qA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V ≅ schemeStackMap ψ) ∧
      (∀ a : A, (∀ a' : A, ψ a' = ψ a → a' ⤳ a → a' = a) →
        ∀ w : W, φ w = φ (i a) → w ⤳ i a → w ∈ Set.range i) := by
  classical
  -- The map `U_V → Y` obtained from `p_V` and the inclusion of `V`.
  let tY : (schemeStack U_V).toSchPseudofunctor ⟶ Y.toOver.left.toSchPseudofunctor :=
    p_V ≫ (V.W.inclusionOver Y).left
  -- Step 1: an étale surjective atlas of `X ×_Y U_V` from pure relative dimension.
  obtain ⟨⟨Ws, pW, hpE, hpS⟩, hPureAll⟩ := hn U_V tY
  let φ : Ws ⟶ U_V :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj Ws) (Y := yoneda.obj U_V)
      (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))
  have hφpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ :=
    hPureAll Ws pW hpE hpS
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  have hφLFT : LocallyOfFiniteType φ := by
    obtain ⟨A0X, _hAqc, hlftA0X⟩ := hX.2.2.exists_atlas
    have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
      ⟨hX.2.2.isAlgebraicStack, A0X, hlftA0X⟩
    let Wstack : StackOver U_V :=
      ⟨twoFibreProductStack f.left tY, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY⟩
    have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Wstack := by
      simpa [Wstack] using
        (stackBaseChange_locallyOfFiniteType f hXlft hY.1.isAlgebraicStack tY)
    let AU : SmoothAtlas Wstack.X.toSchPseudofunctor :=
      { U := Ws
        map := pW
        isSmooth := hEtaleToSmooth pW hpE
        isSurjective := hpS }
    have hlftW : LocallyOfFiniteType (Wstack.atlasStr AU) :=
      (finite_type_atlas_criterion Wstack hWlft.1).1.mpr hWlft AU
    have hWstr_eq : Wstack.atlasStr AU = φ := by
      have hg_eq : yoneda.map φ = homOfStrongTrans (X := yoneda.obj Ws) (Y := yoneda.obj U_V)
          (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) :=
        yoneda.map_preimage _
      have h := congrArg (fun τ : yoneda.obj Ws ⟶ yoneda.obj U_V => (τ.app (op Ws)) (𝟙 Ws)) hg_eq
      change 𝟙 Ws ≫ φ = Wstack.atlasStr AU at h
      rw [Category.id_comp] at h
      exact h.symm
    exact hWstr_eq ▸ hlftW
  -- Step 2: the closed preimage of `Z` in `Ws` and its atlas of `Z ×_V U_V`.
  obtain ⟨As, iAs, ψ, qA, hiAs, hcomm, hψLFT, hqAE, hqAS, hqAsnd⟩ :=
    flat_inverse_image_fibre_qa K hX hY f V Z hZ U_V p_V tY rfl Ws pW hpE hpS φ rfl
  -- Step 3: maximality transfer for points of the closed preimage.
  have hmax := flat_inverse_image_fibre_maximality K hX hY f hf n hn k V hV hk Z hZ
    U_V p_V sV Ws As iAs φ ψ qA hiAs hcomm hφpure hφLFT hψLFT hqAE hqAS hqAsnd
  exact ⟨Ws, As, iAs, φ, ψ, qA, hiAs, hcomm, hφpure, hφLFT, hψLFT, hqAE, hqAS, hqAsnd, hmax⟩

end HodgeAtoms.Stack
