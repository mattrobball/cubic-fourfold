module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.Cancellation
import StacksFrontier.CategoryTheory.TwoFibreProduct.Functoriality
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.RelativeProperties
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory
open Opposite TauCeti.AlgebraicGeometry.Spaces

open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Pure relative dimension of the first projection `C ×_B E → C` when
`E → B` is representable smooth of pure relative dimension `s`: the
base-change and pasting steps of `smoothArtinAtlasBaseChange`, split out
so the pasting elaboration gets its own heartbeat budget. -/
@[blueprint "HodgeAtoms.Stack.smoothArtinAtlasPureDimension"]
theorem smoothArtinAtlasPureDimension {K : Type} [Field K]
    {C B : StackOver (Spec (CommRingCat.of K))} (fC : StackInGroupoids.Hom C.X B.X)
    {E : StackOver (Spec (CommRingCat.of K))} (gE : StackInGroupoids.Hom E.X B.X) (s : ℕ)
    (hps : IsPureRelativeDimensionDMStacks gE s) :
    IsPureRelativeDimensionDMStacks
      (TauCeti.Stack.twoFiberProduct.fst fC gE) s := by
  intro T t
  obtain ⟨⟨V, pV, hpV1, hpV2⟩, hpVpure⟩ := hps T (t.vcomp fC)
  obtain ⟨Fp, hFpEquiv, ⟨hFpCompat⟩⟩ :=
    twoFiber_paste_overEquiv t fC gE
  obtain ⟨Gp, hGpEquiv, ⟨hGpCompat⟩⟩ :=
    overEquiv_symm ⟨Fp, hFpEquiv, ⟨hFpCompat⟩⟩
  have hΨ : ∃ ψ : TauCeti.Stack.twoFiberProduct gE (t.vcomp fC) ⟶
      TauCeti.Stack.twoFiberProduct
        (TauCeti.Stack.twoFiberProduct.fst fC gE) t,
      (∀ X, ((ψ.app X).toFunctor).IsEquivalence) ∧
      Nonempty (ψ ≫ TauCeti.Stack.twoFiberProduct.snd
        (TauCeti.Stack.twoFiberProduct.fst fC gE) t ≅
        TauCeti.Stack.twoFiberProduct.snd gE (t.vcomp fC)) :=
    overEquiv_trans
      ⟨TauCeti.Stack.twoFiberProduct.swap gE (t.vcomp fC),
        fun X => inferInstance,
        ⟨TauCeti.Stack.twoFiberProduct.swapCompFst gE (t.vcomp fC)⟩⟩
      (overEquiv_trans ⟨Gp, hGpEquiv, ⟨hGpCompat⟩⟩
        ⟨TauCeti.Stack.twoFiberProduct.swap t
            (TauCeti.Stack.twoFiberProduct.fst fC gE),
          fun X => inferInstance,
          ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd t
            (TauCeti.Stack.twoFiberProduct.fst fC gE)⟩⟩)
  have hΦ : ∃ φ : TauCeti.Stack.twoFiberProduct
        (TauCeti.Stack.twoFiberProduct.fst fC gE) t ⟶
      TauCeti.Stack.twoFiberProduct gE (t.vcomp fC),
      (∀ X, ((φ.app X).toFunctor).IsEquivalence) ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd gE (t.vcomp fC) ≅
        TauCeti.Stack.twoFiberProduct.snd
          (TauCeti.Stack.twoFiberProduct.fst fC gE) t) :=
    overEquiv_trans
      ⟨TauCeti.Stack.twoFiberProduct.swap
          (TauCeti.Stack.twoFiberProduct.fst fC gE) t,
        fun X => inferInstance,
        ⟨TauCeti.Stack.twoFiberProduct.swapCompFst _ t⟩⟩
      (overEquiv_trans ⟨Fp, hFpEquiv, ⟨hFpCompat⟩⟩
        ⟨TauCeti.Stack.twoFiberProduct.swap (t.vcomp fC) gE,
          fun X => inferInstance,
          ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd (t.vcomp fC) gE⟩⟩)
  obtain ⟨ψ, hψEquiv, ⟨hψCompat⟩⟩ := hΨ
  obtain ⟨φ, hφEquiv, ⟨hφCompat⟩⟩ := hΦ
  have hidE : ∀ S : Scheme, HoldsViaSome @Etale (𝟙 (yoneda.obj S)) := fun S =>
    ⟨⟨S, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩,
      by simpa using (inferInstance : Etale (𝟙 S))⟩
  have hidS : ∀ S : Scheme, HoldsViaSome @Surjective (𝟙 (yoneda.obj S)) := fun S =>
    ⟨⟨S, 𝟙 _, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩,
      by simpa using (inferInstance : Surjective (𝟙 S))⟩
  have hψiso : ∀ S : Scheme, ((ψ.app ⟨op S⟩).toFunctor).IsEquivalence :=
    fun S => hψEquiv _
  have hφiso : ∀ S : Scheme, ((φ.app ⟨op S⟩).toFunctor).IsEquivalence :=
    fun S => hφEquiv _
  have hψfib :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (X := twoFibreProductStack gE (t.vcomp fC))
      (Y := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t) ψ).2 hψiso
  have hφfib :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (X := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t)
      (Y := twoFibreProductStack gE (t.vcomp fC)) φ).2 hφiso
  have hψrepE : IsRepresentableWith (HoldsViaSome @Etale) ψ :=
    IsRepresentableWith.of_fiberwiseEquiv
      (X := twoFibreProductStack gE (t.vcomp fC))
      (Y := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t) ψ
      hψfib _ hidE
  have hψrepS : IsRepresentableWith (HoldsViaSome @Surjective) ψ :=
    IsRepresentableWith.of_fiberwiseEquiv
      (X := twoFibreProductStack gE (t.vcomp fC))
      (Y := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t) ψ
      hψfib _ hidS
  have hφrepE : IsRepresentableWith (HoldsViaSome @Etale) φ :=
    IsRepresentableWith.of_fiberwiseEquiv
      (X := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t)
      (Y := twoFibreProductStack gE (t.vcomp fC)) φ
      hφfib _ hidE
  have hφrepS : IsRepresentableWith (HoldsViaSome @Surjective) φ :=
    IsRepresentableWith.of_fiberwiseEquiv
      (X := twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack fC gE) C.X from
          TauCeti.Stack.twoFiberProduct.fst fC gE) t)
      (Y := twoFibreProductStack gE (t.vcomp fC)) φ
      hφfib _ hidS
  haveI : MorphismProperty.IsStableUnderComposition
      (@Surjective : MorphismProperty Scheme) :=
    Stacks.AlgebraicGeometry.surjective_isStableUnderComposition
  refine ⟨⟨V, pV.vcomp ψ,
    compositionRepresentable_of_comp
      (fun k l hk hl => MorphismProperty.comp_mem _ k l hk hl) pV ψ hpV1 hψrepE,
    compositionRepresentable_of_comp
      (fun k l hk hl => MorphismProperty.comp_mem _ k l hk hl) pV ψ hpV2 hψrepS⟩, ?_⟩
  intro V' p' hp'1 hp'2
  have h1 : IsRepresentableWith (HoldsViaSome @Etale) (p'.vcomp φ) :=
    compositionRepresentable_of_comp (fun k l hk hl => MorphismProperty.comp_mem _ k l hk hl)
      p' φ hp'1 hφrepE
  have h2 : IsRepresentableWith (HoldsViaSome @Surjective) (p'.vcomp φ) :=
    compositionRepresentable_of_comp (fun k l hk hl => MorphismProperty.comp_mem _ k l hk hl)
      p' φ hp'2 hφrepS
  have hpure := hpVpure V' (p'.vcomp φ) h1 h2
  have hhomEq : homOfStrongTrans ((p'.vcomp φ).vcomp
      (TauCeti.Stack.twoFiberProduct.snd gE (t.vcomp fC))) =
    homOfStrongTrans (p'.vcomp (TauCeti.Stack.twoFiberProduct.snd
      (TauCeti.Stack.twoFiberProduct.fst fC gE) t)) := by
    ext c x
    simp only [homOfStrongTrans_app]
    have hiso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      ((α_ p' φ (TauCeti.Stack.twoFiberProduct.snd gE (t.vcomp fC))) ≪≫
        Bicategory.whiskerLeftIso p' hφCompat) ⟨c⟩)).app (ULift.up (Discrete.mk x))
    exact hiso.hom.eq
  rw [hhomEq] at hpure
  exact hpure

/-- Base change of a smooth atlas along a morphism to the base stack: for stacks over
`Spec K`, given `C → X → B` and `C → B` compatible, and a representable smooth morphism
`E → B` of pure relative dimension `s`, the first projection `C ×_B E → C` is representable
smooth of pure relative dimension `s`, and the induced base-change morphism
`C ×_B E → X ×_B E` commutes with both projections up to 2-isomorphism. -/
theorem smoothArtinAtlasBaseChange {K : Type} [Field K]
    {C X B : StackOver (Spec (CommRingCat.of K))}
    (toB_C : StackOver.Hom C B) (toX_C : StackOver.Hom C X) (p : StackOver.Hom X B)
    (hcomp : toX_C.left ≫ p.left = toB_C.left)
    {E : StackOver (Spec (CommRingCat.of K))} (toB_E : StackOver.Hom E B)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) toB_E.left) (s : ℕ)
    (hps : IsPureRelativeDimensionDMStacks toB_E.left s) :
    IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left) ∧
    IsPureRelativeDimensionDMStacks
      (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left) s ∧
    ∃ π : StackInGroupoids.Hom (twoFibreProductStack toB_C.left toB_E.left)
        (twoFibreProductStack p.left toB_E.left),
      π = TauCeti.Stack.twoFiberProduct.lift p.left toB_E.left
        (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left ≫ toX_C.left)
        (TauCeti.Stack.twoFiberProduct.snd toB_C.left toB_E.left)
        ((α_ (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left)
            toX_C.left p.left) ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toB_C.left
            toB_E.left) (eqToIso hcomp) ≪≫
          twoFibreProductComm toB_C.left toB_E.left) ∧
      Nonempty (π ≫ TauCeti.Stack.twoFiberProduct.fst p.left toB_E.left ≅
        TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left ≫ toX_C.left) ∧
      Nonempty (π ≫ TauCeti.Stack.twoFiberProduct.snd p.left toB_E.left ≅
        TauCeti.Stack.twoFiberProduct.snd toB_C.left toB_E.left) := by
  refine ⟨twoFibreProductFst_isRepresentableWith_smooth toB_C.left toB_E.left hsm, smoothArtinAtlasPureDimension toB_C.left toB_E.left s hps, ?_⟩
  · refine ⟨TauCeti.Stack.twoFiberProduct.lift p.left toB_E.left
        (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left ≫ toX_C.left)
        (TauCeti.Stack.twoFiberProduct.snd toB_C.left toB_E.left)
        ((α_ (TauCeti.Stack.twoFiberProduct.fst toB_C.left toB_E.left)
            toX_C.left p.left) ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toB_C.left
            toB_E.left) (eqToIso hcomp) ≪≫
          twoFibreProductComm toB_C.left toB_E.left), rfl, ?_, ?_⟩
    · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _⟩
    · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _⟩
end HodgeAtoms.Stack

