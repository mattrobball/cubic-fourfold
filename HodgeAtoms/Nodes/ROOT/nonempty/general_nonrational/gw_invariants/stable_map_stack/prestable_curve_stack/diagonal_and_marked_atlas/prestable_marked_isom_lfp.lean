module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.family_space_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.space_restriction_comparison
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.atlas_property_of_fppf_prestable_models
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_isProperHom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismAlgebraicSpaceUnconditional
public import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartComposition
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationCancellation
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.LimitPreservingIff
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.UniversallyClosedAffineSpaceTest
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.Representability
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Finiteness
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import Mathlib.RingTheory.FiniteType
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Immersions
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactComposition

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Given two flat, proper, finitely presented algebraic spaces `Z₁, Z₂` over the terminal object
`Q` of `BigFppfOver B T₀ hT₀` with `n` sections `σ₁, σ₂ : Fin n → (Q ⟶ Z_k)`, the subfunctor of
`Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q ...` cut out by intertwining the `n` sections is an algebraic
space separated and locally of finite presentation over `Q`. Quasi-compactness
is inherited from the space of all isomorphisms. -/
private theorem markedRelativeIsom_algebraic_and_lfp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    {Z₁ Z₂ : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ ⥤ Type u}
    (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₁)
    (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₂)
    (hz₁_fp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁))
    (hz₁_flat : Stacks.AlgebraicGeometry.Space.IsFlat B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁))
    (hz₁_proper : Stacks.AlgebraicGeometry.Space.IsProper B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁))
    (hz₂_fp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂))
    (hz₂_flat : Stacks.AlgebraicGeometry.Space.IsFlat B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂))
    (hz₂_proper : Stacks.AlgebraicGeometry.Space.IsProper B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂))
    (σ₁ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶ Z₁))
    (σ₂ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶ Z₂)) :
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
    let Q := yoneda.obj termObj
    let hQ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj
    let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
    let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
    let I := Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ
    ∃ (ev₁ ev₂ : Fin n → (I ⟶ Z₂)) (M : Subfunctor I),
      (∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (s : I.obj (op W)),
        let φ := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s
        (ev₁ i).app (op W) s = yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
          (φ.base ≫ σ₁ i) (((Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _).hom_ext _ _) ≫
          φ.morphism) ∧
        (ev₂ i).app (op W) s = (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
          σ₂ i).app (op W) s) ∧
      (∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ) (s : I.obj W),
        s ∈ M.obj W ↔ ∀ i : Fin n, (ev₁ i).app W s = (ev₂ i).app W s) ∧
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ M.toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        (M.ι ≫ Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) ∧
      Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
        (M.ι ≫ Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) ∧
      (Stacks.AlgebraicGeometry.Space.IsQuasiCompact B T₀ hT₀
        (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) →
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact B T₀ hT₀
        (M.ι ≫ Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)) := by
  intro termObj Q hQ z₁ z₂ I
  have hterm : Limits.IsTerminal Q :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  obtain ⟨hH12_alg, hH12_lfp⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeHom_and_isLocallyOfFinitePresentation
      z₁ z₂ hZ₁ hZ₂ hQ hz₂_fp hz₂_proper.1 hz₁_fp hz₁_flat hz₁_proper
  obtain ⟨hH21_alg, hH21_lfp⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeHom_and_isLocallyOfFinitePresentation
      z₂ z₁ hZ₂ hZ₁ hQ hz₁_fp hz₁_proper.1 hz₂_fp hz₂_flat hz₂_proper
  obtain ⟨hH11_alg, hH11_lfp⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeHom_and_isLocallyOfFinitePresentation
      z₁ z₁ hZ₁ hZ₁ hQ hz₁_fp hz₁_proper.1 hz₁_fp hz₁_flat hz₁_proper
  obtain ⟨hH22_alg, hH22_lfp⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeHom_and_isLocallyOfFinitePresentation
      z₂ z₂ hZ₂ hZ₂ hQ hz₂_fp hz₂_proper.1 hz₂_fp hz₂_flat hz₂_proper
  have hI_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ I :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ
      hH12_alg hH21_alg hH11_alg hH22_alg
  have hI_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) := by
    let P_pair := Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ
    let P_end := Stacks.AlgebraicGeometry.Space.relativeHomEndPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ
    have hP_pair_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ P_pair :=
      Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B T₀ hT₀ _ _ hH12_alg hH21_alg hQ
    have hP_end_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ P_end :=
      Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B T₀ hT₀ _ _ hH11_alg hH22_alg hQ
    have hp_pair_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_comp B T₀ hT₀ hP_pair_alg hH21_alg hQ _ _
        (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullback_snd B T₀ hT₀ hH12_alg hH21_alg hQ _ _ hH12_lfp)
        hH21_lfp
    have hp_end_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_comp B T₀ hT₀ hP_end_alg hH22_alg hQ _ _
        (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullback_snd B T₀ hT₀ hH11_alg hH22_alg hQ _ _ hH11_lfp)
        hH22_lfp
    have hcomp_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_comp B T₀ hT₀ hP_pair_alg hP_end_alg hQ _ _
        (by
          have heq : Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
              (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
                (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) ≫
                Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) =
              Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
                (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) ≫
                Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ :=
            hterm.hom_ext _ _
          exact heq.symm ▸ hp_pair_lfp)
        (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B T₀ hT₀ hp_end_lfp)
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullback_snd B T₀ hT₀ hP_pair_alg hQ hP_end_alg
      (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      hcomp_lfp
  have hsep12 : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_relativeHomProjection hZ₁ hZ₂ hQ hz₂_proper.1 hz₂_fp
      hz₁_fp hz₁_flat hz₁_proper
  have hsep21 : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_relativeHomProjection hZ₂ hZ₁ hQ hz₁_proper.1 hz₁_fp
      hz₂_fp hz₂_flat hz₂_proper

  have hPpair_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
      (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
        (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) ≫
        Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_comp B T₀ hT₀ _ _
      (Stacks.AlgebraicGeometry.Space.isSeparated_pullback B T₀ hT₀ _ _ hsep12) hsep21

  have hcompPair_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_of_comp B T₀ hT₀ _
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ _) (by
      have e := hterm.hom_ext
        (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
          Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ _)
        (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ) ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)
      rw [e]
      exact hPpair_sep)

  have hI_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) := by
    have hsnd_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀
        (Limits.pullback.snd (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)) :=
      Stacks.AlgebraicGeometry.Space.isSeparated_pullback B T₀ hT₀ _ _ hcompPair_sep
    exact hsnd_sep

  have hfwd_map : ∀ {W₁ W₂ : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀} (g : W₂ ⟶ W₁) (s : I.obj (op W₁)),
      Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂ (I.map g.op s) =
        Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g)
          (Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₁ s) := by
    intro W₁ W₂ g s
    unfold Stacks.AlgebraicGeometry.Space.relativeIsomForward Stacks.AlgebraicGeometry.Space.relativeHomPairFst Stacks.AlgebraicGeometry.Space.relativeIsomPair
    have h1 : (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₂)
          (I.map g.op s) =
        (Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op
          ((Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
            (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₁) s) :=
      NatTrans.naturality_apply
        (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)) g.op s
    let sPair := (Limits.pullback.fst (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₁) s
    have h2 : (Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op sPair) =
        (Stacks.AlgebraicGeometry.Space.relativeHom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op
          ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₁) sPair) :=
      NatTrans.naturality_apply
        (Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) g.op sPair
    rw [h1]
    change Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op sPair)) = _
    rw [h2]
    exact Stacks.AlgebraicGeometry.Space.relativeHomSections_map B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ g _
  let ev₁ : Fin n → (I ⟶ Z₂) := fun i =>
    { app := fun W => ↾fun s =>
        let φ := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W.unop s
        yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W.unop))
          (φ.base ≫ σ₁ i) (hterm.hom_ext _ _) ≫ φ.morphism)
      naturality := by
        intro W₁ W₂ g
        ext s
        change yonedaEquiv _ = Z₂.map g.unop.op (yonedaEquiv _)
        rw [yonedaEquiv_naturality]
        congr 1
        set φ₁ := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₁.unop s
        have hstep : ∀ (ψ : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ (yoneda.obj W₂.unop)),
            ψ = Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g.unop) φ₁ →
            Limits.pullback.lift (𝟙 (yoneda.obj W₂.unop)) (ψ.base ≫ σ₁ i) (hterm.hom_ext _ _) ≫
                ψ.morphism =
              yoneda.map g.unop ≫
                Limits.pullback.lift (𝟙 (yoneda.obj W₁.unop)) (φ₁.base ≫ σ₁ i)
                  (hterm.hom_ext _ _) ≫ φ₁.morphism := by
          rintro ψ rfl
          dsimp only [Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          apply Limits.pullback.hom_ext
          · simp only [Category.assoc, Limits.pullback.lift_fst, Category.comp_id]
            exact (Limits.pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)
          · simp only [Category.assoc, Limits.pullback.lift_snd]
            exact Limits.pullback.lift_snd _ _ _
        exact hstep _ (hfwd_map g.unop s) }
  let ev₂ : Fin n → (I ⟶ Z₂) := fun i =>
    Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫ σ₂ i
  let M_sub : ℕ → Subfunctor I := fun k =>
    { obj := fun W => { s : I.obj W | ∀ i : Fin n, i.1 < k → (ev₁ i).app W s = (ev₂ i).app W s }
      map := fun {W₁ W₂} g s hs i hi => by
        rw [NatTrans.naturality_apply (ev₁ i) g s, NatTrans.naturality_apply (ev₂ i) g s,
          hs i hi] }
  have hdiag_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀ (Limits.pullback.diagonal z₂) :=
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullbackDiagonal B T₀ hT₀ z₂ hZ₂ hQ
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B T₀ hT₀ hz₂_fp.1)
  have hZ₂sq_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ (Limits.pullback z₂ z₂) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B T₀ hT₀ z₂ z₂ hZ₂ hZ₂ hQ
  have hM_ind : ∀ k : ℕ, k ≤ n →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ (M_sub k).toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
        ((M_sub k).ι ≫ Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) ∧
      Stacks.AlgebraicGeometry.Space.IsClosedImmersion B T₀ hT₀ (M_sub k).ι := by
    intro k
    induction k with
    | zero =>
      intro _
      let e0 : (M_sub 0).toFunctor ≅ I :=
        { hom := (M_sub 0).ι
          inv :=
            { app := fun W => ↾fun s => ⟨s, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
              naturality := fun _ _ _ => by ext s; rfl }
          hom_inv_id := by ext W s; rfl
          inv_hom_id := by ext W s; rfl }
      have : IsIso e0.inv := Iso.isIso_inv e0
      have hclosed0 : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B T₀ hT₀ (M_sub 0).ι :=
        @Stacks.AlgebraicGeometry.Space.isClosedImmersion_of_isIso B T₀ hT₀ _ _ e0.hom (Iso.isIso_hom e0)
      exact ⟨hI_alg.of_iso e0.symm,
        Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B T₀ hT₀ _ _ e0.inv (𝟙 Q)
          (hterm.hom_ext _ _) hI_lfp, hclosed0⟩
    | succ k ih =>
      intro hkn
      obtain ⟨hMk_alg, hMk_lfp, hMk_closed⟩ := ih (Nat.le_of_succ_le hkn)
      let j : Fin n := ⟨k, hkn⟩
      let pair : (M_sub k).toFunctor ⟶ Limits.pullback z₂ z₂ :=
        Limits.pullback.lift ((M_sub k).ι ≫ ev₁ j) ((M_sub k).ι ≫ ev₂ j) (hterm.hom_ext _ _)
      let PB := Limits.pullback (Limits.pullback.diagonal z₂) pair
      have hPB_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ PB :=
        Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B T₀ hT₀ (Limits.pullback.diagonal z₂) pair
          hZ₂ hMk_alg hZ₂sq_alg
      have hPB_snd_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
          (Limits.pullback.snd (Limits.pullback.diagonal z₂) pair) :=
        Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_pullback_snd B T₀ hT₀ hZ₂ hMk_alg hZ₂sq_alg
          (Limits.pullback.diagonal z₂) pair hdiag_lfp
      have hPB_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
          (Limits.pullback.snd (Limits.pullback.diagonal z₂) pair ≫
            (M_sub k).ι ≫ Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) :=
        Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_comp B T₀ hT₀ hPB_alg hMk_alg hQ _ _ hPB_snd_lfp hMk_lfp
      let inc : (M_sub (k + 1)).toFunctor ⟶ (M_sub k).toFunctor :=
        { app := fun W => ↾fun s => ⟨s.1, fun i hi => s.2 i (Nat.lt_succ_of_lt hi)⟩
          naturality := fun _ _ _ => by ext s; rfl }
      have hinc_eq : inc ≫ pair = (M_sub (k + 1)).ι ≫ ev₁ j ≫ Limits.pullback.diagonal z₂ := by
        apply Limits.pullback.hom_ext
        · simp [pair, inc, Limits.pullback.diagonal]
          rfl
        · simp only [Category.assoc, pair, Limits.pullback.lift_snd, Limits.pullback.diagonal,
            Limits.pullback.lift_snd]
          ext W s
          exact (s.2 j (Nat.lt_succ_self k)).symm
      let toPB : (M_sub (k + 1)).toFunctor ⟶ PB :=
        Limits.pullback.lift ((M_sub (k + 1)).ι ≫ ev₁ j) inc (by
          rw [Category.assoc, ← hinc_eq])
      have htoPB_bij : ∀ W : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ, Function.Bijective (toPB.app W) := by
        intro W
        have hPBW := (IsPullback.of_hasPullback (Limits.pullback.diagonal z₂) pair).map
          ((evaluation _ _).obj W)
        constructor
        · intro s₁ s₂ hs
          have h2 : inc.app W s₁ = inc.app W s₂ := by
            have := congrArg ((Limits.pullback.snd (Limits.pullback.diagonal z₂) pair).app W) hs
            simpa only [← NatTrans.comp_app_apply, toPB, Limits.pullback.lift_snd] using this
          exact Subtype.ext (congrArg (fun z : (M_sub k).toFunctor.obj W => z.1) h2)
        · intro t
          let s_k : (M_sub k).toFunctor.obj W :=
            (Limits.pullback.snd (Limits.pullback.diagonal z₂) pair).app W t
          let y : Z₂.obj W :=
            (Limits.pullback.fst (Limits.pullback.diagonal z₂) pair).app W t
          have hcond : (Limits.pullback.diagonal z₂).app W y = pair.app W s_k :=
            ConcreteCategory.congr_hom (NatTrans.congr_app
              (Limits.pullback.condition (f := Limits.pullback.diagonal z₂) (g := pair)) W) t
          have he1 : y = (ev₁ j).app W s_k.1 := by
            have := congrArg ((Limits.pullback.fst z₂ z₂).app W) hcond
            simp only [← NatTrans.comp_app_apply, Limits.pullback.diagonal, pair,
              Limits.pullback.lift_fst, NatTrans.id_app, types_id_apply] at this
            exact this
          have he2 : y = (ev₂ j).app W s_k.1 := by
            have := congrArg ((Limits.pullback.snd z₂ z₂).app W) hcond
            simp only [← NatTrans.comp_app_apply, Limits.pullback.diagonal, pair,
              Limits.pullback.lift_snd, NatTrans.id_app, types_id_apply] at this
            exact this
          have hs_mem : s_k.1 ∈ (M_sub (k + 1)).obj W := by
            intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
            · exact s_k.2 i hlt
            · have hij : i = j := Fin.ext heq
              subst hij
              exact he1.symm.trans he2
          refine ⟨⟨s_k.1, hs_mem⟩, ?_⟩
          have hhom : (↾fun _ : PUnit.{u + 1} => toPB.app W ⟨s_k.1, hs_mem⟩) =
              (↾fun _ : PUnit.{u + 1} => t) :=
            Limits.PullbackCone.IsLimit.hom_ext hPBW.isLimit
              (by
                ext _
                change (Limits.pullback.fst (Limits.pullback.diagonal z₂) pair).app W
                  (toPB.app W ⟨s_k.1, hs_mem⟩) = y
                rw [← NatTrans.comp_app_apply, Limits.pullback.lift_fst]
                exact he1.symm)
              (by
                ext _
                change (Limits.pullback.snd (Limits.pullback.diagonal z₂) pair).app W
                  (toPB.app W ⟨s_k.1, hs_mem⟩) = s_k
                rw [← NatTrans.comp_app_apply, Limits.pullback.lift_snd]
                rfl)
          exact congrArg (fun k : PUnit.{u + 1} ⟶ _ => k PUnit.unit) hhom
      have : IsIso toPB :=
        (NatTrans.isIso_iff_isIso_app toPB).2 (fun W =>
          (CategoryTheory.isIso_iff_bijective _).2 (htoPB_bij W))
      let e : (M_sub (k + 1)).toFunctor ≅ PB := asIso toPB
      have : IsIso e.inv := Iso.isIso_inv e
      have hclosed_succ : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B T₀ hT₀
          (M_sub (k + 1)).ι := by
        have hinc_closed : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B T₀ hT₀ inc := by
          have hh : inc = toPB ≫ Limits.pullback.snd (Limits.pullback.diagonal z₂) pair :=
            (Limits.pullback.lift_snd _ _ _).symm
          rw [hh]
          exact Stacks.AlgebraicGeometry.Space.isClosedImmersion_comp B T₀ hT₀ _ _
            (Stacks.AlgebraicGeometry.Space.isClosedImmersion_of_isIso B T₀ hT₀ _)
            ((MorphismProperty.relative_isStableUnderBaseChange
              (MorphismProperty.inverseImage (@AlgebraicGeometry.IsClosedImmersion.{u} :
                MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀))).of_isPullback
              (IsPullback.of_hasPullback (Limits.pullback.diagonal z₂) pair) hz₂_proper.1)
        have hι_eq : (M_sub (k + 1)).ι = inc ≫ (M_sub k).ι := by
          ext W s
          rfl
        rw [hι_eq]
        exact Stacks.AlgebraicGeometry.Space.isClosedImmersion_comp B T₀ hT₀ _ _ hinc_closed hMk_closed
      exact ⟨hPB_alg.of_iso e.symm,
        Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B T₀ hT₀ _ _ e.inv (𝟙 Q)
          (hterm.hom_ext _ _) hPB_lfp, hclosed_succ⟩
  obtain ⟨hMn_alg, hMn_lfp, hMn_closed⟩ := hM_ind n le_rfl
  refine ⟨ev₁, ev₂, M_sub n, fun i W s => ⟨rfl, rfl⟩, fun W s => ?_, hMn_alg, hMn_lfp,
    Stacks.AlgebraicGeometry.Space.isSeparated_comp B T₀ hT₀ _ _
      (Stacks.AlgebraicGeometry.Space.isSeparated_of_isClosedImmersion B T₀ hT₀ _ hMn_closed) hI_sep,
    fun hI_qc => Stacks.AlgebraicGeometry.Space.IsQuasiCompact.comp B T₀ hT₀ hI_alg hQ
      (Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isClosedImmersion' B T₀ hT₀ hMn_closed) hI_qc⟩
  constructor
  · intro hs i
    exact hs i i.2
  · intro hs i _
    exact hs i

/-- Convert a morphism `φ : C_a.pullback f ⟶ C_b.pullback f` over `W₀` (for `W : BigFppfOver B T₀ hT₀`)
into a `Space.RelativeMorphism` on `B/T₀` over `yoneda.obj W`. -/
private def markedPullbackToRelMor
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    {Ca Cb : MarkedCurveFamily T₀ n} (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
    (φ : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)) ⟶
      Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)))
    (hφ_snd : φ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _) :
    Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
        (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
      (StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj
        (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
      (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
          (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj
          (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)).toFunctor)
      (yoneda.obj W) :=
  let hterm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)) :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let pa : Ca.space.left.obj ⟶ yoneda.obj T₀ := Ca.space.hom.hom
  let pb : Cb.space.left.obj ⟶ yoneda.obj T₀ := Cb.space.hom.hom
  let Za := (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).toFunctor
  let f := B.inclusion.map W.hom
  { base := hterm.from (yoneda.obj W)
    morphism :=
      { app := fun V => ↾fun p =>
          let v : V.unop ⟶ W := (Limits.pullback.fst (hterm.from (yoneda.obj W))
            (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V p
          let u : Za.obj V := (Limits.pullback.snd (hterm.from (yoneda.obj W))
            (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V p
          let V₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop
          let v₀ : V₀ ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W :=
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v
          let u_mor : yoneda.obj V₀ ⟶ Ca.space.left.obj := yonedaEquiv.symm u.1
          let hvu : u_mor ≫ pa = yoneda.map v₀ ≫ yoneda.map f := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp,
              yonedaEquiv_yoneda_map]
            have hu := (StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ Ca.space.left.obj
              pa V u.1).1 u.2
            have hw := congrArg B.inclusion.map (Over.w v)
            exact hu.trans hw.symm
          let pt : (Limits.pullback pa (yoneda.map f)).obj (op V₀) :=
            yonedaEquiv (Limits.pullback.lift u_mor (yoneda.map v₀) hvu)
          let img := (Limits.pullback.fst pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt)
          ⟨img, by
            rw [StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ Cb.space.left.obj pb]
            have h1 : pb.app (op V₀) img =
                ((Limits.pullback.snd pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt)) ≫ f :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (Limits.pullback.condition (f := pb) (g := yoneda.map f))
                  (op V₀)) (φ.app (op V₀) pt)
            have h2 : (Limits.pullback.snd pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt) =
                (Limits.pullback.snd pa (yoneda.map f)).app (op V₀) pt :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hφ_snd (op V₀)) pt
            have h3 : (Limits.pullback.snd pa (yoneda.map f)).app (op V₀) pt = v₀ := by
              have := congrArg yonedaEquiv
                (Limits.pullback.lift_snd u_mor (yoneda.map v₀) hvu)
              simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using this
            rw [h1, h2, h3]
            exact congrArg B.inclusion.map (Over.w v)⟩
        naturality := fun {V₁ V₂} g => by
          ext p
          apply Subtype.ext
          set g₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop
          have hv : (Limits.pullback.fst (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₂
                ((Limits.pullback (hterm.from (yoneda.obj W))
                  (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).map g p) =
              g.unop ≫ (Limits.pullback.fst (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₁ p :=
            NatTrans.naturality_apply
              (Limits.pullback.fst (hterm.from (yoneda.obj W)) (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za))
              g p
          have hu : (Limits.pullback.snd (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₂
                ((Limits.pullback (hterm.from (yoneda.obj W))
                  (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).map g p) =
              Za.map g ((Limits.pullback.snd (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₁ p) :=
            NatTrans.naturality_apply
              (Limits.pullback.snd (hterm.from (yoneda.obj W)) (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za))
              g p
          have hvu_of : ∀ (V : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ)
              (q : (Limits.pullback (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).obj V),
              (yonedaEquiv.symm ((Limits.pullback.snd (hterm.from (yoneda.obj W))
                  (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V q).1 :
                yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop) ⟶ Ca.space.left.obj) ≫ pa =
                yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map
                  ((Limits.pullback.fst (hterm.from (yoneda.obj W))
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V q)) ≫ yoneda.map f := by
            intro V q
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp,
              yonedaEquiv_yoneda_map]
            have hu' := (StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ Ca.space.left.obj pa V
              ((Limits.pullback.snd (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V q).1).1
              ((Limits.pullback.snd (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V q).2
            have hw' := congrArg B.inclusion.map
              (Over.w ((Limits.pullback.fst (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V q))
            exact hu'.trans hw'.symm
          let u_mor₂ : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V₂.unop) ⟶
              Ca.space.left.obj :=
            yonedaEquiv.symm ((Limits.pullback.snd (hterm.from (yoneda.obj W))
              (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₂
              ((Limits.pullback (hterm.from (yoneda.obj W))
                (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).map g p)).1
          let u_mor₁ : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V₁.unop) ⟶
              Ca.space.left.obj :=
            yonedaEquiv.symm ((Limits.pullback.snd (hterm.from (yoneda.obj W))
              (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₁ p).1
          have hpt : (yonedaEquiv (Limits.pullback.lift u_mor₂
                (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map
                  ((Limits.pullback.fst (hterm.from (yoneda.obj W))
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₂
                    ((Limits.pullback (hterm.from (yoneda.obj W))
                      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).map g p)))) (hvu_of V₂ _)) :
                (Limits.pullback pa (yoneda.map f)).obj
                  (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V₂.unop))) =
              (Limits.pullback pa (yoneda.map f)).map g₀.op
                (yonedaEquiv (Limits.pullback.lift u_mor₁
                  (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map
                    ((Limits.pullback.fst (hterm.from (yoneda.obj W))
                      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).app V₁ p))) (hvu_of V₁ p))) := by
            rw [yonedaEquiv_naturality]
            congr 1
            apply Limits.pullback.hom_ext
            · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]
              dsimp only [u_mor₂, u_mor₁]
              rw [yonedaEquiv_symm_naturality_left, hu]
              rfl
            · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
                ← yoneda.map_comp, hv, Functor.map_comp]
          exact (congrArg (fun z => (Limits.pullback.fst pb (yoneda.map f)).app _ (φ.app _ z))
            hpt).trans
            ((congrArg ((Limits.pullback.fst pb (yoneda.map f)).app _)
              (NatTrans.naturality_apply φ g₀.op _)).trans
              (NatTrans.naturality_apply (Limits.pullback.fst pb (yoneda.map f)) g₀.op _)) }
    commutes := hterm.hom_ext _ _ }

/-- `markedPullbackToRelMor` preserves identities and compositions. -/
private theorem markedPullbackToRelMor_id_and_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ} :
    (∀ {Ca : MarkedCurveFamily T₀ n} (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀),
      markedPullbackToRelMor B T₀ hT₀ (Ca := Ca) (Cb := Ca) W (𝟙 _) (Category.id_comp _) =
        Stacks.AlgebraicGeometry.Space.RelativeMorphism.identity
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
              (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor)
          (((Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _).from (yoneda.obj W))) ∧
    (∀ {Ca Cb Cc : MarkedCurveFamily T₀ n} (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (φ : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W.hom)) ⟶
        Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W.hom)))
      (ψ : Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W.hom)) ⟶
        Limits.pullback (Cc.space.hom.hom : Cc.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W.hom)))
      (hφ : φ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _)
      (hψ : ψ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _),
      Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp (markedPullbackToRelMor B T₀ hT₀ W φ hφ)
        (markedPullbackToRelMor B T₀ hT₀ W ψ hψ) rfl =
        markedPullbackToRelMor B T₀ hT₀ W (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ])) := by
  let hterm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)) :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  constructor
  · intro Ca W
    refine Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq rfl ?_
    let za := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
        (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
    have hid : (Limits.pullback.congrHom
        (rfl : hterm.from (yoneda.obj W) = hterm.from (yoneda.obj W)) (rfl : za = za)).hom =
        𝟙 (Limits.pullback (hterm.from (yoneda.obj W)) za) := by
      apply Limits.pullback.hom_ext <;> simp
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hid.symm))
    ext V p
    apply Subtype.ext
    change (Limits.pullback.fst (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom))).app _ (yonedaEquiv (Limits.pullback.lift _ _ _)) = _
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
        (Equiv.apply_symm_apply _ _))
  · intro Ca Cb Cc W φ ψ hφ hψ
    refine Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq rfl ?_
    let za := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
        (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
    have hid : (Limits.pullback.congrHom
        (rfl : hterm.from (yoneda.obj W) = hterm.from (yoneda.obj W)) (rfl : za = za)).hom =
        𝟙 (Limits.pullback (hterm.from (yoneda.obj W)) za) := by
      apply Limits.pullback.hom_ext <;> simp
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hid.symm))
    ext V p
    apply Subtype.ext
    let V₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop
    let pa : Ca.space.left.obj ⟶ yoneda.obj T₀ := Ca.space.hom.hom
    let pb : Cb.space.left.obj ⟶ yoneda.obj T₀ := Cb.space.hom.hom
    let pc : Cc.space.left.obj ⟶ yoneda.obj T₀ := Cc.space.hom.hom
    let f := B.inclusion.map W.hom
    let v := (Limits.pullback.fst (hterm.from (yoneda.obj W)) za).app V p
    let u := (Limits.pullback.snd (hterm.from (yoneda.obj W)) za).app V p
    let u_mor : yoneda.obj V₀ ⟶ Ca.space.left.obj := yonedaEquiv.symm u.1
    have hw_u : u_mor ≫ pa =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v) ≫ yoneda.map f := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp, yonedaEquiv_yoneda_map]
      exact ((StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ Ca.space.left.obj pa V u.1).1 u.2).trans
        (congrArg B.inclusion.map (Over.w v)).symm
    let pt₁ : (Limits.pullback pa (yoneda.map f)).obj (op V₀) :=
      yonedaEquiv (Limits.pullback.lift u_mor
        (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v)) hw_u)
    let b_mor : yoneda.obj V₀ ⟶ Cb.space.left.obj :=
      yonedaEquiv.symm ((Limits.pullback.fst pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt₁))
    have h3 : (Limits.pullback.snd pa (yoneda.map f)).app (op V₀) pt₁ =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v :=
      (yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (Limits.pullback.lift_snd u_mor _ hw_u)).trans
          (yonedaEquiv_yoneda_map _))
    have h2 : (Limits.pullback.snd pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt₁) =
        (Limits.pullback.snd pa (yoneda.map f)).app (op V₀) pt₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op V₀)) pt₁
    have hw_b : b_mor ≫ pb =
        yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v) ≫ yoneda.map f := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp, yonedaEquiv_yoneda_map,
        ← h3, ← h2]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (Limits.pullback.condition (f := pb) (g := yoneda.map f)) (op V₀))
        (φ.app (op V₀) pt₁)
    have hpt₂ : yonedaEquiv (Limits.pullback.lift b_mor
          (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v)) hw_b) = φ.app (op V₀) pt₁ := by
      apply yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
        exact congrArg _ (Equiv.apply_symm_apply _ _).symm
      · rw [Limits.pullback.lift_snd]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
        exact (h2.trans h3).symm.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)
    change (Limits.pullback.fst pc (yoneda.map f)).app (op V₀)
        (ψ.app (op V₀) (yonedaEquiv (Limits.pullback.lift _ _ _))) =
      (Limits.pullback.fst pc (yoneda.map f)).app (op V₀) (ψ.app (op V₀) (φ.app (op V₀) pt₁))
    let zb := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj pb).toFunctor
    have hfst_l : (Limits.pullback.fst (hterm.from (yoneda.obj W)) zb).app V
        ((Limits.pullback.lift (Limits.pullback.fst (hterm.from (yoneda.obj W)) za)
          (markedPullbackToRelMor B T₀ hT₀ W φ hφ).morphism (hterm.hom_ext _ _)).app V p) = v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.pullback.lift_fst
        (f := hterm.from (yoneda.obj W)) (g := zb)
        (Limits.pullback.fst (hterm.from (yoneda.obj W)) za)
        (markedPullbackToRelMor B T₀ hT₀ W φ hφ).morphism (hterm.hom_ext _ _)) V) p
    have hsnd_l : ((Limits.pullback.snd (hterm.from (yoneda.obj W)) zb).app V
        ((Limits.pullback.lift (Limits.pullback.fst (hterm.from (yoneda.obj W)) za)
          (markedPullbackToRelMor B T₀ hT₀ W φ hφ).morphism (hterm.hom_ext _ _)).app V p)).1 =
        (Limits.pullback.fst pb (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt₁) :=
      congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.pullback.lift_snd
          (f := hterm.from (yoneda.obj W)) (g := zb)
          (Limits.pullback.fst (hterm.from (yoneda.obj W)) za)
          (markedPullbackToRelMor B T₀ hT₀ W φ hφ).morphism (hterm.hom_ext _ _)) V) p)
    congr 2
    rw [← hpt₂]
    congr 1
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst _ _ _).trans
        ((congrArg (fun x => (yonedaEquiv.symm x : yoneda.obj V₀ ⟶ Cb.space.left.obj)) hsnd_l).trans
          (Limits.pullback.lift_fst _ _ _).symm)
    · exact (Limits.pullback.lift_snd _ _ _).trans
        ((congrArg (fun k => yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map k)) hfst_l).trans
          (Limits.pullback.lift_snd _ _ _).symm)

/-- Convert a `Space.RelativeMorphism` on `B/T₀` over `yoneda.obj W` into a morphism between the
restrictions of the pullback curves to `B/W₀`. -/
private def markedPullbackRelToRest
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) {Ca Cb : MarkedCurveFamily T₀ n}
    (m : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
        (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
      (StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj
        (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)).toFunctor
      (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj
          (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj
          (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)).toFunctor)
      (yoneda.obj W)) :
    (StacksBridge.spaceRestriction B ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W) W.left.property
      (Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)))
      (Limits.pullback.snd _ _)).toFunctor ⟶
    (StacksBridge.spaceRestriction B ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W) W.left.property
      (Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)))
      (Limits.pullback.snd _ _)).toFunctor :=
  let W₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W
  let hW₀ : B.Contains W₀ := W.left.property
  let f := B.inclusion.map W.hom
  let hterm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)) :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let pa : Ca.space.left.obj ⟶ yoneda.obj T₀ := Ca.space.hom.hom
  let pb : Cb.space.left.obj ⟶ yoneda.obj T₀ := Cb.space.hom.hom
  let Za := (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).toFunctor
  { app := fun Y => ↾fun s =>
      let Y_T : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (Y.unop.hom ≫ W.hom)
      let v : Y_T ⟶ W := Over.homMk Y.unop.hom rfl
      let Y₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W₀ hW₀).obj Y.unop
      have hs_snd : (Limits.pullback.snd pa (yoneda.map f)).app (op Y₀) s.1 =
          B.inclusion.map Y.unop.hom :=
        (StacksBridge.mem_spaceRestriction_iff B W₀ hW₀ _ _ Y s.1).1 s.2
      let u_val := (Limits.pullback.fst pa (yoneda.map f)).app (op Y₀) s.1
      have hu_mem : u_val ∈ (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).obj (op Y_T) := by
        rw [StacksBridge.mem_spaceRestriction_iff]
        have hc := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Limits.pullback.condition (f := pa) (g := yoneda.map f)) (op Y₀)) s.1
        change pa.app (op Y₀) u_val = (Limits.pullback.snd pa (yoneda.map f)).app (op Y₀) s.1 ≫ f at hc
        exact hc.trans (by
          rw [hs_snd]
          exact (Functor.map_comp B.inclusion Y.unop.hom W.hom).symm)
      let p_pt : (Limits.pullback m.base (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za)).obj (op Y_T) :=
        yonedaEquiv (Limits.pullback.lift (yoneda.map v) (yonedaEquiv.symm ⟨u_val, hu_mem⟩)
          (hterm.hom_ext _ _))
      let imgZ := m.morphism.app (op Y_T) p_pt
      let img_mor : yoneda.obj Y₀ ⟶ Cb.space.left.obj := yonedaEquiv.symm imgZ.1
      have himg_cond : img_mor ≫ pb =
          yoneda.map (B.inclusion.map Y.unop.hom) ≫ yoneda.map f := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp,
          yonedaEquiv_yoneda_map]
        have h1 := (StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ Cb.space.left.obj pb
          (op Y_T) imgZ.1).1 imgZ.2
        exact h1.trans (Functor.map_comp B.inclusion Y.unop.hom W.hom)
      let out : (Limits.pullback pb (yoneda.map f)).obj (op Y₀) :=
        yonedaEquiv (Limits.pullback.lift img_mor
          (yoneda.map (B.inclusion.map Y.unop.hom)) himg_cond)
      ⟨out, (StacksBridge.mem_spaceRestriction_iff B W₀ hW₀
          (Limits.pullback pb (yoneda.map f)) (Limits.pullback.snd pb (yoneda.map f)) Y out).2 (by
        have := congrArg yonedaEquiv (Limits.pullback.lift_snd img_mor
          (yoneda.map (B.inclusion.map Y.unop.hom)) himg_cond)
        simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using this)⟩
    naturality := fun {Y₁ Y₂} g => by
      ext s
      apply Subtype.ext
      let Y₁_T : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (Y₁.unop.hom ≫ W.hom)
      let Y₂_T : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (Y₂.unop.hom ≫ W.hom)
      let g_T : Y₂_T ⟶ Y₁_T := Over.homMk g.unop.left (by
        dsimp only [Y₁_T, Y₂_T, Over.mk_hom]
        rw [← Category.assoc, Over.w g.unop])
      let g₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W₀ hW₀).map g.unop
      change yonedaEquiv (Limits.pullback.lift _ _ _) =
        (Limits.pullback pb (yoneda.map f)).map g₀.op
          (yonedaEquiv (Limits.pullback.lift _ _ _))
      rw [yonedaEquiv_naturality]
      congr 1
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
          yonedaEquiv_symm_naturality_left]
        congr 1
        change _ = ((StacksBridge.spaceRestriction B T₀ hT₀ Cb.space.left.obj pb).toFunctor.map
          g_T.op (m.morphism.app (op Y₁_T) _)).1
        rw [← NatTrans.naturality_apply m.morphism g_T.op]
        refine congrArg (fun x => (m.morphism.app (op Y₂_T) x).1) ?_
        rw [yonedaEquiv_naturality]
        congr 1
        apply Limits.pullback.hom_ext
        · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst,
            ← yoneda.map_comp]
          congr 1
          apply Over.OverMorphism.ext
          exact (Over.w g.unop).symm
        · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
            yonedaEquiv_symm_naturality_left]
          congr 1
          apply Subtype.ext
          exact NatTrans.naturality_apply (Limits.pullback.fst pa (yoneda.map f)) g₀.op s.1
      · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd,
          ← yoneda.map_comp]
        congr 1
        exact (congrArg B.inclusion.map (Over.w g.unop)).symm }

/-- `markedPullbackRelToRest` applied to `markedPullbackToRelMor` recovers the restriction of `φ`
on `B/W₀`. -/
private theorem markedPullbackRelToRest_toRelMor
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) {Ca Cb : MarkedCurveFamily T₀ n}
    (φ : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)) ⟶
      Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)))
    (hφ : φ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _)
    (Y : (Stacks.AlgebraicGeometry.BigFppfOver B ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W) W.left.property)ᵒᵖ)
    (s : (StacksBridge.spaceRestriction B ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W) W.left.property
      (Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W.hom)))
      (Limits.pullback.snd _ _)).toFunctor.obj Y) :
    ((markedPullbackRelToRest B T₀ hT₀ W (markedPullbackToRelMor B T₀ hT₀ W φ hφ)).app Y s).1 =
      φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W) W.left.property).obj Y.unop))
        s.1 := by
  let W₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W
  let hW₀ : B.Contains W₀ := W.left.property
  let f := B.inclusion.map W.hom
  let Y₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B W₀ hW₀).obj Y.unop
  let pa : Ca.space.left.obj ⟶ yoneda.obj T₀ := Ca.space.hom.hom
  let pb : Cb.space.left.obj ⟶ yoneda.obj T₀ := Cb.space.hom.hom
  let hterm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)) :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let Za := (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).toFunctor
  let za := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za
  let Y_T : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (Y.unop.hom ≫ W.hom)
  let v : Y_T ⟶ W := Over.homMk Y.unop.hom rfl
  let u_val := (Limits.pullback.fst pa (yoneda.map f)).app (op Y₀) s.1
  have hs_snd : (Limits.pullback.snd pa (yoneda.map f)).app (op Y₀) s.1 =
      B.inclusion.map Y.unop.hom :=
    (StacksBridge.mem_spaceRestriction_iff B W₀ hW₀ _ _ Y s.1).1 s.2
  have hu_mem : u_val ∈ (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).obj (op Y_T) := by
    rw [StacksBridge.mem_spaceRestriction_iff]
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.pullback.condition (f := pa) (g := yoneda.map f)) (op Y₀)) s.1
    change pa.app (op Y₀) u_val = (Limits.pullback.snd pa (yoneda.map f)).app (op Y₀) s.1 ≫ f at hc
    exact hc.trans (by
      rw [hs_snd]
      exact (Functor.map_comp B.inclusion Y.unop.hom W.hom).symm)
  let p_pt : (Limits.pullback (hterm.from (yoneda.obj W)) za).obj (op Y_T) :=
    (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ Y_T _)
      (Limits.pullback.lift (f := hterm.from (yoneda.obj W)) (g := za)
        (yoneda.map v) ((@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ Y_T Za).symm ⟨u_val, hu_mem⟩)
        (hterm.hom_ext _ _))
  have hfst_p : (Limits.pullback.fst (hterm.from (yoneda.obj W)) za).app (op Y_T) p_pt = v :=
    (yonedaEquiv_comp _ _).symm.trans
      ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ Y_T _)
          (Limits.pullback.lift_fst (f := hterm.from (yoneda.obj W)) (g := za) _ _ _)).trans
        (yonedaEquiv_yoneda_map _))
  have hsnd_p : ((Limits.pullback.snd (hterm.from (yoneda.obj W)) za).app (op Y_T) p_pt).1 = u_val :=
    congrArg Subtype.val ((yonedaEquiv_comp _ _).symm.trans
      ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ Y_T Za)
          (Limits.pullback.lift_snd (f := hterm.from (yoneda.obj W)) (g := za) _ _ _)).trans
        (Equiv.apply_symm_apply _ _)))
  have hw_s : ((@yonedaEquiv Scheme _ Y₀ Ca.space.left.obj).symm u_val) ≫ pa =
      yoneda.map (B.inclusion.map Y.unop.hom) ≫ yoneda.map f := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp, yonedaEquiv_yoneda_map,
      ← hs_snd]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.pullback.condition (f := pa) (g := yoneda.map f)) (op Y₀)) s.1
  have hreconstruct : (@yonedaEquiv Scheme _ Y₀ (Limits.pullback pa (yoneda.map f)))
      (Limits.pullback.lift (f := pa) (g := yoneda.map f)
        ((@yonedaEquiv Scheme _ Y₀ Ca.space.left.obj).symm u_val)
        (yoneda.map (B.inclusion.map Y.unop.hom)) hw_s) = s.1 := by
    apply (@yonedaEquiv Scheme _ Y₀ (Limits.pullback pa (yoneda.map f))).symm.injective
    refine (Equiv.symm_apply_apply _ _).trans ?_
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      exact congrArg _ (Equiv.apply_symm_apply _ _).symm
    · rw [Limits.pullback.lift_snd]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
      exact hs_snd.symm.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)
  apply (@yonedaEquiv Scheme _ Y₀ (Limits.pullback pb (yoneda.map f))).symm.injective
  change (@yonedaEquiv Scheme _ Y₀ (Limits.pullback pb (yoneda.map f))).symm
      ((@yonedaEquiv Scheme _ Y₀ (Limits.pullback pb (yoneda.map f)))
        (Limits.pullback.lift (f := pb) (g := yoneda.map f) _ _ _)) = _
  refine (Equiv.symm_apply_apply _ _).trans ?_
  apply Limits.pullback.hom_ext
  · rw [Limits.pullback.lift_fst]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
    refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm)
    show (Limits.pullback.fst pb (yoneda.map f)).app (op Y₀) (φ.app (op Y₀) _) = _
    refine congrArg ((Limits.pullback.fst pb (yoneda.map f)).app (op Y₀))
      (congrArg (φ.app (op Y₀)) ?_)
    refine Eq.trans ?_ hreconstruct
    congr 1
    apply Limits.pullback.hom_ext
    · refine (Limits.pullback.lift_fst (f := pa) (g := yoneda.map f) _ _ _).trans
        ((congrArg (fun x => (@yonedaEquiv Scheme _ Y₀ Ca.space.left.obj).symm x) hsnd_p).trans
          (Limits.pullback.lift_fst (f := pa) (g := yoneda.map f) _ _ _).symm)
    · refine (Limits.pullback.lift_snd (f := pa) (g := yoneda.map f) _ _ _).trans
        ((congrArg (fun k => yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map k)) hfst_p).trans
          (Limits.pullback.lift_snd (f := pa) (g := yoneda.map f) _ _ _).symm)
  · rw [Limits.pullback.lift_snd]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op Y₀)) s.1
    exact (h2.trans hs_snd).symm.trans
      (congrArg ((Limits.pullback.snd pb (yoneda.map f)).app (op Y₀))
        (Equiv.apply_symm_apply (@yonedaEquiv Scheme _ Y₀ (Limits.pullback pb (yoneda.map f))) _).symm)

/-- Construct the map from isomorphisms `C₁.pullback f ≅ C₂.pullback f` to sections of the
marking-preserving subfunctor `M` of `Space.relativeIsom`, together with its forward/backward
formulas and extensionality. -/
private theorem markedPullback_exists_mkIsomPt
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    (C₁ C₂ : MarkedCurveFamily T₀ n)
    (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
    (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
    (σ₁ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶
      (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor))
    (σ₂ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶
      (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor))
    (hσ₁ : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₁ i).app (op W) q).1 =
        (C₁.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom))
    (hσ₂ : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₂ i).app (op W) q).1 =
        (C₂.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom))
    (ev₁ ev₂ : Fin n →
      (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
          (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
          hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))) ⟶
        (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor))
    (M : Subfunctor (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
          (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
          hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀))))))
    (hev : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (s),
      let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
      let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
      let Q := yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      let hQ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))
      let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
      let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
      let φ := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s
      (ev₁ i).app (op W) s = yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
        (φ.base ≫ σ₁ i) (((Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _).hom_ext _ _) ≫
        φ.morphism) ∧
      (ev₂ i).app (op W) s = (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
        σ₂ i).app (op W) s)
    (hM_mem : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ) (s),
      s ∈ M.obj W ↔ ∀ i : Fin n, (ev₁ i).app W s = (ev₂ i).app W s) :
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
    let Q := yoneda.obj termObj
    let hQ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj
    let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
    let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
    let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
    let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
    let I := Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ
    ∃ (mkIsomPt : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀,
        (C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)) → M.toFunctor.obj (op W)),
      (∀ W α, Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPt W α).1 =
        markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom
          (congrArg InducedCategory.Hom.hom (Over.w α.hom.1))) ∧
      (∀ W α, Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPt W α).1 =
        markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom
          (congrArg InducedCategory.Hom.hom (Over.w α.inv.1))) ∧
      (∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (s₁ s₂ : I.obj (op W)),
        Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₁ =
          Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₂ →
        Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₁ =
          Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₂ →
        s₁ = s₂) := by
  intro termObj Q hQ Z₁ Z₂ z₁ z₂ I
  let p₁ : C₁.space.left.obj ⟶ yoneda.obj T₀ := C₁.space.hom.hom
  let p₂ : C₂.space.left.obj ⟶ yoneda.obj T₀ := C₂.space.hom.hom
  let hterm : Limits.IsTerminal Q :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  have isPullback_types_ext : ∀ {A B' C D : Type u} {p₁' : A ⟶ B'} {p₂' : A ⟶ C}
      {f' : B' ⟶ D} {g' : C ⟶ D},
      IsPullback p₁' p₂' f' g' → ∀ {x' y' : A}, p₁' x' = p₁' y' → p₂' x' = p₂' y' → x' = y' := by
    intro A B' C D p₁' p₂' f' g' h x' y' h1 h2
    have hhom : (↾fun _ : PUnit.{u + 1} => x') = (↾fun _ : PUnit.{u + 1} => y') :=
      Limits.PullbackCone.IsLimit.hom_ext h.isLimit
        (by ext _; exact h1) (by ext _; exact h2)
    exact congrArg (fun k : PUnit.{u + 1} ⟶ A => k PUnit.unit) hhom
  obtain ⟨toRelMor_id, toRelMor_comp⟩ := markedPullbackToRelMor_id_and_comp B T₀ hT₀ (n := n)
  have toRelMor_eq_id : ∀ {Ca : MarkedCurveFamily T₀ n} (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (k : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W.hom)) ⟶ _)
      (hk : k ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _),
      k = 𝟙 _ → markedPullbackToRelMor B T₀ hT₀ W k hk =
        markedPullbackToRelMor B T₀ hT₀ W (𝟙 _) (Category.id_comp _) := by
    rintro Ca W k hk rfl; rfl
  let mkIsomPtRaw (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (α : C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)) :
      I.obj (op W) :=
    let f := B.inclusion.map W.hom
    have hφ_snd : α.hom.1.left.hom ≫ Limits.pullback.snd p₂ (yoneda.map f) =
        Limits.pullback.snd p₁ (yoneda.map f) :=
      congrArg InducedCategory.Hom.hom (Over.w α.hom.1)
    have hψ_snd : α.inv.1.left.hom ≫ Limits.pullback.snd p₁ (yoneda.map f) =
        Limits.pullback.snd p₂ (yoneda.map f) :=
      congrArg InducedCategory.Hom.hom (Over.w α.inv.1)
    let m12 := (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W).symm
      (markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd)
    let m21 := (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W).symm
      (markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd)
    let pairPt : (Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).obj (op W) :=
      yonedaEquiv (Limits.pullback.lift (yonedaEquiv.symm m12) (yonedaEquiv.symm m21)
        (hterm.hom_ext _ _))
    have hcomp_id : (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W) pairPt =
        (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W)
          (Over.homMk W.hom (by simp [termObj])) := by
      have hPBEnd := (IsPullback.of_hasPullback
        (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
        (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ)).map
        ((evaluation _ _).obj (op W))
      have hpair1 : (Limits.pullback.fst
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)).app (op W) pairPt = m12 :=
        (yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_fst
            (f := Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
            (g := Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)
            (yonedaEquiv.symm m12) (yonedaEquiv.symm m21) (hterm.hom_ext _ _))).trans
            (Equiv.apply_symm_apply _ _))
      have hpair2 : (Limits.pullback.snd
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)).app (op W) pairPt = m21 :=
        (yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_snd
            (f := Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
            (g := Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)
            (yonedaEquiv.symm m12) (yonedaEquiv.symm m21) (hterm.hom_ext _ _))).trans
            (Equiv.apply_symm_apply _ _))
      have hfwd_eq : Stacks.AlgebraicGeometry.Space.relativeHomPairFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt =
          markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd :=
        (congrArg (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W) hpair1).trans
          (Equiv.apply_symm_apply _ _)
      have hbwd_eq : Stacks.AlgebraicGeometry.Space.relativeHomPairSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt =
          markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd :=
        (congrArg (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W) hpair2).trans
          (Equiv.apply_symm_apply _ _)
      refine isPullback_types_ext hPBEnd ?_ ?_
      · have hL_mor : Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
            Limits.pullback.fst
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) =
            Stacks.AlgebraicGeometry.Space.relativeHomCompFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ :=
          Limits.pullback.lift_fst _ _ _
        have hR_mor : Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
            Limits.pullback.fst
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) =
            Stacks.AlgebraicGeometry.Space.relativeHomIdentitySection B T₀ hT₀ Z₁ Q z₁ hZ₁ hQ :=
          Limits.pullback.lift_fst _ _ _
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL_mor (op W)) pairPt).trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hR_mor (op W))
            (Over.homMk W.hom (by simp [termObj]))).symm)
        apply (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ W).injective
        have hL_sec : Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ W
            ((Stacks.AlgebraicGeometry.Space.relativeHomCompFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W) pairPt) =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp
              (Stacks.AlgebraicGeometry.Space.relativeHomPairFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt)
              (Stacks.AlgebraicGeometry.Space.relativeHomPairSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt)
              (Stacks.AlgebraicGeometry.Space.relativeHomPair_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt) :=
          Equiv.apply_symm_apply _ _
        have hR_sec : Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ W
            ((Stacks.AlgebraicGeometry.Space.relativeHomIdentitySection B T₀ hT₀ Z₁ Q z₁ hZ₁ hQ).app (op W)
              (Over.homMk W.hom (by simp [termObj]))) =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.identity z₁
              (yonedaEquiv.symm (Over.homMk W.hom (by simp [termObj]) : Q.obj (op W))) :=
          Stacks.AlgebraicGeometry.Space.sections_relativeHomIdentity
            (Stacks.AlgebraicGeometry.Space.relativeHomData B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ) (op W) _
        rw [hL_sec, hR_sec]
        have hcomp1 : α.hom.1.left.hom ≫ α.inv.1.left.hom =
            𝟙 (Limits.pullback (C₁.space.hom.hom : C₁.space.left.obj ⟶ yoneda.obj T₀)
              (yoneda.map (B.inclusion.map W.hom))) := by
          have := congrArg (fun k : C₁.pullback f ⟶ C₁.pullback f => k.1.left.hom) α.hom_inv_id
          simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at this
          exact this
        have hrel_eq := toRelMor_eq_id W (α.hom.1.left.hom ≫ α.inv.1.left.hom)
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψ_snd).trans hφ_snd)) hcomp1
        have hbase_id : yonedaEquiv.symm (Over.homMk W.hom (by simp [termObj]) : Q.obj (op W)) =
            hterm.from (yoneda.obj W) := hterm.hom_ext _ _
        rw [hbase_id, ← toRelMor_id W, ← hrel_eq]
        refine Eq.trans ?_ (toRelMor_comp W α.hom.1.left.hom α.inv.1.left.hom hφ_snd hψ_snd)
        have hstep : ∀ (a : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ (yoneda.obj W))
            (b : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ (yoneda.obj W)) (hab : a.base = b.base),
            a = markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd →
            b = markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd →
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp a b hab =
              Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp (markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd)
                (markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd) rfl := by
          rintro a b hab rfl rfl; rfl
        exact hstep _ _ _ hfwd_eq hbwd_eq
      · have hL_mor : Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
            Limits.pullback.snd
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) =
            Stacks.AlgebraicGeometry.Space.relativeHomCompSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ :=
          Limits.pullback.lift_snd _ _ _
        have hR_mor : Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
            Limits.pullback.snd
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₁ Q z₁ z₁ hZ₁ hZ₁ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) =
            Stacks.AlgebraicGeometry.Space.relativeHomIdentitySection B T₀ hT₀ Z₂ Q z₂ hZ₂ hQ :=
          Limits.pullback.lift_snd _ _ _
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL_mor (op W)) pairPt).trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hR_mor (op W))
            (Over.homMk W.hom (by simp [termObj]))).symm)
        apply (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ W).injective
        have hL_sec : Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ W
            ((Stacks.AlgebraicGeometry.Space.relativeHomCompSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W) pairPt) =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp
              (Stacks.AlgebraicGeometry.Space.relativeHomPairSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt)
              (Stacks.AlgebraicGeometry.Space.relativeHomPairFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt)
              (Stacks.AlgebraicGeometry.Space.relativeHomPair_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W pairPt).symm :=
          Equiv.apply_symm_apply _ _
        have hR_sec : Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ W
            ((Stacks.AlgebraicGeometry.Space.relativeHomIdentitySection B T₀ hT₀ Z₂ Q z₂ hZ₂ hQ).app (op W)
              (Over.homMk W.hom (by simp [termObj]))) =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.identity z₂
              (yonedaEquiv.symm (Over.homMk W.hom (by simp [termObj]) : Q.obj (op W))) :=
          Stacks.AlgebraicGeometry.Space.sections_relativeHomIdentity
            (Stacks.AlgebraicGeometry.Space.relativeHomData B T₀ hT₀ Z₂ Z₂ Q z₂ z₂ hZ₂ hZ₂ hQ) (op W) _
        rw [hL_sec, hR_sec]
        have hcomp2 : α.inv.1.left.hom ≫ α.hom.1.left.hom =
            𝟙 (Limits.pullback (C₂.space.hom.hom : C₂.space.left.obj ⟶ yoneda.obj T₀)
              (yoneda.map (B.inclusion.map W.hom))) := by
          have := congrArg (fun k : C₂.pullback f ⟶ C₂.pullback f => k.1.left.hom) α.inv_hom_id
          simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at this
          exact this
        have hrel_eq := toRelMor_eq_id W (α.inv.1.left.hom ≫ α.hom.1.left.hom)
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ_snd).trans hψ_snd)) hcomp2
        have hbase_id : yonedaEquiv.symm (Over.homMk W.hom (by simp [termObj]) : Q.obj (op W)) =
            hterm.from (yoneda.obj W) := hterm.hom_ext _ _
        rw [hbase_id, ← toRelMor_id W, ← hrel_eq]
        refine Eq.trans ?_ (toRelMor_comp W α.inv.1.left.hom α.hom.1.left.hom hψ_snd hφ_snd)
        have hstep : ∀ (a : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ (yoneda.obj W))
            (b : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ (yoneda.obj W)) (hab : a.base = b.base),
            a = markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd →
            b = markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd →
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp a b hab =
              Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp (markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom hψ_snd)
                (markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hφ_snd) rfl := by
          rintro a b hab rfl rfl; rfl
        exact hstep _ _ _ hbwd_eq hfwd_eq
    yonedaEquiv (Limits.pullback.lift (yonedaEquiv.symm pairPt)
      (hterm.from (yoneda.obj W)) (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_comp]
        convert hcomp_id using 2
        exact (Over.mkIdTerminal (X := B.obj hT₀)).hom_ext _ _))
  have mkIsomPt_fwd : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (α : C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)),
      Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPtRaw W α) =
        markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom
          (congrArg InducedCategory.Hom.hom (Over.w α.hom.1)) := by
    intro W α
    unfold Stacks.AlgebraicGeometry.Space.relativeIsomForward Stacks.AlgebraicGeometry.Space.relativeHomPairFst Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst
      Stacks.AlgebraicGeometry.Space.relativeIsomPair mkIsomPtRaw
    dsimp only
    exact (congrArg (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W)
      ((congrArg ((Limits.pullback.fst
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)).app (op W))
        ((yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
            (Equiv.apply_symm_apply _ _)))).trans
      ((yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
          (Equiv.apply_symm_apply _ _))))).trans
      (Equiv.apply_symm_apply _ _)
  have mkIsomPt_bwd : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (α : C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)),
      Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPtRaw W α) =
        markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom
          (congrArg InducedCategory.Hom.hom (Over.w α.inv.1)) := by
    intro W α
    unfold Stacks.AlgebraicGeometry.Space.relativeIsomBackward Stacks.AlgebraicGeometry.Space.relativeHomPairSnd Stacks.AlgebraicGeometry.Space.relativeHomPairProjSnd
      Stacks.AlgebraicGeometry.Space.relativeIsomPair mkIsomPtRaw
    dsimp only
    exact (congrArg (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W)
      ((congrArg ((Limits.pullback.snd
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
          (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)).app (op W))
        ((yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
            (Equiv.apply_symm_apply _ _)))).trans
      ((yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (Limits.pullback.lift_snd _ _ _)).trans
          (Equiv.apply_symm_apply _ _))))).trans
      (Equiv.apply_symm_apply _ _)
  have mkIsomPt_mem : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      (α : C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)),
      mkIsomPtRaw W α ∈ M.obj (op W) := by
    intro W α
    rw [hM_mem]
    intro i
    rw [(hev i W (mkIsomPtRaw W α)).1, (hev i W (mkIsomPtRaw W α)).2, mkIsomPt_fwd]
    apply Subtype.ext
    let f := B.inclusion.map W.hom
    let W₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W
    have hm := congrArg InducedCategory.Hom.hom (α.hom.2 i)
    have h1 : (((C₁.pullback f).marking i).hom ≫ α.hom.1.left.hom ≫
        Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀) (𝟙 W₀) =
        (((C₂.pullback f).marking i).hom ≫
          Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀) (𝟙 W₀) := by
      have hm' : ((C₁.pullback f).marking i).hom ≫ α.hom.1.left.hom =
          ((C₂.pullback f).marking i).hom := hm
      have hcomp : (((C₁.pullback f).marking i).hom ≫ α.hom.1.left.hom) ≫
          Limits.pullback.fst p₂ (yoneda.map f) =
          ((C₂.pullback f).marking i).hom ≫ Limits.pullback.fst p₂ (yoneda.map f) :=
        congrArg (· ≫ Limits.pullback.fst p₂ (yoneda.map f)) hm'
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((Category.assoc _ _ _).symm.trans hcomp) (op W₀)) (𝟙 W₀)
    have hR : (((C₂.pullback f).marking i).hom ≫
        Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀) (𝟙 W₀) =
        (C₂.marking i).hom.app (op W₀) f := by
      have : ((C₂.pullback f).marking i).hom ≫ Limits.pullback.fst p₂ (yoneda.map f) =
          yoneda.map f ≫ (C₂.marking i).hom := Limits.pullback.lift_fst _ _ _
      rw [this]
      rfl
    let hα_snd : α.hom.1.left.hom ≫ Limits.pullback.snd p₂ (yoneda.map f) =
        Limits.pullback.snd p₁ (yoneda.map f) :=
      congrArg InducedCategory.Hom.hom (Over.w α.hom.1)
    let φ_rel := markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom hα_snd
    let lift_pt : yoneda.obj W ⟶ Limits.pullback φ_rel.base z₁ :=
      Limits.pullback.lift (𝟙 (yoneda.obj W)) (φ_rel.base ≫ σ₁ i) (hterm.hom_ext _ _)
    have hL : (yonedaEquiv (lift_pt ≫ φ_rel.morphism)).1 =
        (((C₁.pullback f).marking i).hom ≫ α.hom.1.left.hom ≫
          Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀) (𝟙 W₀) := by
      rw [yonedaEquiv_comp]
      change (Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀)
          (α.hom.1.left.hom.app (op W₀) (yonedaEquiv (Limits.pullback.lift _ _ _))) =
        (Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀)
          (α.hom.1.left.hom.app (op W₀) (((C₁.pullback f).marking i).hom.app (op W₀) (𝟙 W₀)))
      refine congrArg ((Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀))
        (congrArg (α.hom.1.left.hom.app (op W₀)) ?_)
      have hfst_l : (Limits.pullback.fst (hterm.from (yoneda.obj W)) z₁).app (op W)
          (yonedaEquiv lift_pt) = 𝟙 W :=
        (yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_fst
            (f := hterm.from (yoneda.obj W)) (g := z₁)
            (𝟙 (yoneda.obj W)) (φ_rel.base ≫ σ₁ i) (hterm.hom_ext _ _))).trans
            (by simp [yonedaEquiv]))
      have hsnd_l : ((Limits.pullback.snd (hterm.from (yoneda.obj W)) z₁).app (op W)
          (yonedaEquiv lift_pt)).1 = (C₁.marking i).hom.app (op W₀) f :=
        (congrArg Subtype.val ((yonedaEquiv_comp _ _).symm.trans
          (congrArg yonedaEquiv (Limits.pullback.lift_snd
            (f := hterm.from (yoneda.obj W)) (g := z₁)
            (𝟙 (yoneda.obj W)) (φ_rel.base ≫ σ₁ i) (hterm.hom_ext _ _))))).trans
          (hσ₁ i W _)
      apply yonedaEquiv.symm.injective
      refine (Equiv.symm_apply_apply _ _).trans ?_
      apply Limits.pullback.hom_ext
      · apply (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj).injective
        have h1_fst : ((C₁.pullback f).marking i).hom ≫ Limits.pullback.fst p₁ (yoneda.map f) =
            yoneda.map f ≫ (C₁.marking i).hom := Limits.pullback.lift_fst _ _ _
        have hR_fst : (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj)
            ((@yonedaEquiv Scheme _ W₀ (Limits.pullback p₁ (yoneda.map f))).symm
              (((C₁.pullback f).marking i).hom.app (op W₀) (𝟙 W₀)) ≫
              Limits.pullback.fst p₁ (yoneda.map f)) = (C₁.marking i).hom.app (op W₀) f :=
          (yonedaEquiv_comp _ _).trans
            ((congrArg ((Limits.pullback.fst p₁ (yoneda.map f)).app (op W₀))
              (Equiv.apply_symm_apply _ _)).trans
              ((ConcreteCategory.congr_hom (NatTrans.congr_app h1_fst (op W₀)) (𝟙 W₀)).trans
                (by change (C₁.marking i).hom.app (op W₀) (𝟙 W₀ ≫ f) = _; rw [Category.id_comp])))
        exact ((congrArg (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj)
            (Limits.pullback.lift_fst _ _ _)).trans
          ((Equiv.apply_symm_apply (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj) _).trans
            hsnd_l)).trans hR_fst.symm
      · apply (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀)).injective
        have h1_snd : ((C₁.pullback f).marking i).hom ≫ Limits.pullback.snd p₁ (yoneda.map f) = 𝟙 _ :=
          Limits.pullback.lift_snd _ _ _
        have hR_snd : (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀))
            ((@yonedaEquiv Scheme _ W₀ (Limits.pullback p₁ (yoneda.map f))).symm
              (((C₁.pullback f).marking i).hom.app (op W₀) (𝟙 W₀)) ≫
              Limits.pullback.snd p₁ (yoneda.map f)) = 𝟙 W₀ :=
          (yonedaEquiv_comp _ _).trans
            ((congrArg ((Limits.pullback.snd p₁ (yoneda.map f)).app (op W₀))
              (Equiv.apply_symm_apply _ _)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app h1_snd (op W₀)) (𝟙 W₀)))
        exact ((congrArg (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀))
            (Limits.pullback.lift_snd _ _ _)).trans
          ((yonedaEquiv_yoneda_map _).trans
            ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hfst_l).trans
              (CategoryTheory.Functor.map_id (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀) W)))).trans
          hR_snd.symm
    exact ((hL.trans h1).trans hR).trans (hσ₂ i W _).symm
  have isomPt_ext : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (s₁ s₂ : I.obj (op W)),
      Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₁ =
        Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₂ →
      Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₁ =
        Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s₂ →
      s₁ = s₂ := by
    intro W s₁ s₂ hfwd hbwd
    have hPBI := (IsPullback.of_hasPullback
      (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).map
      ((evaluation _ _).obj (op W))
    have hPBP := (IsPullback.of_hasPullback
      (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      (Stacks.AlgebraicGeometry.Space.relativeHomProjection B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ)).map
      ((evaluation _ _).obj (op W))
    refine isPullback_types_ext hPBI ?_ ?_
    · refine isPullback_types_ext hPBP ?_ ?_
      · exact (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W).injective hfwd
      · exact (Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W).injective hbwd
    · exact (Over.mkIdTerminal (X := B.obj hT₀)).hom_ext _ _
  exact ⟨fun W α => ⟨mkIsomPtRaw W α, mkIsomPt_mem W α⟩, mkIsomPt_fwd, mkIsomPt_bwd, isomPt_ext⟩

/-- Pointwise bijectivity of `mkIsomPt W` from pullback isomorphisms to sections of `M(W)`. -/
private theorem markedPullback_mkIsomPt_bijective
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    (C₁ C₂ : MarkedCurveFamily T₀ n)
    (π₁ : EtalePresentation C₁.space.left.obj) (π₂ : EtalePresentation C₂.space.left.obj)
    (hπ₁ : B.Contains π₁.U) (hπ₂ : B.Contains π₂.U)
    (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
    (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀
      (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
    (σ₁ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶
      (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor))
    (σ₂ : Fin n → (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))) ⟶
      (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor))
    (hσ₁ : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₁ i).app (op W) q).1 =
        (C₁.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom))
    (hσ₂ : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₂ i).app (op W) q).1 =
        (C₂.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom))
    (ev₁ ev₂ : Fin n →
      (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
          (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
          hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))) ⟶
        (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor))
    (M : Subfunctor (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
          (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
            (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
          hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀))))))
    (hev : ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (s),
      let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
      let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
      let Q := yoneda.obj (Over.mk (𝟙 (B.obj hT₀)) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
      let hQ := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))
      let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
      let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
      let φ := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W s
      (ev₁ i).app (op W) s = yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
        (φ.base ≫ σ₁ i) (((Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _).hom_ext _ _) ≫
        φ.morphism) ∧
      (ev₂ i).app (op W) s = (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ ≫
        σ₂ i).app (op W) s)
    (hM_mem : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ) (s),
      s ∈ M.obj W ↔ ∀ i : Fin n, (ev₁ i).app W s = (ev₂ i).app W s)
    (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)
    (mkIsomPt : (C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)) →
      M.toFunctor.obj (op W))
    (mkIsomPt_fwd : ∀ α,
      Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
        (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
        (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
        hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))) W (mkIsomPt α).1 =
      markedPullbackToRelMor B T₀ hT₀ W α.hom.1.left.hom
        (congrArg InducedCategory.Hom.hom (Over.w α.hom.1)))
    (mkIsomPt_bwd : ∀ α,
      Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
        (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
        (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
        hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))) W (mkIsomPt α).1 =
      markedPullbackToRelMor B T₀ hT₀ W α.inv.1.left.hom
        (congrArg InducedCategory.Hom.hom (Over.w α.inv.1)))
    (isomPt_ext : ∀ (s₁ s₂ : (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀
        (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
        (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
        (yoneda.obj (Over.mk (𝟙 (B.obj hT₀))))
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀
          (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor)
        hZ₁ hZ₂ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀))))).obj (op W)),
      Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ _ _ _ _ _ hZ₁ hZ₂ _ W s₁ =
        Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ _ _ _ _ _ hZ₁ hZ₂ _ W s₂ →
      Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ _ _ _ _ _ hZ₁ hZ₂ _ W s₁ =
        Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ _ _ _ _ _ hZ₁ hZ₂ _ W s₂ →
      s₁ = s₂) :
    Function.Bijective mkIsomPt := by
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
  let Q := yoneda.obj termObj
  have hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Q :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj
  let hterm : Limits.IsTerminal Q :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let p₁ : C₁.space.left.obj ⟶ yoneda.obj T₀ := C₁.space.hom.hom
  let p₂ : C₂.space.left.obj ⟶ yoneda.obj T₀ := C₂.space.hom.hom
  let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj p₁).toFunctor
  let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj p₂).toFunctor
  let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
  let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
  let W₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W
  have hW₀ : B.Contains W₀ := W.left.property
  let f := B.inclusion.map W.hom
  let F₁ := Limits.pullback p₁ (yoneda.map f)
  let F₂ := Limits.pullback p₂ (yoneda.map f)
  let q₁ : F₁ ⟶ yoneda.obj W₀ := Limits.pullback.snd p₁ (yoneda.map f)
  let q₂ : F₂ ⟶ yoneda.obj W₀ := Limits.pullback.snd p₂ (yoneda.map f)
  have hF₁_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F₁ :=
    isSheaf_pullback Scheme.fppfTopology p₁ (yoneda.map f) C₁.space.left.property.isSheaf
      (Scheme.fppfTopology.yoneda.obj _).property (Scheme.fppfTopology.yoneda.obj _).property
  have hF₂_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F₂ :=
    isSheaf_pullback Scheme.fppfTopology p₂ (yoneda.map f) C₂.space.left.property.isSheaf
      (Scheme.fppfTopology.yoneda.obj _).property (Scheme.fppfTopology.yoneda.obj _).property
  have pullback_presentation : ∀ (C : MarkedCurveFamily T₀ n)
      (πC : EtalePresentation C.space.left.obj) (hπC : B.Contains πC.U),
      ∃ πW : EtalePresentation
        (Limits.pullback (C.space.hom.hom : C.space.left.obj ⟶ yoneda.obj T₀) (yoneda.map f)),
        B.Contains πW.U := by
    intro C πC hπC
    let qC : C.space.left.obj ⟶ yoneda.obj T₀ := C.space.hom.hom
    let fπ : πC.U ⟶ T₀ := yoneda.preimage (πC.a ≫ qC)
    have hfπ : yoneda.map fπ = πC.a ≫ qC := yoneda.map_preimage _
    let cW : yoneda.obj (Limits.pullback fπ f) ⟶ Limits.pullback qC (yoneda.map f) :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.fst fπ f) ≫ πC.a)
        (yoneda.map (Limits.pullback.snd fπ f)) (by
          rw [Category.assoc, ← hfπ, ← yoneda.map_comp, ← yoneda.map_comp,
            Limits.pullback.condition])
    have sq2 : IsPullback (yoneda.map (Limits.pullback.fst fπ f)) cW πC.a
        (Limits.pullback.fst qC (yoneda.map f)) := by
      have hout : IsPullback (yoneda.map (Limits.pullback.fst fπ f))
          (cW ≫ Limits.pullback.snd _ _) (πC.a ≫ qC) (yoneda.map f) := by
        rw [Limits.pullback.lift_snd, ← hfπ]
        exact (IsPullback.of_hasPullback fπ f).map yoneda
      exact (IsPullback.paste_vert_iff (IsPullback.of_hasPullback _ _)
        (Limits.pullback.lift_fst _ _ _).symm).mp hout
    have hEt : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have hSurj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have hcW : Spaces.EtaleAtlas cW :=
      ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq2 πC.isEtaleAtlas.etale,
       (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq2 πC.isEtaleAtlas.surjective⟩
    exact ⟨⟨Limits.pullback fπ f, cW, hcW⟩,
      Stacks.AlgebraicGeometry.Scheme.size_pullback_lt fπ f hπC W.left.property⟩
  obtain ⟨π₁W, hπ₁W⟩ := pullback_presentation C₁ π₁ hπ₁
  obtain ⟨π₂W, hπ₂W⟩ := pullback_presentation C₂ π₂ hπ₂
  obtain ⟨toRelMor_id, toRelMor_comp⟩ := markedPullbackToRelMor_id_and_comp B T₀ hT₀ (n := n)
  have isPullback_types_ext : ∀ {A B' C D : Type u} {p₁' : A ⟶ B'} {p₂' : A ⟶ C}
      {f' : B' ⟶ D} {g' : C ⟶ D},
      IsPullback p₁' p₂' f' g' → ∀ {x' y' : A}, p₁' x' = p₁' y' → p₂' x' = p₂' y' → x' = y' := by
    intro A B' C D p₁' p₂' f' g' h x' y' h1 h2
    have hhom : (↾fun _ : PUnit.{u + 1} => x') = (↾fun _ : PUnit.{u + 1} => y') :=
      Limits.PullbackCone.IsLimit.hom_ext h.isLimit
        (by ext _; exact h1) (by ext _; exact h2)
    exact congrArg (fun k : PUnit.{u + 1} ⟶ A => k PUnit.unit) hhom
  constructor
  · intro α₁ α₂ hs
    apply Iso.ext
    apply MarkedCurveFamily.hom_ext
    have hfwd_eq : Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPt α₁).1 =
        Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W (mkIsomPt α₂).1 :=
      congrArg (Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W)
        (congrArg Subtype.val hs)
    rw [mkIsomPt_fwd, mkIsomPt_fwd] at hfwd_eq
    have hα₁_snd : α₁.hom.1.left.hom ≫ q₂ = q₁ :=
      congrArg InducedCategory.Hom.hom (Over.w α₁.hom.1)
    have hα₂_snd : α₂.hom.1.left.hom ≫ q₂ = q₁ :=
      congrArg InducedCategory.Hom.hom (Over.w α₂.hom.1)
    obtain ⟨ψ₀, _, huniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B W₀ hW₀
      hF₁_sheaf hF₂_sheaf q₁ q₂ π₁W hπ₁W
      (markedPullbackRelToRest B T₀ hT₀ W (markedPullbackToRelMor B T₀ hT₀ W α₁.hom.1.left.hom hα₁_snd))
    have heq1 : α₁.hom.1.left.hom = ψ₀ :=
      huniq α₁.hom.1.left.hom ⟨hα₁_snd, fun Y s =>
        markedPullbackRelToRest_toRelMor B T₀ hT₀ W α₁.hom.1.left.hom hα₁_snd Y s⟩
    have heq2 : α₂.hom.1.left.hom = ψ₀ :=
      huniq α₂.hom.1.left.hom ⟨hα₂_snd, fun Y s => by
        rw [hfwd_eq]
        exact markedPullbackRelToRest_toRelMor B T₀ hT₀ W α₂.hom.1.left.hom hα₂_snd Y s⟩
    exact heq1.trans heq2.symm
  · intro t
    let φ_rel := Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1
    let ψ_rel := Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1
    obtain ⟨φ, ⟨hφq, hφagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B W₀ hW₀
      hF₁_sheaf hF₂_sheaf q₁ q₂ π₁W hπ₁W (markedPullbackRelToRest B T₀ hT₀ W φ_rel)
    obtain ⟨ψ, ⟨hψq, hψagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B W₀ hW₀
      hF₂_sheaf hF₁_sheaf q₂ q₁ π₂W hπ₂W (markedPullbackRelToRest B T₀ hT₀ W ψ_rel)
    have hto_φ : markedPullbackToRelMor B T₀ hT₀ W φ hφq = φ_rel := by
      apply Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq (hterm.hom_ext _ _)
      ext V p
      apply Subtype.ext
      let v : V.unop ⟶ W := (Limits.pullback.fst (hterm.from (yoneda.obj W)) z₁).app V p
      let u : Z₁.obj V := (Limits.pullback.snd (hterm.from (yoneda.obj W)) z₁).app V p
      let V₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop
      let Y : Stacks.AlgebraicGeometry.BigFppfOver B W₀ hW₀ := Over.mk v.left
      let u_mor : yoneda.obj V₀ ⟶ C₁.space.left.obj := yonedaEquiv.symm u.1
      have hw_u : u_mor ≫ p₁ =
          yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v) ≫ yoneda.map f := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp, yonedaEquiv_yoneda_map]
        exact ((StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ C₁.space.left.obj p₁ V u.1).1 u.2).trans
          (congrArg B.inclusion.map (Over.w v)).symm
      let pt : F₁.obj (op V₀) := yonedaEquiv (Limits.pullback.lift u_mor
        (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v)) hw_u)
      have hpt_mem : pt ∈ (StacksBridge.spaceRestriction B W₀ hW₀ F₁ q₁).obj (op Y) := by
        rw [StacksBridge.mem_spaceRestriction_iff]
        exact (yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_snd u_mor _ hw_u)).trans
            (yonedaEquiv_yoneda_map _))
      have hagr := hφagree (op Y) ⟨pt, hpt_mem⟩
      show (Limits.pullback.fst p₂ (yoneda.map f)).app (op V₀) (φ.app (op V₀) pt) = _
      refine (congrArg ((Limits.pullback.fst p₂ (yoneda.map f)).app (op V₀)) hagr.symm).trans ?_
      dsimp only [markedPullbackRelToRest]
      refine ((yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
          (Equiv.apply_symm_apply _ _))).trans ?_
      have hYT : (Over.mk (Y.hom ≫ W.hom) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) = V.unop := by
        cases V with | op V' =>
        cases V' with | mk Vl Vh =>
        dsimp only [Y]
        congr 1
        exact Over.w v
      let hYT_inv : V.unop ⟶ Over.mk (Y.hom ≫ W.hom) := eqToHom hYT.symm
      have hYT_left : hYT_inv.left = 𝟙 V.unop.left := by
        rw [Over.eqToHom_left]
        rfl
      have hYT_sch : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hYT_inv = 𝟙 V₀ := by
        change B.inclusion.map hYT_inv.left = 𝟙 _
        rw [hYT_left, B.inclusion.map_id]
      have hZ₂_id : ∀ a : Z₂.obj (op (Over.mk (Y.hom ≫ W.hom))), a.1 = (Z₂.map hYT_inv.op a).1 := fun a =>
        ((ConcreteCategory.congr_hom
            ((congrArg C₂.space.left.obj.map ((congrArg Quiver.Hom.op hYT_sch).trans op_id)).trans
              (C₂.space.left.obj.map_id (op V₀))) (a.1 : C₂.space.left.obj.obj (op V₀))).trans
          (types_id_apply (C₂.space.left.obj.obj (op V₀)) (a.1 : C₂.space.left.obj.obj (op V₀)))).symm
      refine (hZ₂_id _).trans
        ((congrArg Subtype.val (NatTrans.naturality_apply φ_rel.morphism hYT_inv.op _)).symm.trans
          (congrArg (fun x => (φ_rel.morphism.app V x).1) ?_))
      have hPBP := (IsPullback.of_hasPullback φ_rel.base z₁).map
        ((evaluation _ _).obj V)
      refine isPullback_types_ext hPBP ?_ ?_
      · change (Limits.pullback.fst φ_rel.base z₁).app V _ =
            (Limits.pullback.fst φ_rel.base z₁).app V
              ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base) rfl).hom.app V p)
        rw [NatTrans.naturality_apply (Limits.pullback.fst φ_rel.base z₁)]
        have h1l : (Limits.pullback.fst φ_rel.base z₁).app V
            ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base) rfl).hom.app V p) = v :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_fst z₁
              (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base)) V) p
        refine Eq.trans ?_ h1l.symm
        refine Eq.trans (congrArg ((yoneda.obj W).map hYT_inv.op)
          (a₂ := (Over.homMk Y.hom rfl : Over.mk (Y.hom ≫ W.hom) ⟶ W)) ?_) ?_
        · exact (yonedaEquiv_comp _ _).symm.trans
            ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ (Over.mk (Y.hom ≫ W.hom)) (yoneda.obj W))
                (Limits.pullback.lift_fst (f := φ_rel.base) (g := z₁) _ _ _)).trans
              (yonedaEquiv_yoneda_map _))
        · apply Over.OverMorphism.ext
          show hYT_inv.left ≫ v.left = v.left
          rw [hYT_left, Category.id_comp]
      · change (Limits.pullback.snd φ_rel.base z₁).app V _ =
            (Limits.pullback.snd φ_rel.base z₁).app V
              ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base) rfl).hom.app V p)
        rw [NatTrans.naturality_apply (Limits.pullback.snd φ_rel.base z₁)]
        have h1r : (Limits.pullback.snd φ_rel.base z₁).app V
            ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base) rfl).hom.app V p) = u :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_snd z₁
              (hterm.hom_ext (hterm.from (yoneda.obj W)) φ_rel.base)) V) p
        refine Eq.trans ?_ h1r.symm
        apply Subtype.ext
        have hZ₁_id_φ : ∀ a : Z₁.obj (op (Over.mk (Y.hom ≫ W.hom))), a.1 = (Z₁.map hYT_inv.op a).1 := fun a =>
          ((ConcreteCategory.congr_hom
              ((congrArg C₁.space.left.obj.map ((congrArg Quiver.Hom.op hYT_sch).trans op_id)).trans
                (C₁.space.left.obj.map_id (op V₀))) (a.1 : C₁.space.left.obj.obj (op V₀))).trans
            (types_id_apply (C₁.space.left.obj.obj (op V₀)) (a.1 : C₁.space.left.obj.obj (op V₀)))).symm
        have hfst_pt : (Limits.pullback.fst p₁ (yoneda.map f)).app (op V₀) pt = u.1 :=
          (yonedaEquiv_comp _ _).symm.trans
            ((congrArg yonedaEquiv (Limits.pullback.lift_fst u_mor _ hw_u)).trans
              (Equiv.apply_symm_apply _ _))
        refine (hZ₁_id_φ _).symm.trans (Eq.trans ?_ hfst_pt)
        exact congrArg Subtype.val ((yonedaEquiv_comp _ _).symm.trans
          ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ (Over.mk (Y.hom ≫ W.hom)) Z₁)
              (Limits.pullback.lift_snd (f := φ_rel.base) (g := z₁) _ _ _)).trans
            (Equiv.apply_symm_apply _ _)))
    have hto_ψ : markedPullbackToRelMor B T₀ hT₀ W ψ hψq = ψ_rel := by
      apply Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq (hterm.hom_ext _ _)
      ext V p
      apply Subtype.ext
      let v : V.unop ⟶ W := (Limits.pullback.fst (hterm.from (yoneda.obj W)) z₂).app V p
      let u : Z₂.obj V := (Limits.pullback.snd (hterm.from (yoneda.obj W)) z₂).app V p
      let V₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop
      let Y : Stacks.AlgebraicGeometry.BigFppfOver B W₀ hW₀ := Over.mk v.left
      let u_mor : yoneda.obj V₀ ⟶ C₂.space.left.obj := yonedaEquiv.symm u.1
      have hw_u : u_mor ≫ p₂ =
          yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v) ≫ yoneda.map f := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yoneda.map_comp, yonedaEquiv_yoneda_map]
        exact ((StacksBridge.mem_spaceRestriction_iff B T₀ hT₀ C₂.space.left.obj p₂ V u.1).1 u.2).trans
          (congrArg B.inclusion.map (Over.w v)).symm
      let pt : F₂.obj (op V₀) := yonedaEquiv (Limits.pullback.lift u_mor
        (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map v)) hw_u)
      have hpt_mem : pt ∈ (StacksBridge.spaceRestriction B W₀ hW₀ F₂ q₂).obj (op Y) := by
        rw [StacksBridge.mem_spaceRestriction_iff]
        exact (yonedaEquiv_comp _ _).symm.trans
          ((congrArg yonedaEquiv (Limits.pullback.lift_snd u_mor _ hw_u)).trans
            (yonedaEquiv_yoneda_map _))
      have hagr := hψagree (op Y) ⟨pt, hpt_mem⟩
      show (Limits.pullback.fst p₁ (yoneda.map f)).app (op V₀) (ψ.app (op V₀) pt) = _
      refine (congrArg ((Limits.pullback.fst p₁ (yoneda.map f)).app (op V₀)) hagr.symm).trans ?_
      dsimp only [markedPullbackRelToRest]
      refine ((yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (Limits.pullback.lift_fst _ _ _)).trans
          (Equiv.apply_symm_apply _ _))).trans ?_
      have hYT : (Over.mk (Y.hom ≫ W.hom) : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) = V.unop := by
        cases V with | op V' =>
        cases V' with | mk Vl Vh =>
        dsimp only [Y]
        congr 1
        exact Over.w v
      let hYT_inv : V.unop ⟶ Over.mk (Y.hom ≫ W.hom) := eqToHom hYT.symm
      have hYT_left : hYT_inv.left = 𝟙 V.unop.left := by
        rw [Over.eqToHom_left]
        rfl
      have hYT_sch : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hYT_inv = 𝟙 V₀ := by
        change B.inclusion.map hYT_inv.left = 𝟙 _
        rw [hYT_left, B.inclusion.map_id]
      have hZ₁_id : ∀ a : Z₁.obj (op (Over.mk (Y.hom ≫ W.hom))), a.1 = (Z₁.map hYT_inv.op a).1 := fun a =>
        ((ConcreteCategory.congr_hom
            ((congrArg C₁.space.left.obj.map ((congrArg Quiver.Hom.op hYT_sch).trans op_id)).trans
              (C₁.space.left.obj.map_id (op V₀))) (a.1 : C₁.space.left.obj.obj (op V₀))).trans
          (types_id_apply (C₁.space.left.obj.obj (op V₀)) (a.1 : C₁.space.left.obj.obj (op V₀)))).symm
      refine (hZ₁_id _).trans
        ((congrArg Subtype.val (NatTrans.naturality_apply ψ_rel.morphism hYT_inv.op _)).symm.trans
          (congrArg (fun x => (ψ_rel.morphism.app V x).1) ?_))
      have hPBP := (IsPullback.of_hasPullback ψ_rel.base z₂).map
        ((evaluation _ _).obj V)
      refine isPullback_types_ext hPBP ?_ ?_
      · change (Limits.pullback.fst ψ_rel.base z₂).app V _ =
            (Limits.pullback.fst ψ_rel.base z₂).app V
              ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base) rfl).hom.app V p)
        rw [NatTrans.naturality_apply (Limits.pullback.fst ψ_rel.base z₂)]
        have h1l : (Limits.pullback.fst ψ_rel.base z₂).app V
            ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base) rfl).hom.app V p) = v :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_fst z₂
              (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base)) V) p
        refine Eq.trans ?_ h1l.symm
        refine Eq.trans (congrArg ((yoneda.obj W).map hYT_inv.op)
          (a₂ := (Over.homMk Y.hom rfl : Over.mk (Y.hom ≫ W.hom) ⟶ W)) ?_) ?_
        · exact (yonedaEquiv_comp _ _).symm.trans
            ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ (Over.mk (Y.hom ≫ W.hom)) (yoneda.obj W))
                (Limits.pullback.lift_fst (f := ψ_rel.base) (g := z₂) _ _ _)).trans
              (yonedaEquiv_yoneda_map _))
        · apply Over.OverMorphism.ext
          show hYT_inv.left ≫ v.left = v.left
          rw [hYT_left, Category.id_comp]
      · change (Limits.pullback.snd ψ_rel.base z₂).app V _ =
            (Limits.pullback.snd ψ_rel.base z₂).app V
              ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base) rfl).hom.app V p)
        rw [NatTrans.naturality_apply (Limits.pullback.snd ψ_rel.base z₂)]
        have h1r : (Limits.pullback.snd ψ_rel.base z₂).app V
            ((Limits.pullback.congrHom (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base) rfl).hom.app V p) = u :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_snd z₂
              (hterm.hom_ext (hterm.from (yoneda.obj W)) ψ_rel.base)) V) p
        refine Eq.trans ?_ h1r.symm
        apply Subtype.ext
        have hZ₂_id_ψ : ∀ a : Z₂.obj (op (Over.mk (Y.hom ≫ W.hom))), a.1 = (Z₂.map hYT_inv.op a).1 := fun a =>
          ((ConcreteCategory.congr_hom
              ((congrArg C₂.space.left.obj.map ((congrArg Quiver.Hom.op hYT_sch).trans op_id)).trans
                (C₂.space.left.obj.map_id (op V₀))) (a.1 : C₂.space.left.obj.obj (op V₀))).trans
            (types_id_apply (C₂.space.left.obj.obj (op V₀)) (a.1 : C₂.space.left.obj.obj (op V₀)))).symm
        have hfst_pt : (Limits.pullback.fst p₂ (yoneda.map f)).app (op V₀) pt = u.1 :=
          (yonedaEquiv_comp _ _).symm.trans
            ((congrArg yonedaEquiv (Limits.pullback.lift_fst u_mor _ hw_u)).trans
              (Equiv.apply_symm_apply _ _))
        refine (hZ₂_id_ψ _).symm.trans (Eq.trans ?_ hfst_pt)
        exact congrArg Subtype.val ((yonedaEquiv_comp _ _).symm.trans
          ((congrArg (@yonedaEquiv (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) _ (Over.mk (Y.hom ≫ W.hom)) Z₂)
              (Limits.pullback.lift_snd (f := ψ_rel.base) (g := z₂) _ _ _)).trans
            (Equiv.apply_symm_apply _ _)))
    have hφψ : φ ≫ ψ = 𝟙 F₁ := by
      have hcomp_rel : markedPullbackToRelMor B T₀ hT₀ W (φ ≫ ψ)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψq).trans hφq)) =
          markedPullbackToRelMor B T₀ hT₀ W (𝟙 F₁) (Category.id_comp _) := by
        refine (toRelMor_comp W φ ψ hφq hψq).symm.trans (Eq.trans ?_ (toRelMor_id W).symm)
        have hcb := Stacks.AlgebraicGeometry.Space.relativeIsom_forward_comp_backward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1
        have h1 : Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp (markedPullbackToRelMor B T₀ hT₀ W φ hφq)
              (markedPullbackToRelMor B T₀ hT₀ W ψ hψq) rfl =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp φ_rel ψ_rel
              (Stacks.AlgebraicGeometry.Space.relativeIsom_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1) := by
          have hstep : ∀ (a : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ (yoneda.obj W))
              (b : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ (yoneda.obj W))
              (hab : a.base = b.base),
              a = φ_rel → b = ψ_rel →
              Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp a b hab =
                Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp φ_rel ψ_rel
                  (Stacks.AlgebraicGeometry.Space.relativeIsom_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1) := by
            rintro a b hab rfl rfl
            rfl
          exact hstep _ _ rfl hto_φ hto_ψ
        rw [h1, hcb]
        exact Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq (hterm.hom_ext _ _)
          (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_snd z₁ (hterm.hom_ext _ _)).symm
      obtain ⟨_, _, huniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B W₀ hW₀
        hF₁_sheaf hF₁_sheaf q₁ q₁ π₁W hπ₁W
        (markedPullbackRelToRest B T₀ hT₀ W (markedPullbackToRelMor B T₀ hT₀ W (𝟙 F₁) (Category.id_comp _)))
      have h1 := huniq (φ ≫ ψ) ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψq).trans hφq), fun Y s => by
        rw [← hcomp_rel]
        exact markedPullbackRelToRest_toRelMor B T₀ hT₀ W (φ ≫ ψ) _ Y s⟩
      have h2 := huniq (𝟙 F₁) ⟨Category.id_comp _, fun Y s =>
        markedPullbackRelToRest_toRelMor B T₀ hT₀ W (𝟙 F₁) (Category.id_comp _) Y s⟩
      exact h1.trans h2.symm
    have hψφ : ψ ≫ φ = 𝟙 F₂ := by
      have hcomp_rel : markedPullbackToRelMor B T₀ hT₀ W (ψ ≫ φ)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφq).trans hψq)) =
          markedPullbackToRelMor B T₀ hT₀ W (𝟙 F₂) (Category.id_comp _) := by
        refine (toRelMor_comp W ψ φ hψq hφq).symm.trans (Eq.trans ?_ (toRelMor_id W).symm)
        have hcb := Stacks.AlgebraicGeometry.Space.relativeIsom_backward_comp_forward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1
        have h1 : Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp (markedPullbackToRelMor B T₀ hT₀ W ψ hψq)
              (markedPullbackToRelMor B T₀ hT₀ W φ hφq) rfl =
            Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp ψ_rel φ_rel
              (Stacks.AlgebraicGeometry.Space.relativeIsom_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1).symm := by
          have hstep : ∀ (a : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ (yoneda.obj W))
              (b : Stacks.AlgebraicGeometry.Space.RelativeMorphism B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ (yoneda.obj W))
              (hab : a.base = b.base),
              a = ψ_rel → b = φ_rel →
              Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp a b hab =
                Stacks.AlgebraicGeometry.Space.RelativeMorphism.comp ψ_rel φ_rel
                  (Stacks.AlgebraicGeometry.Space.relativeIsom_base_eq B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W t.1).symm := by
            rintro a b hab rfl rfl
            rfl
          exact hstep _ _ rfl hto_ψ hto_φ
        rw [h1, hcb]
        exact Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq (hterm.hom_ext _ _)
          (Stacks.CategoryTheory.Limits.pullback.congrHom_hom_snd z₂ (hterm.hom_ext _ _)).symm
      obtain ⟨_, _, huniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction B W₀ hW₀
        hF₂_sheaf hF₂_sheaf q₂ q₂ π₂W hπ₂W
        (markedPullbackRelToRest B T₀ hT₀ W (markedPullbackToRelMor B T₀ hT₀ W (𝟙 F₂) (Category.id_comp _)))
      have h1 := huniq (ψ ≫ φ) ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφq).trans hψq), fun Y s => by
        rw [← hcomp_rel]
        exact markedPullbackRelToRest_toRelMor B T₀ hT₀ W (ψ ≫ φ) _ Y s⟩
      have h2 := huniq (𝟙 F₂) ⟨Category.id_comp _, fun Y s =>
        markedPullbackRelToRest_toRelMor B T₀ hT₀ W (𝟙 F₂) (Category.id_comp _) Y s⟩
      exact h1.trans h2.symm
    have hφ_mark : ∀ i : Fin n,
        ((C₁.pullback f).marking i).hom ≫ φ = ((C₂.pullback f).marking i).hom := by
      intro i
      apply Limits.pullback.hom_ext
      · have hev_eq : (ev₁ i).app (op W) t.1 = (ev₂ i).app (op W) t.1 :=
          (hM_mem (op W) t.1).1 t.2 i
        rw [(hev i W t.1).1, (hev i W t.1).2] at hev_eq
        have hev_val := (congrArg Subtype.val hev_eq).trans (hσ₂ i W _)
        have h1 : (yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
            (φ_rel.base ≫ σ₁ i) (hterm.hom_ext _ _) ≫ φ_rel.morphism)).1 =
            (C₂.marking i).hom.app (op W₀) f := hev_val
        rw [← hto_φ] at h1
        apply (@yonedaEquiv Scheme _ W₀ C₂.space.left.obj).injective
        have hR : (@yonedaEquiv Scheme _ W₀ C₂.space.left.obj)
            (((C₂.pullback f).marking i).hom ≫ Limits.pullback.fst p₂ (yoneda.map f)) =
            (C₂.marking i).hom.app (op W₀) f :=
          (congrArg (@yonedaEquiv Scheme _ W₀ C₂.space.left.obj)
            (Limits.pullback.lift_fst _ _ _)).trans
            (by change (C₂.marking i).hom.app (op W₀) (𝟙 W₀ ≫ f) = _; rw [Category.id_comp])
        refine Eq.trans ?_ (h1.trans hR.symm)
        refine Eq.trans ?_ (congrArg Subtype.val (yonedaEquiv_comp _ _)).symm
        change (Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀)
            (φ.app (op W₀) (yonedaEquiv ((C₁.pullback f).marking i).hom)) =
          (Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀)
            (φ.app (op W₀) (yonedaEquiv (Limits.pullback.lift _ _ _)))
        refine congrArg ((Limits.pullback.fst p₂ (yoneda.map f)).app (op W₀))
          (congrArg (φ.app (op W₀)) ?_)
        apply yonedaEquiv.symm.injective
        refine (Equiv.symm_apply_apply _ _).trans
          (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm)
        apply Limits.pullback.hom_ext
        · apply (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj).injective
          have h1_fst : ((C₁.pullback f).marking i).hom ≫ Limits.pullback.fst p₁ (yoneda.map f) =
              yoneda.map f ≫ (C₁.marking i).hom := Limits.pullback.lift_fst _ _ _
          have hL_fst : (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj)
              (((C₁.pullback f).marking i).hom ≫ Limits.pullback.fst p₁ (yoneda.map f)) =
              (C₁.marking i).hom.app (op W₀) f :=
            (congrArg (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj) h1_fst).trans
              (by change (C₁.marking i).hom.app (op W₀) (𝟙 W₀ ≫ f) = _; rw [Category.id_comp])
          have hsnd_val : ((Limits.pullback.snd (hterm.from (yoneda.obj W)) z₁).app (op W)
              (yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
                ((markedPullbackToRelMor B T₀ hT₀ W φ hφq).base ≫ σ₁ i) (hterm.hom_ext _ _)))).1 =
              (C₁.marking i).hom.app (op W₀) f :=
            (congrArg Subtype.val ((yonedaEquiv_comp _ _).symm.trans
              (congrArg yonedaEquiv (Limits.pullback.lift_snd
                (f := hterm.from (yoneda.obj W)) (g := z₁)
                (𝟙 (yoneda.obj W)) ((markedPullbackToRelMor B T₀ hT₀ W φ hφq).base ≫ σ₁ i)
                (hterm.hom_ext _ _))))).trans (hσ₁ i W _)
          exact hL_fst.trans (((congrArg (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj)
            (Limits.pullback.lift_fst _ _ _)).trans
            ((Equiv.apply_symm_apply (@yonedaEquiv Scheme _ W₀ C₁.space.left.obj) _).trans
              hsnd_val)).symm)
        · apply (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀)).injective
          have h1_snd : ((C₁.pullback f).marking i).hom ≫ Limits.pullback.snd p₁ (yoneda.map f) = 𝟙 _ :=
            Limits.pullback.lift_snd _ _ _
          have hfst_val : (Limits.pullback.fst (hterm.from (yoneda.obj W)) z₁).app (op W)
              (yonedaEquiv (Limits.pullback.lift (𝟙 (yoneda.obj W))
                ((markedPullbackToRelMor B T₀ hT₀ W φ hφq).base ≫ σ₁ i) (hterm.hom_ext _ _))) = 𝟙 W :=
            (yonedaEquiv_comp _ _).symm.trans
              ((congrArg yonedaEquiv (Limits.pullback.lift_fst
                (f := hterm.from (yoneda.obj W)) (g := z₁)
                (𝟙 (yoneda.obj W)) ((markedPullbackToRelMor B T₀ hT₀ W φ hφq).base ≫ σ₁ i)
                (hterm.hom_ext _ _))).trans
                (by simp [yonedaEquiv]))
          exact ((congrArg (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀)) h1_snd).trans
            (rfl : (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀)) (𝟙 _) = 𝟙 W₀)).trans
            (((congrArg (@yonedaEquiv Scheme _ W₀ (yoneda.obj W₀))
                (Limits.pullback.lift_snd _ _ _)).trans
              ((yonedaEquiv_yoneda_map _).trans
                ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hfst_val).trans
                  (CategoryTheory.Functor.map_id (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀) W)))).symm)
      · exact ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hφq).trans (Limits.pullback.lift_snd _ _ _))).trans
          (Limits.pullback.lift_snd _ _ _).symm
    have hψ_mark : ∀ i : Fin n,
        ((C₂.pullback f).marking i).hom ≫ ψ = ((C₁.pullback f).marking i).hom := fun i =>
      (congrArg (· ≫ ψ) (hφ_mark i).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφψ).trans (Category.comp_id _)))
    let α : C₁.pullback f ≅ C₂.pullback f :=
      { hom := MarkedCurveFamily.homMk φ hφq hφ_mark
        inv := MarkedCurveFamily.homMk ψ hψq hψ_mark
        hom_inv_id := MarkedCurveFamily.hom_ext hφψ
        inv_hom_id := MarkedCurveFamily.hom_ext hψφ }
    refine ⟨α, ?_⟩
    apply Subtype.ext
    apply isomPt_ext
    · rw [mkIsomPt_fwd]
      exact hto_φ
    · rw [mkIsomPt_bwd]
      exact hto_ψ

/-- Naturality of the underlying presheaf isomorphisms of `(markedCurveStack n).presheafHom x y`
under restriction along a morphism of `T₀`-schemes. -/
private theorem markedIsom_pullHom_left_hom
    (T₀ : Scheme.{u}) (n : ℕ) (x y : (markedCurveStack n).obj ⟨op T₀⟩)
    {W₁₀ W₂₀ : Scheme.{u}} (f₁ : W₁₀ ⟶ T₀) (g₀ : W₂₀ ⟶ W₁₀)
    (f₂ : W₂₀ ⟶ T₀) (hw : g₀ ≫ f₁ = f₂)
    (α : ((markedCurveStack n).presheafHom x y).obj (op (Over.mk f₁))) :
    let C₁ : MarkedCurveFamily T₀ n :=
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of
    let C₂ : MarkedCurveFamily T₀ n :=
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of
    let p₁ : C₁.space.left.obj ⟶ yoneda.obj T₀ := C₁.space.hom.hom
    let p₂ : C₂.space.left.obj ⟶ yoneda.obj T₀ := C₂.space.hom.hom
    let β₁ := ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α).hom.iso
    let β₂ := ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)).map
      (((markedCurveStack n).presheafHom x y).map (Over.homMk g₀ hw : Over.mk f₂ ⟶ Over.mk f₁).op α)).hom.iso
    β₂.hom.1.left.hom ≫ Limits.pullback.fst p₂ (yoneda.map f₂) =
      Limits.pullback.lift (Limits.pullback.fst p₁ (yoneda.map f₂))
        (Limits.pullback.snd p₁ (yoneda.map f₂) ≫ yoneda.map g₀)
        ((Limits.pullback.condition (f := p₁) (g := yoneda.map f₂)).trans
          (by
            change _ = (Limits.pullback.snd p₁ (yoneda.map f₂) ≫ yoneda.map g₀) ≫ yoneda.map f₁
            rw [Category.assoc, ← yoneda.map_comp, hw])) ≫
        β₁.hom.1.left.hom ≫ Limits.pullback.fst p₂ (yoneda.map f₁) ∧
    β₂.inv.1.left.hom ≫ Limits.pullback.fst p₁ (yoneda.map f₂) =
      Limits.pullback.lift (Limits.pullback.fst p₂ (yoneda.map f₂))
        (Limits.pullback.snd p₂ (yoneda.map f₂) ≫ yoneda.map g₀)
        ((Limits.pullback.condition (f := p₂) (g := yoneda.map f₂)).trans
          (by
            change _ = (Limits.pullback.snd p₂ (yoneda.map f₂) ≫ yoneda.map g₀) ≫ yoneda.map f₁
            rw [Category.assoc, ← yoneda.map_comp, hw])) ≫
        β₁.inv.1.left.hom ≫ Limits.pullback.fst p₁ (yoneda.map f₁) := by
  intro C₁ C₂ p₁ p₂
  subst hw
  have hmc_eq : (markedCurveStack.{u} n).mapComp' f₁.op.toLoc g₀.op.toLoc (g₀ ≫ f₁).op.toLoc rfl =
      (markedCurveStack.{u} n).mapComp f₁.op.toLoc g₀.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  have hβ₂ : ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)).map
      (((markedCurveStack n).presheafHom x y).map (Over.homMk g₀ rfl : Over.mk (g₀ ≫ f₁) ⟶ Over.mk f₁).op α)).hom.iso =
      ((MarkedCurveFamily.pullbackCompIso f₁ g₀ n).app C₁) ≪≫
        ((MarkedCurveFamily.pullbackFunctor g₀ n).mapIso
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α).hom.iso) ≪≫
        ((MarkedCurveFamily.pullbackCompIso f₁ g₀ n).app C₂).symm := by
    have h1 : (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)).map
        (((markedCurveStack n).presheafHom x y).map (Over.homMk g₀ rfl : Over.mk (g₀ ≫ f₁) ⟶ Over.mk f₁).op α) =
        (((markedCurveFamilies.{u} n).mapComp f₁.op.toLoc g₀.op.toLoc).hom.toNatTrans.app
            ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x)) ≫
          ((markedCurveFamilies.{u} n).map g₀.op.toLoc).toFunctor.map
            ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α) ≫
          (((markedCurveFamilies.{u} n).mapComp f₁.op.toLoc g₀.op.toLoc).inv.toNatTrans.app
            ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y)) := by
      change (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)).map
        (((markedCurveStack.{u} n).mapComp' f₁.op.toLoc g₀.op.toLoc (g₀ ≫ f₁).op.toLoc rfl).hom.toNatTrans.app x ≫
          ((markedCurveStack.{u} n).map g₀.op.toLoc).toFunctor.map α ≫
          ((markedCurveStack.{u} n).mapComp' f₁.op.toLoc g₀.op.toLoc (g₀ ≫ f₁).op.toLoc rfl).inv.toNatTrans.app y) = _
      rw [hmc_eq]
      refine (Functor.map_comp (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)) _ _).trans ?_
      refine congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) ?_
      refine (Functor.map_comp (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₂₀⟩)) _ _).trans ?_
      exact congrArg₂ (· ≫ ·) (shrinkHoms_inverse_map_functor_map _) (shrinkHoms_inverse_map_functor_map _)
    exact congrArg (fun k => k.hom.iso) h1
  have hcomp_eq : ∀ {Ca Cb : MarkedCurveFamily T₀ n} (φ : Ca.pullback f₁ ⟶ Cb.pullback f₁),
      ((MarkedCurveFamily.pullbackCompIso f₁ g₀ n).hom.app Ca ≫
        (MarkedCurveFamily.pullbackFunctor g₀ n).map φ ≫
        (MarkedCurveFamily.pullbackCompIso f₁ g₀ n).inv.app Cb).1.left.hom ≫
        Limits.pullback.fst Cb.space.hom.hom (AlgSpace.ofScheme.map (g₀ ≫ f₁)).hom =
      Limits.pullback.lift (Limits.pullback.fst Ca.space.hom.hom (AlgSpace.ofScheme.map (g₀ ≫ f₁)).hom)
        (Limits.pullback.snd Ca.space.hom.hom (AlgSpace.ofScheme.map (g₀ ≫ f₁)).hom ≫
          (AlgSpace.ofScheme.map g₀).hom)
        (by
          rw [Limits.pullback.condition, Category.assoc]
          change Limits.pullback.snd Ca.space.hom.hom (yoneda.map (g₀ ≫ f₁)) ≫ yoneda.map (g₀ ≫ f₁) =
            Limits.pullback.snd Ca.space.hom.hom (yoneda.map (g₀ ≫ f₁)) ≫ yoneda.map g₀ ≫ yoneda.map f₁
          rw [yoneda.map_comp]) ≫
        φ.1.left.hom ≫ Limits.pullback.fst Cb.space.hom.hom (AlgSpace.ofScheme.map f₁).hom := by
    intro Ca Cb φ
    simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.pullbackCompIso,
      MarkedCurveFamily.pullbackFunctor, MarkedCurveFamily.homMk, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, Over.homMk_left]
    dsimp only [MarkedCurveFamily.pullback]
    rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst]
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ φ.1.left.hom (𝟙 _) (𝟙 _) _ _)).trans
        (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Limits.pullback.lift_fst _ _ _))
  constructor
  · rw [hβ₂]
    exact hcomp_eq ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α).hom.iso.hom
  · rw [hβ₂]
    change (((MarkedCurveFamily.pullbackCompIso f₁ g₀ n).hom.app C₂ ≫
      (MarkedCurveFamily.pullbackFunctor g₀ n).map
        ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α).hom.iso.inv) ≫
      (MarkedCurveFamily.pullbackCompIso f₁ g₀ n).inv.app C₁).1.left.hom ≫ _ = _
    refine (congrArg (fun k : C₂.pullback (g₀ ≫ f₁) ⟶ C₁.pullback (g₀ ≫ f₁) =>
      k.1.left.hom ≫ Limits.pullback.fst p₁ (yoneda.map (g₀ ≫ f₁))) (Category.assoc _ _ _)).trans
      (hcomp_eq ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op W₁₀⟩)).map α).hom.iso.inv)

/-- `markedPullbackToRelMor` commutes with restriction along `g : W₂ ⟶ W₁` in `BigFppfOver B T₀ hT₀`. -/
private theorem markedPullbackToRelMor_restrict
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀) {n : ℕ}
    {Ca Cb : MarkedCurveFamily T₀ n} {W₁ W₂ : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀} (g : W₂ ⟶ W₁)
    (φ₁ : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W₁.hom)) ⟶
      Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W₁.hom)))
    (φ₂ : Limits.pullback (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W₂.hom)) ⟶
      Limits.pullback (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
        (yoneda.map (B.inclusion.map W₂.hom)))
    (hφ₁ : φ₁ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _)
    (hφ₂ : φ₂ ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _)
    (hcomm : φ₂ ≫ Limits.pullback.fst (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
          (yoneda.map (B.inclusion.map W₂.hom)) =
        Limits.pullback.lift
          (Limits.pullback.fst (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
            (yoneda.map (B.inclusion.map W₂.hom)))
          (Limits.pullback.snd (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀)
            (yoneda.map (B.inclusion.map W₂.hom)) ≫
            yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g))
          ((Limits.pullback.condition (f := (Ca.space.hom.hom : Ca.space.left.obj ⟶ yoneda.obj T₀))
              (g := yoneda.map (B.inclusion.map W₂.hom))).trans
            (by
              change _ = (Limits.pullback.snd _ _ ≫ yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g)) ≫
                yoneda.map (B.inclusion.map W₁.hom)
              rw [Category.assoc, ← yoneda.map_comp]
              exact congrArg (Limits.pullback.snd _ _ ≫ yoneda.map ·)
                (congrArg B.inclusion.map (Over.w g)).symm)) ≫
          φ₁ ≫ Limits.pullback.fst (Cb.space.hom.hom : Cb.space.left.obj ⟶ yoneda.obj T₀)
            (yoneda.map (B.inclusion.map W₁.hom))) :
    markedPullbackToRelMor B T₀ hT₀ W₂ φ₂ hφ₂ =
      Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g)
        (markedPullbackToRelMor B T₀ hT₀ W₁ φ₁ hφ₁) := by
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
  let Q := yoneda.obj termObj
  let hterm : Limits.IsTerminal Q :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let pa : Ca.space.left.obj ⟶ yoneda.obj T₀ := Ca.space.hom.hom
  let pb : Cb.space.left.obj ⟶ yoneda.obj T₀ := Cb.space.hom.hom
  let Za := (StacksBridge.spaceRestriction B T₀ hT₀ Ca.space.left.obj pa).toFunctor
  let za := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Za
  apply Stacks.AlgebraicGeometry.Space.RelativeMorphism.ext_of_base_eq (hterm.hom_ext _ _)
  ext V p
  apply Subtype.ext
  let V₀ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj V.unop
  have h3 : ∀ q, (Limits.pullback.fst pb (yoneda.map (B.inclusion.map W₂.hom))).app (op V₀)
      (φ₂.app (op V₀) q) =
      (Limits.pullback.fst pb (yoneda.map (B.inclusion.map W₁.hom))).app (op V₀)
        (φ₁.app (op V₀)
          ((Limits.pullback.lift
            (Limits.pullback.fst pa (yoneda.map (B.inclusion.map W₂.hom)))
            (Limits.pullback.snd pa (yoneda.map (B.inclusion.map W₂.hom)) ≫
              yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g)) _).app (op V₀) q)) := fun q =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op V₀)) q
  change (Limits.pullback.fst pb (yoneda.map (B.inclusion.map W₂.hom))).app (op V₀)
      (φ₂.app (op V₀) _) = _
  refine (h3 _).trans ?_
  refine congrArg ((Limits.pullback.fst pb (yoneda.map (B.inclusion.map W₁.hom))).app (op V₀))
    (congrArg (φ₁.app (op V₀)) ?_)
  rw [← yonedaEquiv_comp]
  congr 1
  apply Limits.pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      (Limits.pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (Limits.pullback.lift_fst _ _ _).symm)
    have hsnd_nat : (Limits.pullback.congrHom
          (hterm.hom_ext (hterm.from (yoneda.obj W₂)) (yoneda.map g ≫ hterm.from (yoneda.obj W₁)))
          (rfl : za = za)).hom ≫
        Limits.pullback.map
          (yoneda.map g ≫ hterm.from (yoneda.obj W₁)) za
          (hterm.from (yoneda.obj W₁)) za
          (yoneda.map g) (𝟙 Za) (𝟙 Q) (Category.comp_id _)
          ((Category.comp_id za).trans (Category.id_comp za).symm) ≫
        Limits.pullback.snd (hterm.from (yoneda.obj W₁)) za =
        Limits.pullback.snd (hterm.from (yoneda.obj W₂)) za := by
      rw [Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id, Stacks.CategoryTheory.Limits.pullback.congrHom_hom_snd]
    have hsnd_r : ((Limits.pullback.snd (hterm.from (yoneda.obj W₁)) za).app V
        ((Limits.pullback.map
          (yoneda.map g ≫ hterm.from (yoneda.obj W₁)) za
          (hterm.from (yoneda.obj W₁)) za
          (yoneda.map g) (𝟙 Za) (𝟙 Q) (Category.comp_id _)
          ((Category.comp_id za).trans (Category.id_comp za).symm)).app V
          ((Limits.pullback.congrHom
            (hterm.hom_ext (hterm.from (yoneda.obj W₂)) (yoneda.map g ≫ hterm.from (yoneda.obj W₁)))
            (rfl : za = za)).hom.app V p))).1 =
        ((Limits.pullback.snd (hterm.from (yoneda.obj W₂)) za).app V p).1 :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd_nat V) p)
    exact congrArg (fun x => (yonedaEquiv.symm x : yoneda.obj V₀ ⟶ Ca.space.left.obj)) hsnd_r.symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
      (Limits.pullback.lift_snd_assoc _ _ _ _))).trans
        (Eq.trans ?_ (Limits.pullback.lift_snd _ _ _).symm)
    have hfst_nat : (Limits.pullback.congrHom
          (hterm.hom_ext (hterm.from (yoneda.obj W₂)) (yoneda.map g ≫ hterm.from (yoneda.obj W₁)))
          (rfl : za = za)).hom ≫
        Limits.pullback.map
          (yoneda.map g ≫ hterm.from (yoneda.obj W₁)) za
          (hterm.from (yoneda.obj W₁)) za
          (yoneda.map g) (𝟙 Za) (𝟙 Q) (Category.comp_id _)
          ((Category.comp_id za).trans (Category.id_comp za).symm) ≫
        Limits.pullback.fst (hterm.from (yoneda.obj W₁)) za =
        Limits.pullback.fst (hterm.from (yoneda.obj W₂)) za ≫ yoneda.map g := by
      rw [Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, Stacks.CategoryTheory.Limits.pullback.congrHom_hom_fst]
    have hfst_r : (Limits.pullback.fst (hterm.from (yoneda.obj W₁)) za).app V
        ((Limits.pullback.map
          (yoneda.map g ≫ hterm.from (yoneda.obj W₁)) za
          (hterm.from (yoneda.obj W₁)) za
          (yoneda.map g) (𝟙 Za) (𝟙 Q) (Category.comp_id _)
          ((Category.comp_id za).trans (Category.id_comp za).symm)).app V
          ((Limits.pullback.congrHom
            (hterm.hom_ext (hterm.from (yoneda.obj W₂)) (yoneda.map g ≫ hterm.from (yoneda.obj W₁)))
            (rfl : za = za)).hom.app V p)) =
        ((Limits.pullback.fst (hterm.from (yoneda.obj W₂)) za).app V p) ≫ g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfst_nat V) p
    exact ((yoneda.map_comp _ _).symm.trans
      (congrArg yoneda.map (CategoryTheory.Functor.map_comp (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀) _ _).symm)).trans
      (congrArg (fun k => yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map k)) hfst_r.symm)

/-- Pointwise identification of sections of the restriction of `presheafHom x y` to `B/T₀`
with marked curve family isomorphisms `C₁.pullback f ≅ C₂.pullback f`, together with its
restriction compatibility along morphisms in `BigFppfOver B T₀ hT₀`. -/
private theorem markedIsom_secToIso_nat
    (T₀ : Scheme.{u}) (n : ℕ) (x y : (markedCurveStack n).obj ⟨op T₀⟩)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B.Contains T₀) :
    let P_all : Over (yoneda.obj T₀) :=
      (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj ((markedCurveStack n).presheafHom x y)
    let G := (StacksBridge.spaceRestriction B T₀ hT₀ P_all.left P_all.hom).toFunctor
    let C₁ : MarkedCurveFamily T₀ n :=
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of
    let C₂ : MarkedCurveFamily T₀ n :=
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of
    let p₁ : C₁.space.left.obj ⟶ yoneda.obj T₀ := C₁.space.hom.hom
    let p₂ : C₂.space.left.obj ⟶ yoneda.obj T₀ := C₂.space.hom.hom
    ∃ (secToIso : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀,
        G.obj (op W) ≃ (C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom))),
      ∀ {W₁ W₂ : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀} (g : W₂ ⟶ W₁) (s : G.obj (op W₁)),
        (secToIso W₂ (G.map g.op s)).hom.1.left.hom ≫
            Limits.pullback.fst p₂ (yoneda.map (B.inclusion.map W₂.hom)) =
          Limits.pullback.lift (Limits.pullback.fst p₁ (yoneda.map (B.inclusion.map W₂.hom)))
            (Limits.pullback.snd p₁ (yoneda.map (B.inclusion.map W₂.hom)) ≫
              yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g))
            ((Limits.pullback.condition (f := p₁) (g := yoneda.map (B.inclusion.map W₂.hom))).trans
              (by
                change _ = (Limits.pullback.snd p₁ (yoneda.map (B.inclusion.map W₂.hom)) ≫
                  yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g)) ≫
                  yoneda.map (B.inclusion.map W₁.hom)
                rw [Category.assoc, ← yoneda.map_comp]
                exact congrArg (Limits.pullback.snd p₁ _ ≫ yoneda.map ·)
                  (congrArg B.inclusion.map (Over.w g)).symm)) ≫
            (secToIso W₁ s).hom.1.left.hom ≫
              Limits.pullback.fst p₂ (yoneda.map (B.inclusion.map W₁.hom)) ∧
        (secToIso W₂ (G.map g.op s)).inv.1.left.hom ≫
            Limits.pullback.fst p₁ (yoneda.map (B.inclusion.map W₂.hom)) =
          Limits.pullback.lift (Limits.pullback.fst p₂ (yoneda.map (B.inclusion.map W₂.hom)))
            (Limits.pullback.snd p₂ (yoneda.map (B.inclusion.map W₂.hom)) ≫
              yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g))
            ((Limits.pullback.condition (f := p₂) (g := yoneda.map (B.inclusion.map W₂.hom))).trans
              (by
                change _ = (Limits.pullback.snd p₂ (yoneda.map (B.inclusion.map W₂.hom)) ≫
                  yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g)) ≫
                  yoneda.map (B.inclusion.map W₁.hom)
                rw [Category.assoc, ← yoneda.map_comp]
                exact congrArg (Limits.pullback.snd p₂ _ ≫ yoneda.map ·)
                  (congrArg B.inclusion.map (Over.w g)).symm)) ≫
            (secToIso W₁ s).inv.1.left.hom ≫
              Limits.pullback.fst p₁ (yoneda.map (B.inclusion.map W₁.hom)) := by
  intro P_all G C₁ C₂ p₁ p₂
  obtain ⟨e12, he12_nat⟩ :=
    spaceRestriction_overYoneda_equiv T₀ ((markedCurveStack n).presheafHom x y) B hT₀
  let e3 : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀),
      ((markedCurveStack n).presheafHom x y).obj (op (Over.mk (B.inclusion.map W.hom))) ≃
        (C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)) :=
    fun W =>
      let f := B.inclusion.map W.hom
      { toFun := fun α =>
          ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩)).map α).hom.iso
        invFun := fun β =>
          (ShrinkHoms.functor ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩)).map
            (ObjectProperty.homMk ⟨β⟩)
        left_inv := fun α => by
          apply (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩)).map_injective
          exact shrinkHoms_inverse_map_functor_map
            (C := ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩))
            ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩)).map α)
        right_inv := fun β => by
          dsimp only
          have h := shrinkHoms_inverse_map_functor_map
            (C := ((markedCurveFamilies.{u} n).obj ⟨op (Over.mk f).left⟩))
            (ObjectProperty.homMk (X := ((markedCurveFamilies.{u} n).map f.op.toLoc).toFunctor.obj
                ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x))
              (Y := ((markedCurveFamilies.{u} n).map f.op.toLoc).toFunctor.obj
                ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y)) ⟨β⟩)
          exact congrArg (fun k => k.hom.iso) h }
  let secToIso : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀),
      G.obj (op W) ≃ (C₁.pullback (B.inclusion.map W.hom) ≅ C₂.pullback (B.inclusion.map W.hom)) :=
    fun W => (e12 W).trans (e3 W)
  refine ⟨secToIso, fun {W₁ W₂} g s => ?_⟩
  have hw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g ≫ B.inclusion.map W₁.hom =
      B.inclusion.map W₂.hom := congrArg B.inclusion.map (Over.w g)
  let g_over : Over.mk (B.inclusion.map W₂.hom) ⟶ Over.mk (B.inclusion.map W₁.hom) :=
    Over.homMk ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g) hw
  have hsec_nat : secToIso W₂ (G.map g.op s) =
      e3 W₂ (((markedCurveStack n).presheafHom x y).map g_over.op (e12 W₁ s)) :=
    congrArg (e3 W₂) (he12_nat g s)
  rw [hsec_nat]
  exact markedIsom_pullHom_left_hom T₀ n x y (B.inclusion.map W₁.hom)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g) (B.inclusion.map W₂.hom) hw (e12 W₁ s)

/-- Functoriality of `Space.relativeIsomForward` and `Space.relativeIsomBackward` under restriction
along a morphism `g : W₂ ⟶ W₁` in `BigFppfOver B T₀ hT₀`. -/
private theorem relativeIsom_map_forward_backward
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T₀ : Scheme.{u}) (hT₀ : B.Contains T₀)
    {Z₁ Z₂ Q : (Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀)ᵒᵖ ⥤ Type u}
    (z₁ : Z₁ ⟶ Q) (z₂ : Z₂ ⟶ Q)
    (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₁)
    (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₂)
    (hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Q)
    {W₁ W₂ : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀} (g : W₂ ⟶ W₁)
    (s : (Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).obj (op W₁)) :
    Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op s) =
      Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g)
        (Stacks.AlgebraicGeometry.Space.relativeIsomForward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₁ s) ∧
    Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeIsom B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op s) =
      Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g)
        (Stacks.AlgebraicGeometry.Space.relativeIsomBackward B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₁ s) := by
  let sPair := (Limits.pullback.fst
    (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
    (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₁) s
  have h1 := NatTrans.naturality_apply
    (Limits.pullback.fst
      (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
      (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)) g.op s
  constructor
  · unfold Stacks.AlgebraicGeometry.Space.relativeIsomForward Stacks.AlgebraicGeometry.Space.relativeHomPairFst Stacks.AlgebraicGeometry.Space.relativeIsomPair
    have h2 := NatTrans.naturality_apply
      (Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) g.op sPair
    change Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Limits.pullback.fst
            (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
            (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₂)
            ((Limits.pullback
              (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).map g.op s))) = _
    rw [h1]
    change Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjFst B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op sPair)) = _
    rw [h2]
    exact Stacks.AlgebraicGeometry.Space.relativeHomSections_map B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ g _
  · unfold Stacks.AlgebraicGeometry.Space.relativeIsomBackward Stacks.AlgebraicGeometry.Space.relativeHomPairSnd Stacks.AlgebraicGeometry.Space.relativeIsomPair
    have h2 := NatTrans.naturality_apply
      (Stacks.AlgebraicGeometry.Space.relativeHomPairProjSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ) g.op sPair
    change Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Limits.pullback.fst
            (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
            (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).app (op W₂)
            ((Limits.pullback
              (Stacks.AlgebraicGeometry.Space.relativeHomCompPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)
              (Stacks.AlgebraicGeometry.Space.relativeHomIdentityPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ)).map g.op s))) = _
    rw [h1]
    change Stacks.AlgebraicGeometry.Space.relativeHomSections B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ W₂
        ((Stacks.AlgebraicGeometry.Space.relativeHomPairProjSnd B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).app (op W₂)
          ((Stacks.AlgebraicGeometry.Space.relativeHomPair B T₀ hT₀ Z₁ Z₂ Q z₁ z₂ hZ₁ hZ₂ hQ).map g.op sPair)) = _
    rw [h2]
    exact Stacks.AlgebraicGeometry.Space.relativeHomSections_map B T₀ hT₀ Z₂ Z₁ Q z₂ z₁ hZ₂ hZ₁ hQ g _

/-- The marked isomorphism space on a bounded site is separated and locally of
finite presentation. Quasi-compactness follows from that of unmarked isomorphisms. -/
theorem markedIsom_spaceRestriction_algebraic_separated_lfp_and_qc
    (T₀ : Scheme.{u}) (n : ℕ) (x y : (markedCurveStack n).obj ⟨op T₀⟩)
    (π₁ : EtalePresentation
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of.space.left.obj)
    (π₂ : EtalePresentation
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of.space.left.obj)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B.Contains T₀)
    (hπ₁ : B.Contains π₁.U) (hπ₂ : B.Contains π₂.U) :
    let P_all : Over (yoneda.obj T₀) :=
      (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj ((markedCurveStack n).presheafHom x y)
    let G := (StacksBridge.spaceRestriction B T₀ hT₀ P_all.left P_all.hom).toFunctor
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ G ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ G) ∧
      Stacks.AlgebraicGeometry.Space.IsSeparated B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ G) ∧
      ((∀ (C₁ C₂ : MarkedCurveFamily T₀ n)
        (π₁ : EtalePresentation C₁.space.left.obj) (π₂ : EtalePresentation C₂.space.left.obj)
        (_ : B.Contains π₁.U) (_ : B.Contains π₂.U),
        let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj C₁.space.hom.hom).toFunctor
        let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj C₂.space.hom.hom).toFunctor
        ∀ (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₁)
          (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z₂),
          Stacks.AlgebraicGeometry.Space.IsQuasiCompact B T₀ hT₀
            (Stacks.AlgebraicGeometry.Space.relativeIsomProjection B T₀ hT₀ Z₁ Z₂ _
              (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂) hZ₁ hZ₂
              (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ (Over.mk (𝟙 (B.obj hT₀)))))) →
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ G)) := by
  intro P_all G
  let C₁ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of
  let C₂ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of
  let p₁ : C₁.space.left.obj ⟶ yoneda.obj T₀ := C₁.space.hom.hom
  let p₂ : C₂.space.left.obj ⟶ yoneda.obj T₀ := C₂.space.hom.hom
  let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
  let Q := yoneda.obj termObj
  have hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Q :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj
  let hterm : Limits.IsTerminal Q :=
    (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
  let Z₁ := (StacksBridge.spaceRestriction B T₀ hT₀ C₁.space.left.obj p₁).toFunctor
  let Z₂ := (StacksBridge.spaceRestriction B T₀ hT₀ C₂.space.left.obj p₂).toFunctor
  let z₁ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₁
  let z₂ := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z₂
  obtain ⟨hZ₁, hz₁_fp, hz₁_flat, hz₁_proper⟩ :=
    markedCurveFamily_spaceRestriction_props C₁ π₁ B hT₀ hπ₁
  obtain ⟨hZ₂, hz₂_fp, hz₂_flat, hz₂_proper⟩ :=
    markedCurveFamily_spaceRestriction_props C₂ π₂ B hT₀ hπ₂
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : Fin n → (Q ⟶ Z₁), ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₁ i).app (op W) q).1 =
        (C₁.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom) := by
    refine ⟨fun i =>
      let s₁ : yoneda.obj T₀ ⟶ C₁.space.left.obj := (C₁.marking i).hom
      { app := fun W => ↾fun _ =>
          ⟨s₁.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W.unop))
              (B.inclusion.map W.unop.hom), by
            rw [StacksBridge.mem_spaceRestriction_iff]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (congrArg InducedCategory.Hom.hom (C₁.marking_comp_hom i))
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W.unop)))
              (B.inclusion.map W.unop.hom)⟩
        naturality := fun {W₁ W₂} g => by
          ext q
          apply Subtype.ext
          have hnat := NatTrans.naturality_apply s₁ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop).op
            (B.inclusion.map W₁.unop.hom)
          have hw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop ≫ B.inclusion.map W₁.unop.hom =
              B.inclusion.map W₂.unop.hom := congrArg B.inclusion.map (Over.w g.unop)
          change s₁.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W₂.unop))
              (B.inclusion.map W₂.unop.hom) =
            C₁.space.left.obj.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop).op
              (s₁.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W₁.unop))
                (B.inclusion.map W₁.unop.hom))
          rw [← hw]
          exact hnat }, fun _ _ _ => rfl⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂ : Fin n → (Q ⟶ Z₂), ∀ (i : Fin n) (W : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀) (q),
      ((σ₂ i).app (op W) q).1 =
        (C₂.marking i).hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W)) (B.inclusion.map W.hom) := by
    refine ⟨fun i =>
      let s₂ : yoneda.obj T₀ ⟶ C₂.space.left.obj := (C₂.marking i).hom
      { app := fun W => ↾fun _ =>
          ⟨s₂.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W.unop))
              (B.inclusion.map W.unop.hom), by
            rw [StacksBridge.mem_spaceRestriction_iff]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (congrArg InducedCategory.Hom.hom (C₂.marking_comp_hom i))
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W.unop)))
              (B.inclusion.map W.unop.hom)⟩
        naturality := fun {W₁ W₂} g => by
          ext q
          apply Subtype.ext
          have hnat := NatTrans.naturality_apply s₂ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop).op
            (B.inclusion.map W₁.unop.hom)
          have hw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop ≫ B.inclusion.map W₁.unop.hom =
              B.inclusion.map W₂.unop.hom := congrArg B.inclusion.map (Over.w g.unop)
          change s₂.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W₂.unop))
              (B.inclusion.map W₂.unop.hom) =
            C₂.space.left.obj.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map g.unop).op
              (s₂.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).obj W₁.unop))
                (B.inclusion.map W₁.unop.hom))
          rw [← hw]
          exact hnat }, fun _ _ _ => rfl⟩
  obtain ⟨ev₁, ev₂, M, hev, hM_mem, hM_alg, hM_lfp, hM_sep, hM_qc⟩ :=
    markedRelativeIsom_algebraic_and_lfp B T₀ hT₀ hZ₁ hZ₂ hz₁_fp hz₁_flat hz₁_proper
      hz₂_fp hz₂_flat hz₂_proper σ₁ σ₂
  obtain ⟨secToIso, hsec_nat⟩ := markedIsom_secToIso_nat T₀ n x y B hT₀
  obtain ⟨mkIsomPt, mkIsomPt_fwd, mkIsomPt_bwd, isomPt_ext⟩ :=
    markedPullback_exists_mkIsomPt B T₀ hT₀ C₁ C₂ hZ₁ hZ₂ σ₁ σ₂
      hσ₁ hσ₂ ev₁ ev₂ M hev hM_mem
  obtain ⟨Ψ, hΨ_iso⟩ : ∃ Ψ : G ⟶ M.toFunctor, IsIso Ψ := by
    let Ψ : G ⟶ M.toFunctor :=
      { app := fun W => ↾fun s => mkIsomPt W.unop (secToIso W.unop s)
        naturality := fun {W₁ W₂} g => by
          ext s
          apply Subtype.ext
          apply isomPt_ext W₂.unop
          · refine (mkIsomPt_fwd W₂.unop (secToIso W₂.unop (G.map g s))).trans
              ((markedPullbackToRelMor_restrict B T₀ hT₀ g.unop
                  (secToIso W₁.unop s).hom.1.left.hom (secToIso W₂.unop (G.map g s)).hom.1.left.hom
                  (congrArg InducedCategory.Hom.hom (Over.w (secToIso W₁.unop s).hom.1))
                  (congrArg InducedCategory.Hom.hom (Over.w (secToIso W₂.unop (G.map g s)).hom.1))
                  (hsec_nat g.unop s).1).trans
                ((congrArg (Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g.unop))
                    (mkIsomPt_fwd W₁.unop (secToIso W₁.unop s)).symm).trans
                  (relativeIsom_map_forward_backward B T₀ hT₀ z₁ z₂ hZ₁ hZ₂ hQ g.unop
                    (mkIsomPt W₁.unop (secToIso W₁.unop s)).1).1.symm))
          · refine (mkIsomPt_bwd W₂.unop (secToIso W₂.unop (G.map g s))).trans
              ((markedPullbackToRelMor_restrict B T₀ hT₀ g.unop
                  (secToIso W₁.unop s).inv.1.left.hom (secToIso W₂.unop (G.map g s)).inv.1.left.hom
                  (congrArg InducedCategory.Hom.hom (Over.w (secToIso W₁.unop s).inv.1))
                  (congrArg InducedCategory.Hom.hom (Over.w (secToIso W₂.unop (G.map g s)).inv.1))
                  (hsec_nat g.unop s).2).trans
                ((congrArg (Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict (yoneda.map g.unop))
                    (mkIsomPt_bwd W₁.unop (secToIso W₁.unop s)).symm).trans
                  (relativeIsom_map_forward_backward B T₀ hT₀ z₁ z₂ hZ₁ hZ₂ hQ g.unop
                    (mkIsomPt W₁.unop (secToIso W₁.unop s)).1).2.symm)) }
    refine ⟨Ψ, ?_⟩
    apply (NatTrans.isIso_iff_isIso_app Ψ).2
    intro W'
    rw [CategoryTheory.isIso_iff_bijective]
    have hbij := markedPullback_mkIsomPt_bijective B T₀ hT₀ C₁ C₂ π₁ π₂ hπ₁ hπ₂ hZ₁ hZ₂
      σ₁ σ₂ hσ₁ hσ₂ ev₁ ev₂ M hev hM_mem W'.unop
      (mkIsomPt W'.unop) (mkIsomPt_fwd W'.unop) (mkIsomPt_bwd W'.unop) (isomPt_ext W'.unop)
    exact hbij.comp (secToIso W'.unop).bijective
  let e : G ≅ M.toFunctor := asIso Ψ
  have : IsIso e.inv := Iso.isIso_inv e
  exact ⟨hM_alg.of_iso e.symm,
    Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B T₀ hT₀ _ _ e.inv (𝟙 Q)
      (hterm.hom_ext _ _) hM_lfp,
    Stacks.AlgebraicGeometry.Space.isSeparated_of_arrowIso B T₀ hT₀ _ _ e.inv (𝟙 Q)
      (hterm.hom_ext _ _) hM_sep,
    fun hqc => Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_arrowIso B T₀ hT₀ _ _ e.inv (𝟙 Q)
      (hterm.hom_ext _ _) (hM_qc (hqc C₁ C₂ π₁ π₂ hπ₁ hπ₂ hZ₁ hZ₂))⟩

/-- On any big fppf site `B` containing `T₀` and étale presentations of both families `x, y`,
the restriction of the total presheaf of `(markedCurveStack n).presheafHom x y` to `B` is a
StacksFrontier algebraic space locally of finite presentation over `T₀`. -/
private theorem markedIsom_spaceRestriction_algebraic_and_lfp
    (T₀ : Scheme.{u}) (n : ℕ) (x y : (markedCurveStack n).obj ⟨op T₀⟩)
    (π₁ : EtalePresentation
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of.space.left.obj)
    (π₂ : EtalePresentation
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of.space.left.obj)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B.Contains T₀)
    (hπ₁ : B.Contains π₁.U) (hπ₂ : B.Contains π₂.U) :
    let P_all : Over (yoneda.obj T₀) :=
      (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj ((markedCurveStack n).presheafHom x y)
    let G := (StacksBridge.spaceRestriction B T₀ hT₀ P_all.left P_all.hom).toFunctor
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ G ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀ (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ G) := by
  have h := markedIsom_spaceRestriction_algebraic_separated_lfp_and_qc T₀ n x y π₁ π₂ B hT₀ hπ₁ hπ₂
  exact ⟨h.1, h.2.1⟩

/-- Marking-preserving isomorphisms of prestable curves are locally finitely presented. -/
@[blueprint "prestable_marked_isom_lfp"]
theorem prestableMarkedIsomLfp (S : Scheme.{u}) (n : ℕ) :
      (∀ (T : Over S) (x y : (markedCurveStack n).obj ⟨op T.left⟩),
        ∃ (X : SchemePresheaf.{u}) (p : X ⟶ yoneda.obj T.left),
          IsAlgebraicSpace X ∧ HoldsViaSome @LocallyOfFinitePresentation p ∧
          Nonempty
            ((((Over.forget T.left).toCostructuredArrow yoneda (yoneda.obj T.left)
                (fun V => yoneda.map V.hom) (fun g => by
                  rw [← yoneda.map_comp]
                  exact congrArg (fun f => yoneda.map f) (Over.w g))).op ⋙
              (overEquivPresheafCostructuredArrow (yoneda.obj T.left)).functor.obj (Over.mk p)) ≅
              (markedCurveStack n).presheafHom x y)) := by
  intro T x y
  let T₀ : Scheme.{u} := T.left
  let P_all : Over (yoneda.obj T₀) :=
    (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj ((markedCurveStack n).presheafHom x y)
  have : (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology :=
    Pseudofunctor.IsStack.toIsPrestack (self := markedCurveStack_isStack.{u} n)
  have hP_over_sheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over T₀)
      ((markedCurveStack n).presheafHom x y) :=
    Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology x y
  have hP_sheaf : Presheaf.IsSheaf Scheme.fppfTopology P_all.left := by
    rw [← Over.isSheaf_fppfTopology_overYonedaEquivPresheafOver_iff]
    exact (Presheaf.isSheaf_of_iso_iff
      ((TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app _).symm).1 hP_over_sheaf
  let C₁ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of
  let C₂ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of
  obtain ⟨U₁, a₁, ha₁⟩ := C₁.space.left.property.exists_etaleAtlas
  obtain ⟨U₂, a₂, ha₂⟩ := C₂.space.left.property.exists_etaleAtlas
  let π₁ : EtalePresentation C₁.space.left.obj := ⟨U₁, a₁, ha₁⟩
  let π₂ : EtalePresentation C₂.space.left.obj := ⟨U₂, a₂, ha₂⟩
  obtain ⟨B₀, hB₀⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({T₀, π₁.U, π₂.U} : Set Scheme.{u})
  have hT₀ : B₀.Contains T₀ := hB₀ T₀ (by simp)
  have hπ₁ : B₀.Contains π₁.U := hB₀ π₁.U (by simp)
  have hπ₂ : B₀.Contains π₂.U := hB₀ π₂.U (by simp)
  obtain ⟨hG₀_alg, hG₀_lfp⟩ :=
    markedIsom_spaceRestriction_algebraic_and_lfp T₀ n x y π₁ π₂ B₀ hT₀ hπ₁ hπ₂
  obtain ⟨X, hX, p, π, hπ, ⟨e₀⟩⟩ := StacksBridge.exists_spaceRestriction_iso B₀ T₀ hT₀
    (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor hG₀_alg
  have hGX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ T₀ hT₀
      (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B₀ T₀ hT₀ X hX p π hπ
  have hGX_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B₀ T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀ (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) := by
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀ := Over.mk (𝟙 (B₀.obj hT₀))
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B₀.obj hT₀)).isTerminalObj yoneda _
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B₀ T₀ hT₀ _ _
      e₀.inv (𝟙 (yoneda.obj termObj)) (hterm.hom_ext _ _) hG₀_lfp
  have hlfpπ : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B₀ T₀ hT₀ X p π hπ hGX_alg).1 hGX_lfp
  obtain ⟨Φ, ⟨hΦq, hΦagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B₀ T₀ hT₀ hX.isSheaf hP_sheaf p P_all.hom π hπ e₀.hom
  have hB₀_bij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) := by
    intro W
    have heq : (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) =
        (e₀.app (op W)).toEquiv := by
      funext s
      apply Subtype.ext
      exact (hΦagree (op W) s).symm
    rw [heq]
    exact (e₀.app (op W)).toEquiv.bijective
  have : IsIso Φ := isIso_of_spaceRestriction_lfp T₀ X P_all.left p P_all.hom
    hX hP_sheaf π hlfpπ B₀ hT₀ hπ Φ hΦq hB₀_bij (fun B hT hcont =>
      markedIsom_spaceRestriction_algebraic_and_lfp T₀ n x y π₁ π₂ B hT
        (hcont.1 π₁.U hπ₁) (hcont.1 π₂.U hπ₂))
  let e_over : Over.mk p ≅ P_all := Over.isoMk (asIso Φ) hΦq
  let e_nat : (TauCeti.overYonedaEquivPresheafOver T₀).functor.obj (Over.mk p) ≅
      (markedCurveStack n).presheafHom x y :=
    (TauCeti.overYonedaEquivPresheafOver T₀).functor.mapIso e_over ≪≫
      (TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app ((markedCurveStack n).presheafHom x y)
  refine ⟨X, p, hX, ⟨π, hlfpπ⟩, ⟨?_⟩⟩
  exact NatIso.ofComponents (fun V => Iso.refl _) (fun f => by ext u; rfl) ≪≫ e_nat

end HodgeAtoms.Stack
