module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Curves.PencilDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.OverField
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Every fibre of a morphism embedded as a closed subscheme of relative projective `n`-space
has topological Krull dimension at most `n`. -/
theorem topologicalKrullDim_fibre_le {V Wv : Scheme.{u}} (wv : Wv ⟶ V) {n : ℕ}
    (i : Wv ⟶ projectiveSpaceOver n V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) (K : Type u) [Field K]
    (σ : Spec (.of K) ⟶ V) :
    topologicalKrullDim (pullback wv σ : Scheme.{u}) ≤ (n : WithBot ℕ∞) := by
  let g : pullback wv σ ⟶ projectiveSpaceOver n (Spec (.of K)) :=
    (pullbackSymmetry wv σ).hom ≫ graphEmbedding wv i hi σ
  have : IsClosedImmersion (graphEmbedding wv i hi σ) :=
    isClosedImmersion_graphEmbedding wv i hi σ
  have : IsClosedImmersion g := inferInstance
  exact g.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
    (topologicalKrullDim_projectiveSpaceOverRing K n).le

/-- Pulling back an identification `(M₁ ⊗ M₂)^{⊗d} ≅ i^* 𝒪(1)` along a base-change square
into relative projective space preserves the identification on the pullback. -/
theorem nonempty_tensorPow_iso_twistingSheaf_of_comp {V Wv : Scheme.{u}} {n : ℕ}
    (i : Wv ⟶ projectiveSpaceOver n V) (M₁ M₂ : InvertibleSheaf Wv) (d : ℕ)
    (e : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct M₁ M₂) d).obj ≅
      (Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V))
    {V' X : Scheme.{u}} (σ : V' ⟶ V) (ι : X ⟶ projectiveSpaceOver n V') (p : X ⟶ Wv)
    (h : ι ≫ projectiveSpaceOverMap n σ = p ≫ i) :
    Nonempty ((TauCeti.tensorPow (InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback p).obj M₁) ((InvertibleSheaf.pullback p).obj M₂)) d).obj ≅
      (Scheme.Modules.pullback ι).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V')) := by
  have hint : ι ≫ projectiveSpaceOver.toIntegralAtUniverse n V' =
      p ≫ i ≫ projectiveSpaceOver.toIntegralAtUniverse n V := by
    rw [← projectiveSpaceOverMap_snd n σ, ← Category.assoc, h, Category.assoc]
  let e₁ : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback p).obj M₁) ((InvertibleSheaf.pullback p).obj M₂)) d).obj ≅
      (Scheme.Modules.pullback p).obj
        (TauCeti.tensorPow (InvertibleSheaf.tensorProduct M₁ M₂) d).obj :=
    (ObjectProperty.ι _).mapIso
      (TauCeti.tensorPowMapIso (InvertibleSheaf.pullbackTensorProductIso p M₁ M₂).symm d ≪≫
        ((InvertibleSheaf.pullback p).mapTensorPowIso
          (InvertibleSheaf.tensorProduct M₁ M₂) d).symm) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj p _)
  exact ⟨e₁ ≪≫
    (Scheme.Modules.pullback p).mapIso
      (e ≪≫ Stacks.LinearSeriesMorphism.pullbackProjectiveSpaceTwistingSheafIso i) ≪≫
    (Scheme.Modules.pullbackComp p (i ≫ projectiveSpaceOver.toIntegralAtUniverse n V)).app _ ≪≫
    (Scheme.Modules.pullbackCongr hint.symm).app _ ≪≫
    (Stacks.LinearSeriesMorphism.pullbackProjectiveSpaceTwistingSheafIso ι).symm⟩

/-- For a proper morphism `w : W ⟶ S` and a closed subscheme `Z ⊆ W_T`, the induced morphism
from the fibre `Z_K` to the fibre `W_K` over a field point `s : Spec K ⟶ T` is a closed
immersion. -/
theorem isClosedImmersion_fibreMap {S W T : Scheme.{u}} (w : W ⟶ S) [IsProper w] (t : T ⟶ S)
    (I : (pullback t w).IdealSheafData) (K : Type u) [Field K] (s : Spec (.of K) ⟶ T)
    (e : pullback (I.subschemeι ≫ pullback.fst t w) s ⟶ pullback w (s ≫ t))
    (h₁ : e ≫ pullback.fst _ _ = pullback.fst _ s ≫ I.subschemeι ≫ pullback.snd t w)
    (h₂ : e ≫ pullback.snd _ _ = pullback.snd _ s) : IsClosedImmersion e := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨?_, ?_⟩
  · have : IsProper (pullback.snd w (s ≫ t)) := inferInstance
    have : IsProper (I.subschemeι ≫ pullback.fst t w) := inferInstance
    have : IsProper (pullback.snd (I.subschemeι ≫ pullback.fst t w) s) := inferInstance
    have : IsProper (e ≫ pullback.snd w (s ≫ t)) := by
      rw [h₂]
      infer_instance
    exact IsProper.of_comp e (pullback.snd w (s ≫ t))
  · refine ⟨fun {Z} a b hab => ?_⟩
    have hsnd : a ≫ pullback.snd (I.subschemeι ≫ pullback.fst t w) s =
        b ≫ pullback.snd (I.subschemeι ≫ pullback.fst t w) s := by
      simpa only [Category.assoc, h₂] using congrArg (· ≫ pullback.snd w (s ≫ t)) hab
    apply pullback.hom_ext
    · apply (cancel_mono I.subschemeι).mp
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [pullback.condition, ← Category.assoc, hsnd, Category.assoc, ← pullback.condition]
      · simp only [Category.assoc]
        simpa only [Category.assoc, h₁] using congrArg (· ≫ pullback.fst w (s ≫ t)) hab
    · exact hsnd

end HodgeAtoms.BihomogeneousHilbert
