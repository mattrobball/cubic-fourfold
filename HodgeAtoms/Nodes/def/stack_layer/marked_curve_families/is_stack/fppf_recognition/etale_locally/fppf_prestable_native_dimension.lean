module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.atlas_property_of_fppf_prestable_models
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_chart_property
import TauCeti.AlgebraicGeometry.Curves.Node.Descent
import StacksFrontier.AlgebraicGeometry.Descent.MorphismPropertyTopology.FppfLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.RelativeDimensionDescent

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Only the fibre-dimension bound for an already identified bounded model.
There is no properness, flatness or schematic-existence conclusion. -/
@[blueprint "fppf_prestable_native_dimension"]
theorem fppf_prestable_native_dimension {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase)
    (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (X₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase hZ)
    (r : X₀ ⟶ Stacks.AlgebraicGeometry.schemeSpace T₀)
    (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj T₀ ≅ T)
    (eX : X₀.obj ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
    (hcompat : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : X₀.obj.obj (op V)),
      π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V))
          (eX.hom.app (op V) x) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (r.hom.app (op V) x) ≫ eT.hom)
    (A : Scheme.{u}) (a₀ : yoneda.obj A ⟶ X) (ha₀ : Spaces.EtaleAtlas a₀)
    (hA : B.Contains A) :
    ∀ x : Stacks.AlgebraicGeometry.Space.points B Stacks.AlgebraicGeometry.integerBase hZ X₀.obj,
      ∃ e : ℕ, e ≤ 1 ∧ Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChartAtPoint B Stacks.AlgebraicGeometry.integerBase hZ
        (@Stacks.AlgebraicGeometry.HasFiberDimensionAt.{u} (e : ℕ∞)) r.hom x := by
  have : MorphismProperty.DescendsAlong (@AtWorstNodalOfRelativeDimensionOne :
      MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @QuasiCompact) := by
    apply MorphismProperty.DescendsAlong.of_le
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
    intro X Y f h
    exact ⟨h.1.1, h.2⟩
  have : MorphismProperty.IsLocalAtTarget (@AtWorstNodalOfRelativeDimensionOne :
      MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    Stacks.Descent.isLocalAtTarget_fppfPrecoverage_of_descendsAlong _
  let rA : A ⟶ T := yoneda.preimage (a₀ ≫ π)
  have hrA : a₀ ≫ π = yoneda.map rA := (yoneda.map_preimage _).symm
  have hnod : AtWorstNodalOfRelativeDimensionOne rA :=
    atlas_property_of_fppf_prestable_models @AtWorstNodalOfRelativeDimensionOne
      (fun {S} {m} P {Y} c hc => by
        have : Etale c := hc
        exact P.prestableFamily.atWorstNodalOfRelativeDimensionOne.comp_of_etale c)
      f hcover X π F a ha a₀ ha₀ rA hrA
  have : SyntomicOfRelativeDimension 1 rA := hnod.syntomic
  have hbound : Stacks.AlgebraicGeometry.fiberDimensionLE 1 rA :=
    (Stacks.AlgebraicGeometry.fiberDimensionLE_iff_forall_topologicalKrullDim_fiber_le rA 1).mpr
      (TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le (f := rA))
  have hlocal : Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget (Stacks.AlgebraicGeometry.fiberDimensionLE.{u} 1) := by
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · intro Y Z W g hg f hf x
      have : Etale g := hg
      change Stacks.topologicalKrullDimAt ((g ≫ f).fiber ((g ≫ f) x))
        ((g ≫ f).asFiber x) ≤ 1
      rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square (g ≫ f) g (𝟙 W) f (by simp) x]
      exact hf (g x)
    · intro Y Z W f hf g hg
      have : Etale g := hg
      intro x
      rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square
        (pullback.snd f g) (pullback.fst f g) g f pullback.condition x]
      exact hf _
    · intro Y Z f
      constructor
      · intro hf x
        exact ⟨Y, Z, 𝟙 Y, 𝟙 Z, f, x, inferInstance, inferInstance,
          rfl, by simp, hf⟩
      · intro h x
        obtain ⟨Y', Z', a', b', f', y, ha', hb', hy, hcomm, hf'⟩ := h x
        have : Etale a' := ha'
        have : Etale b' := hb'
        have h := hf' y
        rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square f' a' b' f hcomm.symm y,
          hy] at h
        exact h
  let p : EtalePresentation X := ⟨A, a₀, ha₀⟩
  have hchart := identified_bounded_model_chart_property B hZ T₀ X₀ r X hX π eT eX
    hcompat p hA (Stacks.AlgebraicGeometry.fiberDimensionLE 1) hlocal hbound
  have hsurj := (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B Stacks.AlgebraicGeometry.integerBase hZ
    (Stacks.AlgebraicGeometry.fiberDimensionLE 1) hlocal X₀.property (Stacks.AlgebraicGeometry.schemeSpace T₀).property r.hom).mp hchart
  exact Stacks.AlgebraicGeometry.Space.hasRelativeDimensionLE_of_holdsOnSurjectiveEtaleChart B Stacks.AlgebraicGeometry.integerBase hZ
    X₀.property r.hom 1 hsurj

end HodgeAtoms.Stack
