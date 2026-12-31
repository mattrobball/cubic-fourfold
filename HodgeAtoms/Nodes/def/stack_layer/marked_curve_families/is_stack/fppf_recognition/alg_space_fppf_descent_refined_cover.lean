module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Precoverage
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- Refinement of an fppf covering family by a flat, locally of finite presentation, jointly
surjective family indexed by the points of the base, along which the pullbacks of `X` remain
algebraic spaces. Step of `isAlgebraicSpace_of_fppf_pullbacks` (Stacks, Tag 04SK). -/
@[blueprint "marked_curve_family_fppf_recognition.alg_space_fppf_descent_refined_cover"]
theorem exists_fppfCover_algebraicSpacePullbacks {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (_hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : X ⟶ yoneda.obj T)
    (h : ∀ i, IsAlgebraicSpace (pullback π (yoneda.map (f i)))) :
    ∃ (ι' : Type u) (V : ι' → Scheme.{u}) (φ : ∀ j, V j ⟶ T),
      (∀ j, Flat (φ j) ∧ LocallyOfFinitePresentation (φ j)) ∧
      (∀ t : T, ∃ j, t ∈ Set.range (φ j)) ∧
      ∀ j, IsAlgebraicSpace (pullback π (yoneda.map (φ j))) := by
  classical
  have hS' := hcover
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS'
  obtain ⟨R, hR, hRS⟩ := hS'
  change R ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T at hR
  obtain ⟨hSurj, hProp⟩ := hR
  have hCover (t : T) : ∃ (W : Scheme.{u}) (g : W ⟶ T),
      (Sieve.ofArrows U f) g ∧ t ∈ Set.range g ∧ Flat g ∧ LocallyOfFinitePresentation g := by
    obtain ⟨W, g, hgR, ht⟩ :=
      ((Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).mp hSurj) t
    exact ⟨W, g, hRS W g hgR, ht, (hProp hgR).1, (hProp hgR).2⟩
  choose W g hgSieve hgrange hgflat hglfp using hCover
  -- Each refining arrow factors through some `f i`.
  have hfac (t : T) : ∃ (i : ι) (ψ : W t ⟶ U i), ψ ≫ f i = g t := by
    obtain ⟨i, ψ, hψ⟩ := (Sieve.mem_ofArrows_iff (Y := U) (f := f) (g t)).1 (hgSieve t)
    exact ⟨i, ψ, hψ.symm⟩
  choose i ψ hψ using hfac
  refine ⟨↥T, W, g, fun t => ⟨hgflat t, hglfp t⟩, fun t => ⟨t, hgrange t⟩, fun t => ?_⟩
  -- The pullback along `g t = ψ t ≫ f (i t)` is the pullback of the algebraic space
  -- `X ×_T U (i t)` along `ψ t`.
  have hsq1 := IsPullback.of_hasPullback π (yoneda.map (f (i t)))
  have hsq2 := IsPullback.of_hasPullback (pullback.snd π (yoneda.map (f (i t))))
    (yoneda.map (ψ t))
  have hsq := hsq2.paste_horiz hsq1
  rw [← Functor.map_comp, hψ t] at hsq
  have hpbAlg : IsAlgebraicSpace
      (pullback (pullback.snd π (yoneda.map (f (i t)))) (yoneda.map (ψ t))) :=
    isAlgebraicSpace_pullback _ _ (h (i t)) (IsAlgebraicSpace.yoneda_obj _)
      (IsAlgebraicSpace.yoneda_obj _)
  exact IsAlgebraicSpace.of_iso hsq.isoPullback hpbAlg

end HodgeAtoms.Stack
