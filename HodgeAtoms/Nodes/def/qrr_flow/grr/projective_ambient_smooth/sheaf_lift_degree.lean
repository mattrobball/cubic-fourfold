module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.fiber_generated
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Ideal.Maps

/-! # Degrees of a lifted line bundle -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- If the restriction of a line bundle to the closed subfamily over `Spec B` is globally generated,
then the line bundle has nonnegative degree on every component of every geometric fibre. -/
theorem eulerDegree_component_nonneg_of_smallExtension
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    {X X' : Scheme.{0}} {f : X ⟶ Spec B} {f' : X' ⟶ Spec B'} {p : X ⟶ X'} [PrestableFamily f']
    (hsq : IsPullback p f f' (Spec.map φ)) (L' : InvertibleSheaf X')
    (hL : ((InvertibleSheaf.pullback p).obj L').IsGloballyGenerated)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec B')
    (v : Set ↥(pullback f' s)) (hv : v ∈ irreducibleComponents ↥(pullback f' s)) :
    let g := (pullback f' s).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd f' s⟩
    0 ≤ InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
        (pullback.fst f' s)).obj L')) := by
  -- `s` comes from a ring map `ψ : B' → K`.
  obtain ⟨ψ, hψ⟩ :=
    AlgebraicGeometry.Spec.map_surjective (R := B') (S := CommRingCat.of K) s
  -- A small extension is a square-zero surjection, so `ker φ` has square zero.
  obtain ⟨-, -, hsurj, hker2⟩ := hφ.isSquareZeroSurjection
  -- Hence `ker φ ≤ ker ψ`: elements of `ker φ` are nilpotent, and `K` is a field.
  have hkerle : RingHom.ker φ.hom ≤ RingHom.ker ψ.hom := by
    intro a ha
    have ha2 : a ^ 2 = 0 := by
      have hmem : a ^ 2 ∈ (RingHom.ker φ.hom) ^ 2 := Ideal.pow_mem_pow ha 2
      rw [hker2] at hmem
      exact Ideal.mem_bot.mp hmem
    have hψa : (ψ.hom a) ^ 2 = 0 := by
      rw [← map_pow, ha2, map_zero]
    exact RingHom.mem_ker.mpr (sq_eq_zero_iff.mp hψa)
  -- Lift `ψ` through the surjection `φ`, giving `t : Spec K ⟶ Spec B` with `s = t ≫ Spec.map φ`.
  let θ : B ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (φ.hom.liftOfSurjective hsurj ⟨ψ.hom, hkerle⟩)
  have hφθ : φ ≫ θ = ψ := by
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp]
    exact RingHom.liftOfSurjective_comp φ.hom hsurj ⟨ψ.hom, hkerle⟩
  let t : Spec (.of K) ⟶ Spec B := Spec.map θ
  have hs_eq : s = t ≫ Spec.map φ := by
    rw [← hψ]
    show Spec.map ψ = Spec.map θ ≫ Spec.map φ
    rw [← Spec.map_comp, hφθ]
  -- The pullback square `hsq` gives `q : pullback f' s ⟶ X` over `p` and `t`.
  let q : pullback f' s ⟶ X := hsq.lift (pullback.fst f' s) (pullback.snd f' s ≫ t) (by
    calc pullback.fst f' s ≫ f' = pullback.snd f' s ≫ s := pullback.condition
      _ = pullback.snd f' s ≫ (t ≫ Spec.map φ) := by rw [hs_eq]
      _ = (pullback.snd f' s ≫ t) ≫ Spec.map φ :=
        (CategoryTheory.Category.assoc _ _ _).symm)
  have hq₁ : q ≫ p = pullback.fst f' s := hsq.lift_fst _ _ _
  -- So the fibre bundle is the pullback along `q` of the globally generated bundle on `X`.
  have hGGq : ((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback p).obj L')).IsGloballyGenerated :=
    hL.pullback q
  let e : ((InvertibleSheaf.pullback q).obj ((InvertibleSheaf.pullback p).obj L')).obj ≅
      ((InvertibleSheaf.pullback (pullback.fst f' s)).obj L').obj :=
    (Scheme.Modules.pullbackComp q p).app L'.obj ≪≫
      (Scheme.Modules.pullbackCongr hq₁).app L'.obj ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst f' s) L').symm
  have hGG : ((InvertibleSheaf.pullback (pullback.fst f' s)).obj L').IsGloballyGenerated :=
    (InvertibleSheaf.isGloballyGenerated_iff_of_iso e).mp hGGq
  exact eulerDegree_component_nonneg_of_isGloballyGenerated f' s _ hGG v hv

end HodgeAtoms.Stack
