module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification
public import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
public import Hironaka.Manifold.IdealSheaf.Basic
public import Hironaka.Manifold.Sheaf.LocalRing
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Hironaka.Manifold.Snc.VanishingSpaceBridge
import Mathlib.AlgebraicGeometry.Scheme

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The support of the analytified coherent ideal on `P(ℂ)` is exactly the set of complex points
whose underlying scheme point lies in the support of `J`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.support"]
theorem closed_subscheme_quotient_descent_support (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    let Jan : Manifold.IdealSheaf (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    ∀ z : ComplexPoint Y,
      z ∈ Jan.support ↔ Point.underlying z ∈ J.support := by
  intro S₀ Y _Jan z
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
  let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
    pointwiseEvaluationSheafMorphism Y N ≫
      (TopCat.Sheaf.pushforward CommRingCat a).map
        (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom
  let ρ : Y.left.presheaf.stalk (a z) ⟶ O.presheaf.stalk z :=
    (TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z
  have hρ (V : Y.left.Opens) (h : a z ∈ V) (s : Γ(Y.left, V)) :
      ρ.hom ((Y.left.presheaf.germ V (a z) h).hom s) =
        O.presheaf.germ ((Opens.map a).obj V) z h (φ.hom.app (op V) s) := by
    have he : Y.left.presheaf.germ V (a z) h ≫ ρ =
        φ.hom.app (op V) ≫ O.presheaf.germ ((Opens.map a).obj V) z h := by
      refine (TopCat.Presheaf.stalkFunctor_map_germ_assoc V (a z) h φ.hom
        (O.presheaf.stalkPushforward CommRingCat a z)).trans ?_
      exact congrArg (φ.hom.app (op V) ≫ ·)
        (TopCat.Presheaf.stalkPushforward_germ CommRingCat a O.presheaf V z h)
    exact ConcreteCategory.congr_hom he s
  -- The stalk of `Jan` at `z` is the extension of the stalk ideal of `J` along `ρ`.
  have hH1 : (HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ).stalkIdeal z = ((Scheme.IdealSheafData.stalkIdeal J) (a z)).map ρ.hom := by
    have hJan := idealAnalytification_stalkIdeal N J hJ z
    rw [hJan]
    let U₀ : Y.left.affineOpens :=
      ⟨_, isAffineOpen_opensRange (Y.left.affineCover.f (Y.left.affineCover.idx (a z)))⟩
    have hx₀ : a z ∈ U₀.1 := Y.left.affineCover.covers (a z)
    have hz₀ : z ∈ (Opens.map a).obj U₀.1 := hx₀
    refine le_antisymm ?_ ?_
    · apply Ideal.span_le.mpr
      rintro _ ⟨p, rfl⟩
      show O.presheaf.germ ((Opens.map a).obj p.1.1.1) z p.2
          (φ.hom.app (op p.1.1.1) p.1.2.1) ∈ ((Scheme.IdealSheafData.stalkIdeal J) (a z)).map ρ.hom
      rw [← hρ p.1.1.1 p.2 p.1.2.1]
      apply Ideal.mem_map_of_mem
      rw [J.stalkIdeal_eq_map p.1.1 (a z) p.2]
      exact Ideal.mem_map_of_mem _ p.1.2.2
    · rw [J.stalkIdeal_eq_map U₀ (a z) hx₀, Ideal.map_map]
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap]
      simp only [RingHom.comp_apply]
      have hmem : ρ.hom ((Y.left.presheaf.germ U₀.1 (a z) hx₀).hom s) ∈
          Ideal.span (Set.range fun p : {p : Σ U : Y.left.affineOpens,
              {s : Γ(Y.left, U.1) // s ∈ J.ideal U} //
              z ∈ (Opens.map a).obj (show Y.left.Opens from p.1.1)} =>
            O.presheaf.germ ((Opens.map a).obj p.1.1.1) z p.2
              (φ.hom.app (op p.1.1.1) p.1.2.1)) := by
        rw [hρ U₀.1 hx₀ s]
        exact Ideal.subset_span ⟨⟨⟨U₀, ⟨s, hs⟩⟩, hz₀⟩, rfl⟩
      exact hmem
  -- `ρ` maps the maximal ideal of `𝒪_{P,x}` into that of `𝒪_{P^an,z}`:
  -- a germ in the maximal ideal evaluates to `0` at `z`.
  have hH3 : ∀ t ∈ IsLocalRing.maximalIdeal (Y.left.presheaf.stalk (a z)),
      ρ.hom t ∈ IsLocalRing.maximalIdeal (O.presheaf.stalk z) := by
    intro t ht
    obtain ⟨V, hV, s, rfl⟩ := Y.left.presheaf.exists_germ_eq t
    rw [hρ V hV s]
    have hgerm : O.presheaf.germ ((Opens.map a).obj V) z hV (φ.hom.app (op V) s) ∈
        IsLocalRing.maximalIdeal (O.presheaf.stalk z) ↔
        Manifold.extendSection ℂ (Fin N → ℂ) (φ.hom.app (op V) s) z = 0 :=
      Manifold.germ_mem_maximalIdeal_iff_extendSection (show z ∈ (Opens.map a).obj V from hV)
        (φ.hom.app (op V) s)
    rw [hgerm]
    refine (Manifold.extendSection_of_mem ℂ (Fin N → ℂ) (φ.hom.app (op V) s)
      (show z ∈ (Opens.map a).obj V from hV)).trans ?_
    show ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app
        (op ((Opens.map a).obj V))
        ((pointwiseEvaluationSheafMorphism Y N).hom.app (op V) s)) ⟨z, hV⟩ = 0
    refine (holomorphicStructureSheafHironakaIso_hom_app_apply (ComplexPoint Y)
      (op ((Opens.map a).obj V))
      ((pointwiseEvaluationSheafMorphism Y N).hom.app (op V) s) ⟨z, hV⟩).trans ?_
    refine (pointwiseEvaluationSheafMorphism_apply Y N V s z hV).trans ?_
    have hev : Point.evaluate V s z =
        z.stalkHom.hom ((Y.left.presheaf.germ V (a z) hV).hom s) :=
      (Point.evaluationHom_apply V ⟨z, hV⟩ s).symm
    rw [hev]
    have hnu : ¬ IsUnit ((Y.left.presheaf.germ V (a z) hV).hom s) := by
      have := (IsLocalRing.mem_maximalIdeal _).mp ht
      exact this
    have hnu' : ¬ IsUnit (z.stalkHom.hom ((Y.left.presheaf.germ V (a z) hV).hom s)) := by
      intro hu
      exact hnu ((isUnit_map_iff z.stalkHom.hom _).mp hu)
    by_contra hc
    exact hnu' (isUnit_iff_ne_zero.mpr hc)
  -- A point of `J.support` has proper stalk ideal.
  have hH2 : ∀ {x : Y.left} (hx : x ∈ J.support), (Scheme.IdealSheafData.stalkIdeal J) x ≠ ⊤ := by
    intro x hxsupp htop
    let U : Y.left.affineOpens :=
      ⟨_, isAffineOpen_opensRange (Y.left.affineCover.f (Y.left.affineCover.idx x))⟩
    have hxU : x ∈ U.1 := Y.left.affineCover.covers x
    have hzero := (J.mem_support_iff_of_mem hxU).mp hxsupp
    have hle : (J.ideal U).map (Y.left.presheaf.germ U.1 x hxU).hom ≤
        IsLocalRing.maximalIdeal (Y.left.presheaf.stalk x) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      show (Y.left.presheaf.germ U.1 x hxU).hom s ∈
        IsLocalRing.maximalIdeal (Y.left.presheaf.stalk x)
      rw [IsLocalRing.mem_maximalIdeal]
      show ¬ IsUnit ((Y.left.presheaf.germ U.1 x hxU).hom s)
      intro hu
      have hnot := (AlgebraicGeometry.Scheme.mem_zeroLocus_iff
        (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) (↑(J.ideal U)) x).mp
        hzero s hs
      exact hnot ((AlgebraicGeometry.Scheme.mem_basicOpen Y.left s x hxU).mpr hu)
    rw [J.stalkIdeal_eq_map U x hxU] at htop
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  have key : z ∈ (HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ).support ↔ Point.underlying z ∈ J.support := by
    rw [Manifold.IdealSheaf.mem_support, hH1]
    constructor
    · intro hne
      by_contra hxnot
      have htop : (Scheme.IdealSheafData.stalkIdeal J) (a z) = ⊤ :=
        (Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support J) hxnot
      exact hne (by rw [htop, Ideal.map_top])
    · intro hxsupp
      have hJne : (Scheme.IdealSheafData.stalkIdeal J) (a z) ≠ ⊤ := hH2 hxsupp
      have hle : (Scheme.IdealSheafData.stalkIdeal J) (a z) ≤
          IsLocalRing.maximalIdeal (Y.left.presheaf.stalk (a z)) := by
        intro t ht
        show ¬ IsUnit t
        intro hu
        exact hJne (Ideal.eq_top_of_isUnit_mem _ ht hu)
      have hmaple : ((Scheme.IdealSheafData.stalkIdeal J) (a z)).map ρ.hom ≤
          IsLocalRing.maximalIdeal (O.presheaf.stalk z) :=
        Ideal.map_le_iff_le_comap.mpr (fun t ht => hH3 t (hle ht))
      intro hmap
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (hmap ▸ hmaple))
  exact key

end HodgeAtoms

end
