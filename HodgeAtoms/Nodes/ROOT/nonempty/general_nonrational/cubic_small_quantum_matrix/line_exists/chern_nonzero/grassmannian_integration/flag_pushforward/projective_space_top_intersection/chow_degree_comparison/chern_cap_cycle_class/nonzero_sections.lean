module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Semiample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

private theorem isProjectiveOver_proj_mvPolynomial (N : ℕ)
    [(Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Over (Spec (CommRingCat.of ℂ))]
    (h : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ↘ Spec (CommRingCat.of ℂ) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).IsProjectiveOver ℂ := by
  refine Scheme.isProjectiveOver_proj_of_subset_adjoin ℂ _ h
    (s := Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ))
    (Set.finite_range _) ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  · intro i _ p _
    rw [MvPolynomial.adjoin_range_X]
    exact trivial

/-- A scheme with a projective structure morphism to `Spec ℂ` is projective over `ℂ` in the sense
of closed immersions into `Proj` of a symmetric algebra. -/
theorem isProjectiveOver_complex (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of ℂ))]
    (hX : IsProjective (X ↘ Spec (CommRingCat.of ℂ))) : X.IsProjectiveOver ℂ := by
  obtain ⟨P⟩ := hX.nonempty_presentation
  have hP : IsClosedImmersion P.immersion := P.isClosedImmersion
  let N : ℕ := P.ambientDimension
  let e := standardProjectiveComparison N
  have hcmp : e.hom ≫ ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := by
    refine (IsPullback.isoPullback_hom_fst _).trans ?_
    rw [Proj.toSpecCoeff_def]
    rfl
  let : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Over
    (Spec (CommRingCat.of ℂ)) := ⟨Proj.toSpecCoeff _⟩
  have := isProjectiveOver_proj_mvPolynomial N rfl
  let ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) := P.immersion ≫ e.inv
  have hι : IsClosedImmersion ι :=
    inferInstanceAs (IsClosedImmersion (P.immersion ≫ e.inv))
  have : ι.IsOver (Spec (CommRingCat.of ℂ)) := by
    refine ⟨?_⟩
    change (P.immersion ≫ e.inv) ≫ Proj.toSpecCoeff _ = X ↘ Spec (CommRingCat.of ℂ)
    rw [← hcmp, Category.assoc, Iso.inv_hom_id_assoc, P.immersion_toBase]
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ ι

private theorem exists_section_ne_zero {X : Scheme.{0}} [Nonempty X] {L : InvertibleSheaf X}
    (h : L.IsGloballyGenerated) : ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp h x
  refine ⟨s, fun h0 => ?_⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs
  exact hs

/-- On a nonempty projective complex scheme every line bundle `L` has a line bundle `M` such that
both `M` and `L ⊗ M` have nonzero global sections. -/
theorem exists_twist_nonzero_sections (X : Scheme.{0}) [Nonempty X]
    [X.Over (Spec (CommRingCat.of ℂ))] (hX : IsProjective (X ↘ Spec (CommRingCat.of ℂ)))
    (L : InvertibleSheaf X) :
    ∃ M : InvertibleSheaf X, (∃ s : Γ(M.obj, ⊤), s ≠ 0) ∧
      ∃ s : Γ((L.tensorProduct M).obj, ⊤), s ≠ 0 := by
  have := isProjectiveOver_complex X hX
  obtain ⟨A, hA⟩ := Scheme.IsProjectiveOver.exists_isAmple ℂ X
  obtain ⟨n, h1, h2⟩ := ((hA.eventually_isGloballyGenerated_mul_pow 1).and
    (hA.eventually_isGloballyGenerated_mul_pow (LineBundleClass.mk L))).exists
  rw [one_mul, ← LineBundleClass.mk_tensorPow, LineBundleClass.isGloballyGenerated_mk_iff] at h1
  rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.isGloballyGenerated_mk_iff] at h2
  exact ⟨_, exists_section_ne_zero h1, exists_section_ne_zero h2⟩

end HodgeAtoms
