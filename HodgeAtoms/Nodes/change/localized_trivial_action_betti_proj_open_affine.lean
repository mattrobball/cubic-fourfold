module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace HodgeAtoms.Stack

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard affine open `U n R i = D₊(Xᵢ)` in Oka's `ProjectiveSpace n R` is isomorphic
to affine `n`-space `Spec R[Y₀, …, Yₙ₋₁]`. -/
def projectiveSpaceChartOpenIso (n : ℕ) (R : Type u) [CommRing R] (i : Fin (n + 1)) :
    (AlgebraicGeometry.ProjectiveSpace.U n R i).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial (Fin n) R)) :=
  IsOpenImmersion.isoOfRangeEq
    (AlgebraicGeometry.ProjectiveSpace.U n R i).ι
    (AlgebraicGeometry.ProjectiveSpace.chart (n := n) (R := R) i)
    (by
      rw [Scheme.Opens.range_ι]
      exact (congrArg SetLike.coe
        (AlgebraicGeometry.ProjectiveSpace.opensRange_chart (n := n) (R := R) i)).symm)

/-- The forward map of `projectiveSpaceChartOpenIso` intertwines the chart immersion with the
open inclusion `U i ↪ ℙⁿ`. -/
theorem projectiveSpaceChartOpenIso_hom_comp_chart (n : ℕ) (R : Type u) [CommRing R]
    (i : Fin (n + 1)) :
    (projectiveSpaceChartOpenIso n R i).hom ≫
        AlgebraicGeometry.ProjectiveSpace.chart (n := n) (R := R) i =
      (AlgebraicGeometry.ProjectiveSpace.U n R i).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The inverse map of `projectiveSpaceChartOpenIso` intertwines the open inclusion `U i ↪ ℙⁿ`
with the standard chart `𝔸ⁿ ↪ ℙⁿ`. -/
theorem projectiveSpaceChartOpenIso_inv_comp_ι (n : ℕ) (R : Type u) [CommRing R]
    (i : Fin (n + 1)) :
    (projectiveSpaceChartOpenIso n R i).inv ≫
        (AlgebraicGeometry.ProjectiveSpace.U n R i).ι =
      AlgebraicGeometry.ProjectiveSpace.chart (n := n) (R := R) i :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

/-- `projectiveSpaceChartOpenIso` is an isomorphism over `Spec R`: the forward map intertwines
the structure morphisms to `Spec R`. -/
theorem projectiveSpaceChartOpenIso_hom_comp_toSpec (n : ℕ) (R : Type u) [CommRing R]
    (i : Fin (n + 1)) :
    (projectiveSpaceChartOpenIso n R i).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) =
      (AlgebraicGeometry.ProjectiveSpace.U n R i).ι ≫
        AlgebraicGeometry.ProjectiveSpace.toSpec n R := by
  rw [← AlgebraicGeometry.ProjectiveSpace.chart_toSpec (n := n) (R := R) i, ← Category.assoc,
    projectiveSpaceChartOpenIso_hom_comp_chart]

/-- `projectiveSpaceChartOpenIso` is an isomorphism over `Spec R`: the inverse map intertwines
the structure morphisms to `Spec R`. -/
theorem projectiveSpaceChartOpenIso_inv_comp_toSpec (n : ℕ) (R : Type u) [CommRing R]
    (i : Fin (n + 1)) :
    (projectiveSpaceChartOpenIso n R i).inv ≫
        (AlgebraicGeometry.ProjectiveSpace.U n R i).ι ≫
        AlgebraicGeometry.ProjectiveSpace.toSpec n R =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) := by
  rw [← Category.assoc, projectiveSpaceChartOpenIso_inv_comp_ι,
    AlgebraicGeometry.ProjectiveSpace.chart_toSpec]

/-- The set-theoretic image of the hyperplane `{Xₙ₊₁ = 0}` in `ℙₒ(n + 1; R)` is the complement
of the standard last chart `U (n + 1) R (Fin.last (n + 1))`. -/
theorem projectiveSpace_range_hyperplane_eq_compl_U_last (n : ℕ) (R : Type u) [CommRing R] :
    Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n R).base =
      ((AlgebraicGeometry.ProjectiveSpace.U (n + 1) R (Fin.last (n + 1)) :
        Set (AlgebraicGeometry.ProjectiveSpace (n + 1) R)))ᶜ := by
  ext y
  have hmem := HodgeAtoms.mem_range_proj_map_iff
    (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n R)
    (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n R)
    (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_surjective (n := n) (R := R)) y
  change (y ∈ Set.range (AlgebraicGeometry.Proj.map
      (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n R)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n R)).base) ↔
    y ∉ (AlgebraicGeometry.ProjectiveSpace.U (n + 1) R (Fin.last (n + 1)) :
      Set (AlgebraicGeometry.ProjectiveSpace (n + 1) R))
  rw [hmem]
  have hU : y ∈ AlgebraicGeometry.ProjectiveSpace.U (n + 1) R (Fin.last (n + 1)) ↔
      MvPolynomial.X (Fin.last (n + 1)) ∉
        (show ProjectiveSpectrum (homogeneousSubmodule (Fin (n + 2)) R) from y).asHomogeneousIdeal :=
    AlgebraicGeometry.Proj.mem_basicOpen _ _ y
  change (∀ a, AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n R a = 0 →
      a ∈ (show ProjectiveSpectrum (homogeneousSubmodule (Fin (n + 2)) R) from y).asHomogeneousIdeal.toIdeal) ↔
    ¬ (y ∈ AlgebraicGeometry.ProjectiveSpace.U (n + 1) R (Fin.last (n + 1)))
  rw [hU, not_not]
  constructor
  · intro hy
    exact hy (MvPolynomial.X (Fin.last (n + 1))) (by
      simp [AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_apply])
  · intro hX a ha
    have hker : MvPolynomial.killLast R (n + 1) a = 0 := by
      simpa [AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_apply] using ha
    obtain ⟨q, rfl⟩ := MvPolynomial.exists_eq_X_last_mul_of_killLast_eq_zero hker
    exact Ideal.mul_mem_right q _ hX

/-- The image of the last standard chart `𝔸ⁿ⁺¹ ↪ ℙₒ(n + 1; R)` is the complement of the
hyperplane `{Xₙ₊₁ = 0}`. -/
theorem projectiveSpace_range_chart_last_eq_compl_hyperplane (n : ℕ) (R : Type u) [CommRing R] :
    Set.range (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
        (Fin.last (n + 1))).base =
      (Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n R).base)ᶜ := by
  rw [projectiveSpace_range_hyperplane_eq_compl_U_last, compl_compl]
  exact congrArg SetLike.coe
    (AlgebraicGeometry.ProjectiveSpace.opensRange_chart (n := n + 1) (R := R) (Fin.last (n + 1)))

/-- A morphism `f : T ⟶ ℙₒ(n + 1; R)` factors through the last standard chart
`𝔸ⁿ⁺¹ ↪ ℙₒ(n + 1; R)` if and only if no field-valued point of `T` maps into the hyperplane
`{Xₙ₊₁ = 0}`. -/
theorem projectiveSpace_exists_lift_chart_last_iff_avoids_hyperplane
    (n : ℕ) (R : Type u) [CommRing R] {T : Scheme.{u}}
    (f : T ⟶ AlgebraicGeometry.ProjectiveSpace (n + 1) R) :
    (∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ T),
        ¬ ∃ g : Spec (CommRingCat.of L) ⟶ AlgebraicGeometry.ProjectiveSpace n R,
          g ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n R = x ≫ f) ↔
      ∃ h : T ⟶ Spec (CommRingCat.of (MvPolynomial (Fin (n + 1)) R)),
        h ≫ AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R) (Fin.last (n + 1)) =
          f := by
  constructor
  · intro havoid
    have hrange : Set.range f ⊆
        Set.range (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
          (Fin.last (n + 1))) := by
      rintro _ ⟨t, rfl⟩
      rw [projectiveSpace_range_chart_last_eq_compl_hyperplane]
      intro ht
      let x : Spec (CommRingCat.of (T.residueField t)) ⟶ T := T.fromSpecResidueField t
      have hsub : Set.range (x ≫ f) ⊆
          Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n R) := by
        rintro _ ⟨p, rfl⟩
        have hxp : x p = t := Scheme.fromSpecResidueField_apply t p
        change f (x p) ∈ Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n R)
        rw [hxp]
        exact ht
      have : IsReduced (Spec (CommRingCat.of (T.residueField t))) := inferInstance
      exact havoid (T.residueField t) x
        ⟨Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced
            (AlgebraicGeometry.ProjectiveSpace.hyperplane n R) (x ≫ f) hsub,
          Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac _ _ _⟩
    exact ⟨IsOpenImmersion.lift
        (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R) (Fin.last (n + 1)))
        f hrange,
      IsOpenImmersion.lift_fac _ _ _⟩
  · rintro ⟨h, rfl⟩ L _ x ⟨g, hg⟩
    obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
    have hp : (g ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n R) p =
        (x ≫ h ≫ AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
          (Fin.last (n + 1))) p :=
      congrArg (fun φ => φ p) hg
    have hinH : (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
        (Fin.last (n + 1))).base ((x ≫ h).base p) ∈
        Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n R).base := by
      refine ⟨g p, ?_⟩
      simpa using hp
    have hinC : (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
        (Fin.last (n + 1))).base ((x ≫ h).base p) ∈
        Set.range (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := R)
          (Fin.last (n + 1))).base :=
      ⟨(x ≫ h).base p, rfl⟩
    rw [projectiveSpace_range_chart_last_eq_compl_hyperplane] at hinC
    exact hinC hinH

end HodgeAtoms.Stack
