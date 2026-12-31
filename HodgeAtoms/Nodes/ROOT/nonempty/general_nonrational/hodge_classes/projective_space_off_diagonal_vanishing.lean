module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.DirectSum.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_diagonal_span
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.DirectSum.Finite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- On complex projective n-space, the Hodge components with `p = q + 2` vanish. -/
@[blueprint "projective_space_off_diagonal_vanishing"]
theorem projectiveSpaceOffDiagonalVanishing (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    ∀ p q : ℕ, p = q + 2 → component p q = ⊥ := by
  intro d T HC component p q hpq
  subst hpq
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  have hVan := projectiveSpaceCohomologyVanishing Y n hY
  have hSpan := projectiveSpaceDiagonalRationalSpan Y n hY
  -- a homogeneous class in the rational Hodge class space lies in the diagonal component
  have hdiag : ∀ (Haa : ∀ m : ℕ, Submodule ℂ (HC (2 * m))) (m : ℕ) (y : HC (2 * m)),
      DirectSum.lof ℂ ℕ HC (2 * m) y ∈ complexifiedRationalHodgeClassSpace Y.analyticPoint Haa →
        y ∈ Haa m := by
    intro Haa m y hy
    classical
    have hle : complexifiedRationalHodgeClassSpace Y.analyticPoint Haa ≤
        (Haa m).comap (DirectSum.component ℂ ℕ HC (2 * m)) := by
      dsimp only [complexifiedRationalHodgeClassSpace]
      rw [Submodule.span_le]
      rintro z ⟨p, x, hx, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      by_cases hpm : p = m
      · subst hpm
        rw [DirectSum.component.lof_self]
        exact hx
      · rw [DirectSum.component.of]
        split_ifs with h
        · omega
        · exact zero_mem _
    have h := hle hy
    rw [Submodule.mem_comap, DirectSum.component.lof_self] at h
    exact h
  -- moving a membership along equalities of degrees
  have hcast : ∀ (a b c : ℕ) (h1 : a = c) (h2 : b = c) (h3 : b = a) (x : HC a)
      (S : Submodule ℂ (HC b)), h1 ▸ x ∈ h2 ▸ S → x ∈ h3 ▸ S := by
    intro a b c h1 h2 h3 x S hx
    subst h1; subst h3; exact hx
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_cases hqn : n < q + 1
  · exact hVan _ (Or.inr (by omega)) x
  have h1 : q + 2 + q = 2 * (q + 1) := by ring
  have hx' : x ∈ (show q + 1 + (q + 1) = q + 2 + q by ring) ▸ component (q + 1) (q + 1) := by
    have hy := hdiag _ (q + 1) (h1 ▸ x) (hSpan (q + 1) (by omega) (h1 ▸ x))
    exact hcast _ _ _ h1 _ _ x _ hy
  have hdisj : Disjoint (component (q + 2) q)
      ((show q + 1 + (q + 1) = q + 2 + q by ring) ▸ component (q + 1) (q + 1)) := by
    have : SmoothOfRelativeDimension d Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    have hint := HodgeAtoms.hodgeDecompositionDirectSum (E := Fin d → ℂ) Y.analyticPoint
      (q + 2 + q) (complexPoint_projective_embedding Y.over d)
    have hind := hint.submodule_iSupIndep
    let i : ↥(Finset.antidiagonal (q + 2 + q)) := ⟨(q + 2, q), Finset.mem_antidiagonal.mpr rfl⟩
    let j : ↥(Finset.antidiagonal (q + 2 + q)) :=
      ⟨(q + 1, q + 1), Finset.mem_antidiagonal.mpr (by ring)⟩
    have hij : i ≠ j := by
      intro h
      have := congrArg (fun t => t.1.1) h
      simp [i, j] at this
    have hd0 := hind.pairwiseDisjoint hij
    let e := fun k : ℕ =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
    have he : ∀ k, Function.Injective (e k) := by
      intro k
      exact ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).symm.toLinearEquiv.injective
    have hmapcast : ∀ (a b : ℕ) (h : b = a) (S : Submodule ℂ
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b).obj
          (Opposite.op (TopCat.of Y.analyticPoint)) : Type)),
        (h ▸ S).map (e a) = h ▸ (S.map (e b)) := by
      intro a b h S
      subst h
      rfl
    have h2 := Submodule.disjoint_map (he _) hd0
    rw [hmapcast] at h2
    exact h2
  exact (Submodule.disjoint_def.mp hdisj) x hx hx'

end HodgeAtoms
