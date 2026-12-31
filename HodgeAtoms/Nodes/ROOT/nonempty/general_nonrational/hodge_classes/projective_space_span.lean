module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexifiedRationalHodgeClassSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_diagonal_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_off_diagonal_vanishing

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- On complex projective space the diagonal rational Hodge classes span all complex
singular cohomology, and the Hodge summands with `p = q + 2` vanish. -/
@[blueprint "projective_space_scheme_hodge_span"]
theorem projectiveSpaceSchemeHodgeSpan (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
    let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p => (two_mul p).symm ▸ component p p
    let A : Submodule ℂ (DirectSum ℕ HC) :=
      complexifiedRationalHodgeClassSpace Y.analyticPoint diagonal
    let V : Submodule ℂ (DirectSum ℕ HC) := ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
      (component p q).map (DirectSum.lof ℂ ℕ HC (p + q))
    A = ⊤ ∧ V = ⊥ := by
  intro d T HC component diagonal A V
  have hVan : ∀ k : ℕ, (Odd k ∨ 2 * n < k) → ∀ x : HC k, x = 0 :=
    projectiveSpaceCohomologyVanishing Y n hY
  have hSpan : ∀ p : ℕ, p ≤ n → ∀ y : HC (2 * p), DirectSum.lof ℂ ℕ HC (2 * p) y ∈ A :=
    projectiveSpaceDiagonalRationalSpan Y n hY
  have hOff : ∀ p q : ℕ, p = q + 2 → component p q = ⊥ :=
    projectiveSpaceOffDiagonalVanishing Y n hY
  refine ⟨?_, ?_⟩
  · apply le_antisymm le_top
    have hall : ∀ x : DirectSum ℕ HC, x ∈ A := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => exact A.zero_mem
      | add a b ha hb => exact A.add_mem ha hb
      | of k y =>
        by_cases hk : Odd k ∨ 2 * n < k
        · have hy : y = 0 := hVan k hk y
          rw [hy]
          simp
        · have hle : k ≤ 2 * n := Nat.le_of_not_gt (fun h => hk (Or.inr h))
          have hEven : Even k := by
            rcases Nat.even_or_odd k with he | ho
            · exact he
            · exact absurd (Or.inl ho) hk
          obtain ⟨p, hp⟩ := hEven
          have hk2 : k = 2 * p := hp.trans (two_mul p).symm
          subst hk2
          have hpn : p ≤ n := by omega
          exact hSpan p hpn y
    intro x _hx
    exact hall x
  · apply le_antisymm _ bot_le
    show (⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
      (component p q).map (DirectSum.lof ℂ ℕ HC (p + q))) ≤ ⊥
    apply iSup_le
    intro p
    apply iSup_le
    intro q
    apply iSup_le
    intro h
    rw [hOff p q h]
    simp

end HodgeAtoms
