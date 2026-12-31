module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.point_class
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.ModelTheory.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public section
open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold
namespace HodgeAtoms
/-- For a smooth connected projective surface `S` over `C`, let `A_S` be the
complexified rational Hodge class space, the first component of
`hodgeClassSpaces S`. Its degree-`2 * p` piece `A_S^{2p}` is the subspace of
those classes of `H^{2p}(S; C)` that lie in `A_S` when placed in degree `2 * p`.
Since `hodgeClassSpaces` builds `A_S` from generators in distinct degrees, this
is the graded piece named there. The pieces in degrees `0`, `2` and `4` are
nonzero (supplied by the unit, an ample class, and the point class
respectively), `A_S` is the sum of its graded pieces, and `dim_C A_S >= 3`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank"]
theorem surfaceHodgeRank
    (S : SmoothProjectiveComplexVariety)
    (hd : TopologicalSpace.dim S.scheme = 2) :
    let T := TopCat.of S.analyticPoint
    let HC : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    let AS : Submodule ℂ (DirectSum ℕ HC) := (hodgeClassSpaces S).val.1
    let piece : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
      AS.comap (DirectSum.lof ℂ ℕ HC (2 * p))
    ((piece 0 ≠ ⊥) ∧ (piece 1 ≠ ⊥) ∧ (piece 2 ≠ ⊥) ∧ (3 ≤ Module.finrank ℂ AS)) ∧
      AS = ⨆ p : ℕ, (piece p).map (DirectSum.lof ℂ ℕ HC (2 * p)) := by
  intro T HC AS piece
  have hmem : ∀ (p : ℕ) (x : HodgeStructure.Pure.hodgeClasses p
      ((pureHodgeStructureDegree S p))),
      (complexCoefficients S.analyticPoint (2 * p)).1.1 x ∈ piece p := by
    intro p x
    have hAS := (hodgeClassSpaces S).property.1
    exact hAS.ge ((le_iSup (fun q =>
      Submodule.map (DirectSum.lof ℂ ℕ HC (2 * q)) _) p)
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)))
  have h0 : piece 0 ≠ ⊥ := by
    let d := TopologicalSpace.dim S.scheme
    let _ : SmoothOfRelativeDimension d S.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap)
    let _ : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ S.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ S.analyticPoint)
    obtain ⟨_, _, hNonzero⟩ := singularHodgeUnitULift (E := Fin d → ℂ) S.analyticPoint
    obtain ⟨x0, hx0⟩ := (hodgeClassSpaces S).property.2.2.1
    intro hbot
    have h1 := hmem 0 x0
    rw [hbot, Submodule.mem_bot] at h1
    exact hNonzero (hx0.symm.trans h1)
  have h1 : piece 1 ≠ ⊥ := by
    obtain ⟨N, _, i, hI, deg, _, _, _, _, hHdg1, hNe0⟩ := ampleClass_mem_hodgeClasses S hd
    intro hbot
    have hm := hmem 1 ⟨_, hHdg1⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact hNe0 hm
  have h2 : piece 2 ≠ ⊥ := by
    have hcl : ∃ x : S.scheme, IsClosed ({x} : Set S.scheme) := by
      obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := S.scheme))
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hcl
    obtain ⟨cx, _, _, _, hHdg2, hNe0⟩ := pointClass_mem_hodgeClasses S hd x hx
    intro hbot
    have hm := hmem 2 ⟨_, hHdg2⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact hNe0 hm
  have hne : Nonempty S.over.left := by
    change Nonempty S.scheme
    infer_instance
  have _ : FiniteDimensional ℚ (DirectSum ℕ (fun k : ℕ =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op (TopCat.of (ComplexPoint S.over))))) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti S.over hne
  let e := (smoothProjectiveTotalBettiCoefficientComparison S.over).1
  have _ : FiniteDimensional ℂ (DirectSum ℕ HC) := Module.Finite.equiv e
  have _ : Module.Finite ℂ AS := inferInstance
  have hrank : 3 ≤ Module.finrank ℂ AS := by
    obtain ⟨v0, hv0m, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨v1, hv1m, hv1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    obtain ⟨v2, hv2m, hv2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    let f : Fin 3 → AS := ![⟨DirectSum.lof ℂ ℕ HC 0 v0, hv0m⟩,
      ⟨DirectSum.lof ℂ ℕ HC 2 v1, hv1m⟩,
      ⟨DirectSum.lof ℂ ℕ HC 4 v2, hv2m⟩]
    have hli : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hval : (DirectSum.of HC 0 (g 0 • v0) + DirectSum.of HC 2 (g 1 • v1) +
          DirectSum.of HC 4 (g 2 • v2) : DirectSum ℕ HC) = 0 := by
        have hsum : g 0 • DirectSum.lof ℂ ℕ HC 0 v0 + g 1 • DirectSum.lof ℂ ℕ HC 2 v1 +
            g 2 • DirectSum.lof ℂ ℕ HC 4 v2 = 0 := by
          simpa [Submodule.coe_sum, f, Fin.sum_univ_three] using congrArg Subtype.val hg
        rw [← map_smul, ← map_smul, ← map_smul] at hsum
        simpa only [DirectSum.lof_eq_of] using hsum
      fin_cases i
      · have hcomp := congrArg (fun z : DirectSum ℕ HC => z 0) hval
        simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne] at hcomp
        exact hcomp.resolve_right hv0
      · have hcomp := congrArg (fun z : DirectSum ℕ HC => z 2) hval
        simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne] at hcomp
        exact hcomp.resolve_right hv1
      · have hcomp := congrArg (fun z : DirectSum ℕ HC => z 4) hval
        simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne] at hcomp
        exact hcomp.resolve_right hv2
    simpa using hli.fintype_card_le_finrank
  refine ⟨⟨h0, h1, h2, hrank⟩, le_antisymm ?_ (iSup_le fun p => Submodule.map_comap_le _ _)⟩
  · have hAS := (hodgeClassSpaces S).property.1
    refine hAS.le.trans (iSup_mono fun p => Submodule.map_mono ?_)
    exact Submodule.map_le_iff_le_comap.mp ((le_iSup (fun q =>
      Submodule.map (DirectSum.lof ℂ ℕ HC (2 * q)) _) p).trans hAS.ge)
end HodgeAtoms
