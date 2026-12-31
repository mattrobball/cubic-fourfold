module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.ratio
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.SpecialFibre
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
public section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Functions covering by their basic opens generate the structure sheaf. -/
theorem seidelCoordinateGeneration {X : Scheme.{0}} (s : Fin 2 → Γ(X, ⊤))
    (h : ∀ x : X, ∃ i, x ∈ X.basicOpen (s i)) :
    GeneratesStalks (L := Stacks.Ample.unitModule X) s := by
  refine (Stacks.AmpleImmersionReduction.generatesStalks_iff_forall_exists_mem _).mpr ?_
  intro x
  obtain ⟨i, hi⟩ := h x
  refine ⟨i, ?_⟩
  change x ∈ Stacks.Ample.nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf) (s i)
  rw [Stacks.RelativeProj.nonvanishingLocus_unit_eq_basicOpen (Y := X) (s i)]
  exact hi

/-- On the chart of a coordinate the ratio times the denominator is
the numerator, as an identity of global functions on the chart. -/
theorem seidelCoordinateRatio {X : Scheme.{0}} (s : Fin 2 → Γ(X, ⊤)) (i j : Fin 2) :
    let t : Fin 2 → Γ(Stacks.Ample.unitModule X, ⊤) := s
    let U := nvCover t i
    chartRatio t i j * U.ι.appTop (s i) = U.ι.appTop (s j) := by
  intro t U
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).1
  rw [map_mul, Stacks.CyclicCover.topIso_hom_ι_appTop, Stacks.CyclicCover.topIso_hom_ι_appTop]
  unfold chartRatio
  rw [Iso.inv_hom_id_apply]
  exact ratio_smul t i j

/-- A projective morphism with the indicated coordinates at all complex
points is classified by that generating family on a reduced scheme. -/
theorem seidelCoordinatePin (X : Over S) [IsReduced X.left] [LocallyOfFiniteType X.hom]
    (s : Fin 2 → Γ(X.left, ⊤)) (hs : GeneratesStalks (L := Stacks.Ample.unitModule X.left) s)
    (π : X ⟶ P₁)
    (hp : ∀ u : ComplexPoint X, ∃ (v : CoordinateSpace 1) (hv : v ≠ 0),
      u ≫ π = vectorToComplexPoint v hv ∧
      ∀ j, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (s j)) = v j) :
    IsPinned (X := X.left) (n := 1) ⟨Stacks.Ample.unitModule X.left, inferInstance, s, hs⟩
      (π.left ≫ Limits.pullback.snd (Limits.terminal.from S)
        (Limits.terminal.from (Proj (UniversalGrading 1)))) := by
  intro i
  let t : Fin 2 → Γ(Stacks.Ample.unitModule X.left, ⊤) := s
  let U := nvCover t i
  let Z : Over S := Over.mk (U.ι ≫ X.hom)
  let inc : Z ⟶ X := Over.homMk U.ι rfl
  let g := Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse (chartRatio t i)
    (span_range_chartRatio t i)
  let r : Z ⟶ P₁ := Over.homMk (Limits.pullback.lift Z.hom g (by simp)) (Limits.pullback.lift_fst _ _ _)
  have : IsReduced Z.left := inferInstanceAs (IsReduced U.toScheme)
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  have : IsProper (P₁).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have eq : inc ≫ π = r := by
    apply Stacks.Varieties.overHom_ext_of_points (k := ℂ)
    intro x
    obtain ⟨v, hv, hπ, he⟩ := hp (x ≫ inc)
    rw [← Category.assoc, hπ]
    let a := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp x.left.appTop.hom
    have hr (j : Fin 2) : a (chartRatio t i j) * v i = v j := by
      rw [← he i, ← he j]
      change a _ * a (U.ι.appTop (s i)) = a (U.ι.appTop (s j))
      rw [← map_mul, seidelCoordinateRatio s i j]
    have hi : v i ≠ 0 := by
      intro hz
      exact hv (funext fun j => (hr j).symm.trans (by rw [hz, mul_zero]; rfl))
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact (Over.w _).trans (Over.w _).symm
    · change vectorToProjectiveSpace v hv ≫ _ =
        (x.left ≫ Limits.pullback.lift Z.hom g _) ≫ _
      rw [vectorToProjectiveSpace_toProj, Category.assoc, Limits.pullback.lift_snd]
      refine (seidelRatioChartPoint i _ _ (chartRatio_self t i) x.left v hv hi ?_).symm
      intro j
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
      rw [Iso.inv_hom_id_apply]
      exact (eq_mul_inv_iff_mul_eq₀ hi).mpr (hr j)
  change U.ι ≫ π.left ≫ _ = g
  rw [← Category.assoc]
  change (inc ≫ π).left ≫ _ = g
  rw [eq]
  exact Limits.pullback.lift_snd _ _ _

end HodgeAtoms
